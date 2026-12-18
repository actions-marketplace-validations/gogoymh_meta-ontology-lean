import MetaOntology.Logic.Query
import MetaOntology.Engine.Report
import MetaOntology.Engine.ContextCheck

/-!
# Query coverage engine and CLI evaluation

Evaluates structured cross-ontology queries (class, compound `and`/`or`,
relational `rel`, multi-hop `hop`, attribute `hasAttr`, existential `exists`,
and aggregation `count`) against an `Analysis`, using the proven
`Query.translate` and `classifyCoverage` rules from `MetaOntology.Logic.Query`.
-/

namespace MetaOntology

open Lean (Json)

/-- Bound input before entering the recursive JSON parser. Ignore brackets in
strings, including escaped quotes. The parser still checks the actual syntax. -/
def readQueryInput (file : System.FilePath) (limits : ReadLimits) : IO Json := do
  if (← file.metadata).byteSize.toNat > 8 * 1024 * 1024 then
    inputError "query specification exceeds 8 MiB"
  let (.ok bytes, _) ← readInputBytes limits file | inputError "query specification exceeds file limit"
  let mut depth := 0
  let mut quoted := false
  let mut escaped := false
  for ch in bytes.data do
    if escaped then escaped := false
    else if quoted && ch == 92 then escaped := true
    else if ch == 34 then quoted := !quoted
    else if !quoted then
      if ch == 91 || ch == 123 then
        depth := depth + 1
        if depth > 272 then inputError "query JSON nesting exceeds 272"
      else if ch == 93 || ch == 125 then depth := depth - 1
  let some s := String.fromUTF8? bytes | inputError "query specification is not UTF-8"
  match Json.parse s with
  | .ok j => return j
  | .error e => inputError s!"invalid query JSON: {oneLine e}"

/-- Parsed query specification from JSON. -/
structure QuerySpec where
  id : String
  sourceOnto : String
  targetOnto : String
  query : Query
  /-- `"select"`, `"exists"`, `"count"`, or `"sum"` -/
  agg : String := "select"
  /-- explicit completeness override (`"complete"`, `"partial"`, `"unknown"`) -/
  completeness : String := "unknown"
  deriving Inhabited

/-- Never silently correct a misspelled term to a different question. -/
private def queryRef (ws : Workspace) (ref : String) : Option Nat := do
  let i ← resolveRef ws ref
  guard (ws.sig.label i == ref || (ws.sig.term i).iri == ref)
  return i

/-- Parse a `Query` AST from JSON, resolving term labels against `ws`. -/
def parseQueryJson (ws : Workspace) (j : Json) (depth : Nat := 256) : Except String Query := do
  let depth + 1 := depth | throw "query nesting exceeds 256"
  let kind := (jStr j "kind").getD ""
  match kind with
  | "class" | "cls" =>
    let ref := (jStr j "class").getD ((jStr j "term").getD "")
    match queryRef ws ref with
    | some id => return .cls id
    | none => throw s!"cannot resolve class {ref}"
  | "and" =>
    let q1 ← parseQueryJson ws (j.getObjValD "left") depth
    let q2 ← parseQueryJson ws (j.getObjValD "right") depth
    return .and q1 q2
  | "or" =>
    let q1 ← parseQueryJson ws (j.getObjValD "left") depth
    let q2 ← parseQueryJson ws (j.getObjValD "right") depth
    return .or q1 q2
  | "rel" =>
    let pref := (jStr j "property").getD ((jStr j "prop").getD "")
    let some pid := queryRef ws pref | throw s!"cannot resolve property {pref}"
    let sub ← parseQueryJson ws (j.getObjValD "target") depth
    return .rel pid sub
  | "hop" =>
    let psJson := jStrs j "properties"
    if psJson.size != (jArr j "properties").size || !(j.getObjValD "properties").getArr?.isOk then
      throw "hop requires an array of property names"
    if psJson.size > 4096 then throw "hop exceeds 4096 steps"
    let mut ps : List Nat := []
    for pref in psJson do
      let some pid := queryRef ws pref | throw s!"cannot resolve property {pref}"
      ps := pid :: ps
    let sub ← parseQueryJson ws (j.getObjValD "target") depth
    return .hop ps.reverse sub
  | "attr" | "hasAttr" =>
    let pref := (jStr j "property").getD ((jStr j "prop").getD "")
    let some pid := queryRef ws pref | throw s!"cannot resolve property {pref}"
    let some v := jStr j "value" | throw "attribute requires a string value"
    let lang := (jStr j "lang").getD ""
    let dt := (jStr j "datatype").getD ""
    if (!lang.isEmpty && !dt.isEmpty) || (j.getObjVal? "lang").isOk && lang.isEmpty ||
        (j.getObjVal? "datatype").isOk && dt.isEmpty then throw "ambiguous literal"
    return .hasAttr pid (litKey v dt lang)
  | other => throw s!"unknown query kind '{other}'"

/-- Combine two mapping directions monotonically. -/
def combineMapDir (a b : MapDir) : MapDir :=
  match a, b with
  | .unmapped, _ | _, .unmapped => .unmapped
  | .mixed, _ | _, .mixed => .mixed
  | .exact, x => x
  | x, .exact => x
  | .narrower, .narrower => .narrower
  | .broader, .broader => .broader
  | .narrower, .broader | .broader, .narrower => .mixed

/-- Look up the best verified/human-confirmed mapping from `srcId` to `targetOnto` in `a.decisions`. -/
def lookupMapping (a : Analysis) (srcId : Nat) (targetOnto : String) : Option (Nat × MapDir × Status × String) := Id.run do
  let c := a.ctx
  let mut tied := false
  let mut best : Option (Nat × MapDir × Status × String × Nat) := none
  for d in a.decisions do
    if d.residual || d.status == .discarded || d.status == .conflict then continue
    if !(d.status == .matched || d.status == .difference || d.cand.human) then continue
    let some rel := d.rel | continue
    let (dstId, relFromSrc) :=
      if d.cand.src == srcId && c.ontoOfTerm d.cand.dst == targetOnto then (some d.cand.dst, rel)
      else if d.cand.dst == srcId && c.ontoOfTerm d.cand.src == targetOnto then (some d.cand.src, rel.flip)
      else (none, rel)
    let some tid := dstId | continue
    -- Note: `relFromSrc == .narrower` means src ⊑ dst (so dst is broader than src -> upper bound).
    -- `relFromSrc == .broader` means dst ⊑ src (so dst is narrower than src -> lower bound).
    let dir : MapDir := match relFromSrc with
      | .same => .exact
      | .broader => .narrower
      | .narrower => .broader
      | .overlaps | .disjoint => .unmapped
    if dir == .unmapped then continue
    let rank := (if d.status == .matched then 100 else if d.status == .difference then 50 else 20) +
                (if dir == .exact then 10 else 5)
    match best with
    | none => best := some (tid, dir, d.status, d.scope, rank)
    | some (bid, bd, _, _, br) =>
      if rank > br then
        best := some (tid, dir, d.status, d.scope, rank)
        tied := false
      else if rank == br && (bid != tid || bd != dir) then tied := true
  if tied then return none
  return best.map fun (tid, dir, st, sc, _) => (tid, dir, st, sc)

/-- Check whether `srcId` has an untrusted `unconfirmed` (`power_zero`, `no_cases`, `residual`)
mapping to `targetOnto` that cannot be promoted to a verified query transfer. -/
def hasUnverifiedMapping (a : Analysis) (srcId : Nat) (targetOnto : String) : Bool :=
  let c := a.ctx
  a.decisions.any fun d =>
    d.status == .unconfirmed && !d.cand.human &&
      ((d.cand.src == srcId && c.ontoOfTerm d.cand.dst == targetOnto) ||
       (d.cand.dst == srcId && c.ontoOfTerm d.cand.src == targetOnto))

/-- One index per ontology and invocation. Nothing here feeds the mapping judge. -/
private structure QueryIndex where
  facts : Observations := {}
  keys : AnswerSet := {}
  edgeCount : Nat := 0
  issue : Option String := none
  deriving Inhabited

private def rdfKey (n : Node) : Except String String := do
  let .iri s := n | throw "anonymous RDF node has no transferable key"
  let scheme := s.takeWhile (· != ':')
  unless s.contains ":" && scheme.toString.toList.head?.any Char.isAlpha &&
      scheme.toString.toList.all (fun c => c.isAlphanum || ['+', '-', '.'].contains c) do
    throw "RDF individual requires an absolute IRI"
  return s

private def queryIndex (c : Ctx) (o : Onto) : Except String QueryIndex := do
  if let some err := o.queryIssue then throw err
  if o.observedRdf.size + o.facts.size + o.cases.size > 1000000 then
    throw "observation index limit exceeded"
  if c.broken.contains o.name then throw "inconsistent ontology"
  if !o.unread.isEmpty || !o.unreadFiles.isEmpty || !o.imports.isEmpty then
    throw "unread statements, files or imports"
  if (Std.HashSet.ofList o.graphKeys.toList).size != o.graphKeys.size then
    throw "duplicate graph key"
  let mut byName : Std.HashMap String Nat := {}
  for i in o.terms do
    let t := c.term i
    if t.onto != o.name || (byName.get? (nameKey t.name)).any (· != i) then
      throw "ambiguous term name or owner"
    byName := byName.insert (nameKey t.name) i
  let mut direct : Std.HashMap Nat (Array String) := {}
  let mut keys : AnswerSet := {}
  let mut edges : Std.HashMap Nat (List (String × String)) := {}
  let mut attrs : Std.HashMap (Nat × String) AnswerSet := {}
  let mut edgeCount := 0
  for cs in o.cases ++ c.ws.humanCases.filter (·.onto == o.name) do
    if (trimWs cs.key).isEmpty || cs.key.startsWith "_:" then throw "missing or anonymous case key"
    keys := keys.insert cs.key
    if !cs.negated then direct := pushMap direct cs.cls cs.key
  for (p, k, v) in o.graphAttrs do
    attrs := attrs.alter (p, litKey v "" "") fun s => some ((s.getD {}).insert k)
  for f in o.facts do
    if f.validFrom.isSome || f.validUntil.isSome then throw "temporal fact requires a time selection"
    if f.kind != "relation" then continue
    let some p := f.propId | throw "unresolved relation"
    unless keys.contains f.entityKey && keys.contains f.value do throw "unkeyed endpoint"
    edges := edges.alter p fun es => some ((f.entityKey, f.value) :: es.getD [])
    edgeCount := edgeCount + 1
  for t in o.observedRdf do
    let x ← rdfKey t.s
    keys := keys.insert x
    if t.p == V.type then
      let .iri cl := t.o | throw "unknown RDF class"
      let some i := c.ws.sig.lookup cl | throw "unknown RDF class"
      direct := pushMap direct i x
    else
      let some p := c.ws.sig.lookup t.p | throw "unknown RDF property"
      match t.o with
      | .lit v dt lang =>
        attrs := attrs.alter (p, litKey v dt lang) fun s => some ((s.getD {}).insert x)
      | n =>
        let y ← rdfKey n
        keys := keys.insert y
        edges := edges.alter p fun es => some ((x, y) :: es.getD [])
        edgeCount := edgeCount + 1
  -- Same local class closure as Ctx.keysFrom, applied once per direct type.
  let mut members : Std.HashMap Nat AnswerSet := {}
  for (d, xs) in direct.toList do
    for atom in (c.aloneCloseOf d).keys do
      if atom % 3 == 0 then
        members := members.alter (atom / 3) fun s => some (xs.foldl (·.insert ·) (s.getD {}))
  for cs in c.ws.humanCases do
    if cs.onto == o.name && cs.negated && (members.getD cs.cls {}).contains cs.key then
      throw "contradictory case"
  return { keys, edgeCount, facts := { members, edges, literals := attrs } }

private def correspondence (a b : AnswerSet) : KeyCorr :=
  if a.isEmpty || b.isEmpty then .none_
  else if a.size == b.size && a.all b.contains then .aligned
  else if a.any b.contains then .partial_ else .none_

private def restrictKeys (actual : KeyCorr) (requested : Option KeyCorr) : KeyCorr :=
  match actual, requested with
  | .none_, _ | _, some .none_ => .none_
  | .partial_, _ | _, some .partial_ => .partial_
  | _, _ => .aligned

/-- Parse `Completeness` string. -/
def parseCompleteness (s : String) : Completeness :=
  match s.toLower with
  | "complete" => .complete
  | "partial" => .partial_
  | _ => .unknown

/-- Evaluate a single `QuerySpec` and produce its structured JSON report entry. -/
private def evalQuerySpec (a : Analysis) (src tgt : QueryIndex) (corr : KeyCorr)
    (spec : QuerySpec) (keyOverride : Option KeyCorr := none)
    (scopes : Std.HashMap String Scope := {})
    (bridges : Array (String × String × String) := #[]) : Json := Id.run do
  let c := a.ctx
  let classes := spec.query.classes.eraseDups
  let props := spec.query.props.eraseDups
  let mut mapping : Std.HashMap Nat Nat := {}
  let mut dir : MapDir := .exact
  let mut verified : Bool := true
  let mut mappedDetails : Array Json := #[]
  for cl in classes ++ props do
    match lookupMapping a cl spec.targetOnto with
    | some (tid, d, st, sc) =>
      mapping := mapping.insert cl tid
      dir := combineMapDir dir d
      mappedDetails := mappedDetails.push (Json.mkObj [
        ("source", Json.str (c.label cl)), ("target", Json.str (c.label tid)),
        ("direction", Json.str (match d with | .exact => "exact" | .narrower => "narrower" | .broader => "broader" | _ => "unmapped")),
        ("status", Json.str st.name), ("scope", Json.str sc)])
    | none =>
      dir := .unmapped
      if hasUnverifiedMapping a cl spec.targetOnto then
        verified := false
  let s1 := scopes.getD spec.sourceOnto {}
  let s2 := scopes.getD spec.targetOnto {}
  -- Treat a missing counterpart as unknown, even when compatibility of
  -- open scopes would otherwise allow propagation.
  let gaps := [("org", s1.org, s2.org), ("project", s1.project, s2.project),
    ("perspective", s1.perspective, s2.perspective), ("unit", s1.unit, s2.unit),
    ("source", s1.source, s2.source), ("time_from", s1.timeFrom, s2.timeFrom),
    ("time_until", s1.timeUntil, s2.timeUntil)]
  let mm := s1.mismatches s2 ++ gaps.filterMap fun (dim, x, y) =>
    if x.isSome != y.isSome then some dim else none
  let bridge? := (bridges.find? fun (a_, b_, j) =>
    ((a_ == spec.sourceOnto && b_ == spec.targetOnto) ||
     (a_ == spec.targetOnto && b_ == spec.sourceOnto)) &&
    !(trimWs j).isEmpty).map (·.2.2)
  let scopeAllowed : Bool := mm.isEmpty || bridge?.isSome
  let keys := restrictKeys corr keyOverride
  let comp := parseCompleteness spec.completeness
  let proposed := classifyGuardedCoverage verified scopeAllowed dir keys comp
  let translate := fun id => mapping.getD id id
  let translated := spec.query.translate translate translate
  let mut reason := src.issue <|> tgt.issue
  if !scopeAllowed then reason := some "scope mismatch without a justified bridge"
  else if [s1, s2].any (fun s => !["open", "complete"].contains s.completeness ||
      (s.timeFrom.any fun lo => s.timeUntil.any (· < lo))) then reason := some "incomplete or invalid scope"
  else if !verified then reason := some "unverified mapping"
  else if dir == .unmapped then reason := some "missing or ambiguous mapping"
  else if dir == .mixed then reason := some "mixed mapping directions"
  else if comp == .unknown then reason := some "unknown data completeness"
  else if keys == .none_ then reason := reason <|> some "missing key correspondence"
  else if proposed == .withheld then reason := some "no safe bound"
  else if !["select", "exists", "count"].contains spec.agg then reason := some "unsupported observed aggregation"
  else if classes.any (fun i => c.ontoOfTerm i != spec.sourceOnto || !(c.term i).kind.isClass ||
      !(c.term (translate i)).kind.isClass) ||
      props.any (fun i => c.ontoOfTerm i != spec.sourceOnto || !(c.term i).kind.isProp ||
        !(c.term (translate i)).kind.isProp) then reason := some "wrong source or term kind"
  else if spec.query.props.length * (src.edgeCount + tgt.edgeCount) > 10000000 then
    reason := some "query exceeds edge visit budget"
  let srcAnswers := if reason.isSome then [] else src.facts.answers spec.query
  let tgtAnswers := if reason.isSome then [] else tgt.facts.answers translated
  -- Model-level transfer is conditional. Check its direction independently on
  -- the two finite extensions before advertising an observed answer or bound.
  if reason.isNone then
    let agrees := match proposed with
      | .full => srcAnswers == tgtAnswers
      | .partialLower => let s := Std.HashSet.ofList srcAnswers; tgtAnswers.all s.contains
      | .partialUpper => let s := Std.HashSet.ofList tgtAnswers; srcAnswers.all s.contains
      | .withheld => false
    if !agrees then reason := some "observations violate the transfer bound"
  let cov := if reason.isSome then QueryCoverage.withheld else proposed
  let srcAnswers := srcAnswers.toArray
  let tgtAnswers := tgtAnswers.toArray
  let theoremName := match cov, spec.agg with
    | .full, "exists" => "MetaOntology.exists_transfer_exact"
    | .full, "count" => "MetaOntology.count_exact"
    | .full, _ => "MetaOntology.query_transfer_exact"
    | .partialLower, "exists" => "MetaOntology.exists_transfer_sub"
    | .partialLower, "count" => "MetaOntology.count_bounds"
    | .partialLower, _ => "MetaOntology.query_transfer_sub"
    | .partialUpper, "exists" => "MetaOntology.exists_transfer_sup"
    | .partialUpper, "count" => "MetaOntology.count_bounds"
    | .partialUpper, _ => "MetaOntology.query_transfer_sup"
    | .withheld, _ =>
      if !scopeAllowed then "MetaOntology.no_unjustified_scope_propagation"
      else if !verified then "MetaOntology.guarded_coverage_withheld_unverified"
      else if comp == .unknown then "MetaOntology.coverage_withheld_unknown_completeness"
      else if keys == .none_ then "MetaOntology.coverage_withheld_no_keys"
      else ""
  let countLower : Json := match cov with
    | .full | .partialLower => Json.num tgtAnswers.size
    | .partialUpper => Json.num 0
    | .withheld => Json.null
  let countUpper : Json := match cov with
    | .full | .partialUpper => Json.num tgtAnswers.size
    | .partialLower | .withheld => Json.null
  let keyStr := match keys with | .aligned => "aligned" | .partial_ => "partial" | .none_ => "none"
  let dirStr := match dir with | .exact => "exact" | .narrower => "narrower" | .broader => "broader" | .mixed => "mixed" | .unmapped => "unmapped"
  return Json.mkObj <| [
    ("id", Json.str spec.id),
    ("source_ontology", Json.str spec.sourceOnto),
    ("target_ontology", Json.str spec.targetOnto),
    ("aggregation", Json.str spec.agg),
    ("mapping_direction", Json.str dirStr),
    ("key_correspondence", Json.str keyStr),
    ("data_completeness", Json.str spec.completeness),
    ("scope_allowed", Json.bool scopeAllowed),
    ("mismatched_dimensions", jsonStrs mm.toArray),
    ("coverage", Json.str cov.name),
    ("bound_kind", Json.str cov.boundKind),
    ("lean_theorem", if theoremName.isEmpty then Json.null else Json.str theoremName),
    ("proved_guarantee", Json.str (match cov with
      | .full => "Translated query answers equal original query answers in every model satisfying the mapped rules."
      | .partialLower => "In a model satisfying the mapped rules, translated answers are a subset of the original answers."
      | .partialUpper => "In a model satisfying the mapped rules, translated answers include all original answers."
      | .withheld =>
        if !scopeAllowed then "Cross-scope propagation is blocked without an explicit justified bridge."
        else if !verified then "Mapping is unconfirmed (zero testing power, no cases, or residual); query transfer is withheld."
        else "No observed answer is certified for this transfer.")),
    ("assumptions", Json.arr #[
      Json.str s!"key_correspondence={keyStr}",
      Json.str s!"data_completeness={spec.completeness}"]),
    ("observed_facts", if cov == .withheld then Json.null else Json.mkObj [
      ("source_count", Json.num srcAnswers.size),
      ("target_count", Json.num tgtAnswers.size),
      ("target_answers", jsonStrs tgtAnswers),
      ("exists_answer", if cov == .full || (cov == .partialLower && !tgtAnswers.isEmpty) ||
        (cov == .partialUpper && tgtAnswers.isEmpty) then Json.bool (!tgtAnswers.isEmpty) else Json.null),
      ("count_lower_bound", countLower),
      ("count_upper_bound", countUpper)]),
    ("mappings_used", Json.arr mappedDetails)] ++
    (reason.toList.map fun r => ("reason", Json.str r))

/-- Run a query spec file (`{"queries": [...]}`) against an analysis. -/
def runQuerySuite (a : Analysis) (specJson : Json)
    (scopes : Std.HashMap String Scope := {})
    (bridges : Array (String × String × String) := #[]) : Except String Json := do
  let .arr qs := specJson.getObjValD "queries" | throw "queries must be an array"
  if qs.size > 10000 then throw "batch exceeds 10000 queries"
  let mut indexes : Std.HashMap String QueryIndex := {}
  for o in a.ctx.ws.ontos do
    let idx := match queryIndex a.ctx o with
      | .ok x => x
      | .error e => { issue := some s!"{o.name}: {e}" }
    indexes := indexes.insert o.name idx
  let mut pairs : Std.HashMap (String × String) KeyCorr := {}
  let mut rows : Array Json := #[]
  let mut nFull := 0
  let mut ids : Std.HashSet String := {}
  let mut visits := 0
  let mut outputBytes := 0
  let mut nPartial := 0
  let mut nWithheld := 0
  for qj in qs do
    let id := (jStr qj "id").getD s!"q{rows.size + 1}"
    if id.isEmpty || ids.contains id then throw s!"empty or duplicate query id: {id}"
    ids := ids.insert id
    let srcO := (jStr qj "source_ontology").getD ""
    let tgtO := (jStr qj "target_ontology").getD ""
    let agg := if (qj.getObjVal? "aggregation").isOk then
      (jStr qj "aggregation").getD "invalid" else "select"
    let comp := (jStr qj "completeness").getD "unknown"
    let missing : QueryIndex := { issue := some "unknown ontology" }
    let src := indexes.getD srcO missing
    let tgt := indexes.getD tgtO missing
    if !pairs.contains (srcO, tgtO) then
      pairs := pairs.insert (srcO, tgtO) (correspondence src.keys tgt.keys)
    let keyOv : Option KeyCorr := match jStr qj "key_correspondence" with
      | some "aligned" => some .aligned
      | some "partial" => some .partial_
      | some "none" => some .none_
      | _ => if (qj.getObjVal? "key_correspondence").isOk then some .none_ else none
    let q ← parseQueryJson a.ctx.ws (qj.getObjValD "query")
    if q.classes.length + q.props.length > 4096 then throw s!"{id}: query exceeds 4096 terms"
    visits := visits + (q.classes.length + q.props.length) * (src.keys.size + tgt.keys.size) +
      q.props.length * (src.edgeCount + tgt.edgeCount)
    if visits > 50000000 then throw "batch exceeds work budget"
    let res := evalQuerySpec a src tgt (pairs.getD (srcO, tgtO) .none_)
      { id, sourceOnto := srcO, targetOnto := tgtO, query := q, agg, completeness := comp }
      keyOv scopes bridges
    for key in jStrs (res.getObjValD "observed_facts") "target_answers" do
      outputBytes := outputBytes + key.utf8ByteSize + 4
    if outputBytes > 64 * 1024 * 1024 then throw "batch exceeds answer size budget"
    match jStr res "coverage" with
    | some "full" => nFull := nFull + 1
    | some "partial" => nPartial := nPartial + 1
    | _ => nWithheld := nWithheld + 1
    rows := rows.push res
  return Json.mkObj [
    ("total", Json.num rows.size),
    ("full", Json.num nFull),
    ("partial", Json.num nPartial),
    ("withheld", Json.num nWithheld),
    ("queries", Json.arr rows)]

end MetaOntology
