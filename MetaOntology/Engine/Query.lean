import MetaOntology.Logic.Query
import MetaOntology.Engine.Report
import MetaOntology.Engine.ContextCheck

/-!
# Query coverage engine and CLI evaluation

Evaluates structured cross-ontology queries (class, compound `and`/`or`,
relational `rel`, multi-hop `hop`, attribute `hasAttr`, existential `exists`,
and aggregations `count` / `sum`) against an `Analysis`, using the proven
`Query.translate` and `classifyCoverage` rules from `MetaOntology.Logic.Query`.
-/

namespace MetaOntology

open Lean (Json)

/-- Parsed query specification from JSON. -/
structure QuerySpec where
  id : String
  sourceOnto : String
  targetOnto : String
  query : Query
  /-- `"select"`, `"exists"`, `"count"`, or `"sum"` -/
  agg : String := "select"
  /-- optional attribute name for `"sum"` weights -/
  weightAttr : Option String := none
  /-- explicit completeness override (`"complete"`, `"partial"`, `"unknown"`) -/
  completeness : String := "complete"
  deriving Inhabited

/-- Parse a `Query` AST from JSON, resolving term labels against `ws`. -/
partial def parseQueryJson (ws : Workspace) (j : Json) : Except String Query := do
  let kind := (jStr j "kind").getD ""
  match kind with
  | "class" | "cls" =>
    let ref := (jStr j "class").getD ((jStr j "term").getD "")
    match resolveRef ws ref with
    | some id => return .cls id
    | none => throw s!"cannot resolve class {ref}"
  | "and" =>
    let q1 ← parseQueryJson ws (j.getObjValD "left")
    let q2 ← parseQueryJson ws (j.getObjValD "right")
    return .and q1 q2
  | "or" =>
    let q1 ← parseQueryJson ws (j.getObjValD "left")
    let q2 ← parseQueryJson ws (j.getObjValD "right")
    return .or q1 q2
  | "rel" =>
    let pref := (jStr j "property").getD ((jStr j "prop").getD "")
    let some pid := resolveRef ws pref | throw s!"cannot resolve property {pref}"
    let sub ← parseQueryJson ws (j.getObjValD "target")
    return .rel pid sub
  | "hop" =>
    let psJson := jStrs j "properties"
    let mut ps : List Nat := []
    for pref in psJson do
      let some pid := resolveRef ws pref | throw s!"cannot resolve property {pref}"
      ps := ps ++ [pid]
    let sub ← parseQueryJson ws (j.getObjValD "target")
    return .hop ps sub
  | "attr" | "hasAttr" =>
    let pref := (jStr j "property").getD ((jStr j "prop").getD "")
    let some pid := resolveRef ws pref | throw s!"cannot resolve property {pref}"
    let v := (jStr j "value").getD ""
    return .hasAttr pid v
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
  let mut best : Option (Nat × MapDir × Status × String × Nat) := none
  for d in a.decisions do
    if d.status == .discarded || d.status == .conflict then continue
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
    | some (_, _, _, _, br) => if rank > br then best := some (tid, dir, d.status, d.scope, rank)
  return best.map fun (tid, dir, st, sc, _) => (tid, dir, st, sc)

/-- Check whether `srcId` has an untrusted `unconfirmed` (`power_zero`, `no_cases`, `residual`)
mapping to `targetOnto` that cannot be promoted to a verified query transfer. -/
def hasUnverifiedMapping (a : Analysis) (srcId : Nat) (targetOnto : String) : Bool :=
  let c := a.ctx
  a.decisions.any fun d =>
    d.status == .unconfirmed && !d.cand.human &&
      ((d.cand.src == srcId && c.ontoOfTerm d.cand.dst == targetOnto) ||
       (d.cand.dst == srcId && c.ontoOfTerm d.cand.src == targetOnto))

/-- Check key correspondence between source and target ontologies from shared keys or key rules. -/
def inferKeyCorr (a : Analysis) (srcOnto tgtOnto : String) (usedClasses : List Nat) (cf : Std.HashMap Nat Nat) : KeyCorr := Id.run do
  let c := a.ctx
  let spS := c.data.keySpace.getD srcOnto {}
  let spT := c.data.keySpace.getD tgtOnto {}
  if spS.isEmpty && spT.isEmpty then
    -- Fall back to schema key correspondence if no instance data is loaded
    let mut anyAligned := false
    for cl in usedClasses do
      if let some tid := cf.get? cl then
        if (c.join? cl tid).isSome || (!(c.keyCols cl).isEmpty && !(c.keyCols tid).isEmpty) then
          anyAligned := true
    return if anyAligned then .aligned else .none_
  let mut shared := 0
  for k in spS.toArray do
    if spT.contains k then shared := shared + 1
  if shared == 0 then .none_
  else if shared == spS.size && shared == spT.size then .aligned
  else .partial_

/-- Evaluate a query on the observed facts/cases of an ontology `onto`. -/
def evalQueryOnOnto (a : Analysis) (onto : String) (q : Query) : Array String := Id.run do
  let c := a.ctx
  let keys := (c.data.keySpace.getD onto {}).toArray.qsort (· < ·)
  let some o := c.ws.ontos.find? (·.name == onto) | return #[]
  -- Build adjacency maps from ontology facts (relations & attributes)
  let mut relEdges : Std.HashMap (Nat × String) (Array String) := {}
  let mut attrVals : Std.HashMap (Nat × String) (Array String) := {}
  for f in o.facts do
    if let some pid := f.propId then
      if f.kind == "relation" then
        relEdges := pushMap relEdges (pid, f.entityKey) f.value
      else
        attrVals := pushMap attrVals (pid, f.entityKey) f.value
  for cs in o.cases do
    for (pid, v) in cs.props do
      attrVals := pushMap attrVals (pid, cs.key) v
      relEdges := pushMap relEdges (pid, cs.key) v
  let rec evalRec (fuel : Nat) (qq : Query) (k : String) : Bool :=
    match fuel with
    | 0 => false
    | fuel' + 1 =>
      match qq with
      | .cls cl => (c.keysOf cl).contains k
      | .and q1 q2 => evalRec fuel' q1 k && evalRec fuel' q2 k
      | .or q1 q2 => evalRec fuel' q1 k || evalRec fuel' q2 k
      | .rel p sub => (relEdges.getD (p, k) #[]).any fun y => evalRec fuel' sub y
      | .hop ps sub =>
        let rec walk (cur : Array String) : List Nat → Bool
          | [] => cur.any fun y => evalRec fuel' sub y
          | p :: rest =>
            let next := cur.flatMap fun x => relEdges.getD (p, x) #[]
            walk next rest
        walk #[k] ps
      | .hasAttr p v => (attrVals.getD (p, k) #[]).contains v
  let mut out : Array String := #[]
  for k in keys do
    if evalRec 16 q k then out := out.push k
  return out

/-- Parse `Completeness` string. -/
def parseCompleteness (s : String) : Completeness :=
  match s.toLower with
  | "complete" => .complete
  | "partial" => .partial_
  | _ => .unknown

/-- Evaluate a single `QuerySpec` and produce its structured JSON report entry. -/
def evalQuerySpec (a : Analysis) (spec : QuerySpec) (keyOverride : Option KeyCorr := none)
    (scopes : Std.HashMap String Scope := {})
    (bridges : Array (String × String × String) := #[]) : Json := Id.run do
  let c := a.ctx
  let classes := spec.query.classes
  let props := spec.query.props
  let mut cf : Std.HashMap Nat Nat := {}
  let mut pf : Std.HashMap Nat Nat := {}
  let mut dir : MapDir := .exact
  let mut verified : Bool := true
  let mut mappedDetails : Array Json := #[]
  for cl in classes do
    match lookupMapping a cl spec.targetOnto with
    | some (tid, d, st, sc) =>
      cf := cf.insert cl tid
      dir := combineMapDir dir d
      mappedDetails := mappedDetails.push (Json.mkObj [
        ("source", Json.str (c.label cl)), ("target", Json.str (c.label tid)),
        ("direction", Json.str (match d with | .exact => "exact" | .narrower => "narrower" | .broader => "broader" | _ => "unmapped")),
        ("status", Json.str st.name), ("scope", Json.str sc)])
    | none =>
      dir := .unmapped
      if hasUnverifiedMapping a cl spec.targetOnto then
        verified := false
  for p in props do
    match lookupMapping a p spec.targetOnto with
    | some (tid, d, st, sc) =>
      pf := pf.insert p tid
      dir := combineMapDir dir d
      mappedDetails := mappedDetails.push (Json.mkObj [
        ("source", Json.str (c.label p)), ("target", Json.str (c.label tid)),
        ("direction", Json.str (match d with | .exact => "exact" | .narrower => "narrower" | .broader => "broader" | _ => "unmapped")),
        ("status", Json.str st.name), ("scope", Json.str sc)])
    | none =>
      dir := .unmapped
      if hasUnverifiedMapping a p spec.targetOnto then
        verified := false
  let s1 := scopes.getD spec.sourceOnto {}
  let s2 := scopes.getD spec.targetOnto {}
  let mm := s1.mismatches s2
  let bridge? := (bridges.find? fun (a_, b_, j) =>
    ((a_ == spec.sourceOnto && b_ == spec.targetOnto) ||
     (a_ == spec.targetOnto && b_ == spec.sourceOnto)) &&
    !(trimWs j).isEmpty).map (·.2.2)
  let scopeAllowed : Bool := mm.isEmpty || bridge?.isSome
  let keys := keyOverride.getD (inferKeyCorr a spec.sourceOnto spec.targetOnto classes cf)
  let comp := parseCompleteness spec.completeness
  let cov := classifyGuardedCoverage verified scopeAllowed dir keys comp
  let translated := spec.query.translate (fun id => cf.getD id id) (fun id => pf.getD id id)
  let srcAnswers := evalQueryOnOnto a spec.sourceOnto spec.query
  let tgtAnswers := if cov == .withheld then #[] else evalQueryOnOnto a spec.targetOnto translated
  let theoremName := match cov, spec.agg with
    | .full, "exists" => "MetaOntology.exists_transfer_exact"
    | .full, "count" => "MetaOntology.count_exact"
    | .full, "sum" => "MetaOntology.sum_exact"
    | .full, _ => "MetaOntology.query_transfer_exact"
    | .partialLower, "exists" => "MetaOntology.exists_transfer_sub"
    | .partialLower, "count" => "MetaOntology.count_bounds"
    | .partialLower, "sum" => "MetaOntology.sum_bounds"
    | .partialLower, _ => "MetaOntology.query_transfer_sub"
    | .partialUpper, "exists" => "MetaOntology.exists_transfer_sup"
    | .partialUpper, "count" => "MetaOntology.count_bounds"
    | .partialUpper, "sum" => "MetaOntology.sum_bounds"
    | .partialUpper, _ => "MetaOntology.query_transfer_sup"
    | .withheld, _ =>
      if !scopeAllowed then "MetaOntology.no_unjustified_scope_propagation"
      else if !verified then "MetaOntology.guarded_coverage_withheld_unverified"
      else if comp == .unknown then "MetaOntology.coverage_withheld_unknown_completeness"
      else "MetaOntology.coverage_withheld_no_keys"
  let countLower : Json := match cov with
    | .full | .partialLower => Json.num tgtAnswers.size
    | .partialUpper => Json.num 0
    | .withheld => Json.null
  let countUpper : Json := match cov with
    | .full | .partialUpper => Json.num tgtAnswers.size
    | .partialLower | .withheld => Json.null
  let keyStr := match keys with | .aligned => "aligned" | .partial_ => "partial" | .none_ => "none"
  let dirStr := match dir with | .exact => "exact" | .narrower => "narrower" | .broader => "broader" | .mixed => "mixed" | .unmapped => "unmapped"
  return Json.mkObj [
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
    ("lean_theorem", Json.str theoremName),
    ("proved_guarantee", Json.str (match cov with
      | .full => "Translated query answers equal original query answers in every model satisfying the mapped rules."
      | .partialLower => "Every translated query answer is a sound answer to the original query (lower bound on answers and counts)."
      | .partialUpper => "Every original query answer is contained in the translated query answers (upper bound on answers and counts)."
      | .withheld =>
        if !scopeAllowed then "Cross-scope propagation is blocked without an explicit justified bridge."
        else if !verified then "Mapping is unconfirmed (zero testing power, no cases, or residual); query transfer is withheld."
        else "No sound transfer bound is proved under the given mapping direction, key correspondence, and completeness.")),
    ("assumptions", Json.arr #[
      Json.str s!"key_correspondence={keyStr}",
      Json.str s!"data_completeness={spec.completeness}"]),
    ("observed_facts", Json.mkObj [
      ("source_count", Json.num srcAnswers.size),
      ("target_count", Json.num tgtAnswers.size),
      ("target_answers", jsonStrs tgtAnswers),
      ("exists_answer", Json.bool (!tgtAnswers.isEmpty)),
      ("count_lower_bound", countLower),
      ("count_upper_bound", countUpper)]),
    ("mappings_used", Json.arr mappedDetails)]

/-- Run a query spec file (`{"queries": [...]}`) against an analysis. -/
def runQuerySuite (a : Analysis) (specJson : Json)
    (scopes : Std.HashMap String Scope := {})
    (bridges : Array (String × String × String) := #[]) : Except String Json := do
  let qs := jArr specJson "queries"
  let mut rows : Array Json := #[]
  let mut nFull := 0
  let mut nPartial := 0
  let mut nWithheld := 0
  for qj in qs do
    let id := (jStr qj "id").getD s!"q{rows.size + 1}"
    let srcO := (jStr qj "source_ontology").getD ""
    let tgtO := (jStr qj "target_ontology").getD ""
    let agg := (jStr qj "aggregation").getD "select"
    let comp := (jStr qj "completeness").getD "complete"
    let keyOv : Option KeyCorr := match jStr qj "key_correspondence" with
      | some "aligned" => some .aligned
      | some "partial" => some .partial_
      | some "none" => some .none_
      | _ => none
    let q ← parseQueryJson a.ctx.ws (qj.getObjValD "query")
    let res := evalQuerySpec a { id := id, sourceOnto := srcO, targetOnto := tgtO, query := q, agg := agg, completeness := comp } keyOv scopes bridges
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
