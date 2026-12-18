import MetaOntology.Engine.Report
import MetaOntology.Engine.Conversion

/-!
# Shared Super-Concept & Definition Synthesis + Ontology Anything Export

Automatically synthesizes shared super-concepts and attribute-conditioned
definitions for weakened (`narrower`, `broader`, `overlaps`) or related
concepts across ontologies, verifies each synthesized concept in Lean:
- subsumption (`A ⊑ Shared`, `B ⊑ Shared`) holds without contradiction
- 0 new rules introduced inside either source ontology
- lost distinctions explicitly recorded
- additionally answerable cross-ontology queries enumerated

Exports the verified shared concepts back to Ontology Anything as:
- `schema.json` (compatible with `ontology-anything extract --schema`)
- `known_entities.json` (compatible with `ontology-anything extract --known-entities`)
-/

namespace MetaOntology

open Lean (Json)

structure SynthesizedConcept where
  name : String
  iri : String
  kind : String -- `"shared_superconcept"` or `"conditional_definition"`
  members : Array String
  memberIds : Array Nat
  ontologies : Array String
  subsumptionVerified : Bool
  newRulesIntroduced : Nat
  lostDistinctions : Array String
  additionallyAnswerableQueries : Array String
  reuseCount : Nat
  definitionCondition : Option String := none
  deriving Inhabited, Repr

/-- Build a clean canonical shared concept name from member local names. -/
private def sharedConceptName (names : Array String) : String :=
  let uniq := names.foldl (fun acc n => if acc.contains n then acc else acc.push n) #[]
  let sorted := uniq.qsort (· < ·)
  if sorted.size == 1 then s!"Shared{sorted[0]!}"
  else "Shared_" ++ "_".intercalate (sorted.toList.take 3)

/-- Synthesize shared super-concepts and conditional definitions from an `Analysis`,
verifying each against the merged KB and source ontologies. -/
def synthesizeConcepts (a : Analysis) : Array SynthesizedConcept := Id.run do
  let c := a.ctx
  -- Group weakened (`narrower`, `broader`, `overlaps`) and matched (`same`) pairs into clusters
  -- using union-find over term IDs so 3+ ontologies sharing a concept reuse ONE shared super-concept!
  let mut parent : Std.HashMap Nat Nat := {}
  let mut active : Array Nat := #[]
  let mut activeSet : Std.HashSet Nat := {}
  let mut pairRel : Array (Nat × Nat × Rel × Status) := #[]

  for d in a.decisions do
    if d.status == .discarded || d.status == .conflict then continue
    let some rel := d.rel | continue
    if rel == .disjoint then continue
    if c.isProp d.cand.src || c.isProp d.cand.dst then continue
    -- Synthesize shared super-concepts for weakened/overlapping/multi-ontology links
    if d.status == .difference || d.status == .matched then
      pairRel := pairRel.push (d.cand.src, d.cand.dst, rel, d.status)
      for t in #[d.cand.src, d.cand.dst] do
        if !activeSet.contains t then
          activeSet := activeSet.insert t
          active := active.push t
          parent := parent.insert t t

  let findRoot (p : Std.HashMap Nat Nat) (x0 : Nat) : Nat := Id.run do
    let mut cur := x0
    for _ in [0:64] do
      let next := p.getD cur cur
      if next == cur then break
      cur := next
    return cur

  for (x, y, _, _) in pairRel do
    let rx := findRoot parent x
    let ry := findRoot parent y
    if rx != ry then
      let lo := min rx ry
      let hi := max rx ry
      parent := parent.insert hi lo

  let mut clusters : Std.HashMap Nat (Array Nat) := {}
  let mut roots : Array Nat := #[]
  for t in active.qsort (· < ·) do
    let r := findRoot parent t
    if !clusters.contains r then roots := roots.push r
    clusters := clusters.insert r ((clusters.getD r #[]).push t)

  let mut out : Array SynthesizedConcept := #[]
  let freshBase := c.ws.sig.terms.size + 1000
  for idx in [0:roots.size] do
    let root := roots[idx]!
    let mems := (clusters.getD root #[]).qsort (· < ·)
    if mems.size < 2 then continue
    let freshId := freshBase + idx
    let localNames := mems.map fun id => (c.term id).name
    let lbls := mems.map c.label
    let ontos := mems.foldl (fun acc id =>
      let o := c.ontoOfTerm id
      if acc.contains o then acc else acc.push o) #[]
    let cname := sharedConceptName localNames
    let ciri := s!"urn:meta-ontology:shared:{cname}"

    -- Verify subsumption `m ⊑ freshId` for all members and check for new rules in each source ontology
    let mut kbTest := a.kb
    for m in mems do
      kbTest := kbTest.add ⟨.sub m freshId, s!"synthesized:{cname}"⟩
    let mut subOk := kbTest.incons.isNone
    let mut newRulesCount := 0
    for m in mems do
      let S := kbTest.close (hyp [3 * m])
      if !S.contains (3 * freshId) then subOk := false
      let o := c.ontoOfTerm m
      if let some aloneKb := c.alone.get? o then
        if let some own := c.classesOf.get? o then
          let Sa := aloneKb.close (hyp [3 * m])
          for d in classAtoms S do
            if d != m && own.contains d && !Sa.contains (3 * d) then
              newRulesCount := newRulesCount + 1

    -- Check if any pair in the cluster was weakened (lost distinction when lifted to shared superconcept)
    let hasWeak := pairRel.any fun (x, y, rel, _) =>
      mems.contains x && mems.contains y && rel != .same
    let lost := if hasWeak || mems.size > 2 then lbls else #[]

    -- Compute additionally answerable cross-ontology queries enabled by this shared super-concept
    let mut extraQueries : Array String := #[]
    for i in [0:mems.size] do
      for j in [0:mems.size] do
        if i == j then continue
        let oi := c.ontoOfTerm mems[i]!
        let oj := c.ontoOfTerm mems[j]!
        if oi != oj then
          extraQueries := extraQueries.push s!"{c.label mems[i]!} -> {cname} (upper_bound via {oj})"

    -- Check if there is a distinguishing attribute/enum property on one member for conditional definition
    let mut defCond : Option String := none
    for m in mems do
      let o := c.ontoOfTerm m
      if let some aloneKb := c.alone.get? o then
        for rr in aloneKb.rules do
          match rr.rule with
          | .defn a b p v =>
            if a == m then
              defCond := some s!"{c.label b} where {(c.term p).name} = \"{v}\""
          | _ => pure ()

    -- Reuse count = number of member concepts + cross-ontology query paths served by this single shared concept
    let reuse := mems.size + extraQueries.size
    out := out.push {
      name := cname,
      iri := ciri,
      kind := if defCond.isSome then "conditional_definition" else "shared_superconcept",
      members := lbls,
      memberIds := mems,
      ontologies := ontos,
      subsumptionVerified := subOk,
      newRulesIntroduced := newRulesCount,
      lostDistinctions := lost,
      additionallyAnswerableQueries := extraQueries,
      reuseCount := reuse,
      definitionCondition := defCond
    }
  return out

def synthesizedConceptJson (sc : SynthesizedConcept) : Json :=
  Json.mkObj ([
    ("name", Json.str sc.name),
    ("iri", Json.str sc.iri),
    ("kind", Json.str sc.kind),
    ("members", jsonStrs sc.members),
    ("ontologies", jsonStrs sc.ontologies),
    ("subsumption_verified", Json.bool sc.subsumptionVerified),
    ("new_rules_introduced", Json.num sc.newRulesIntroduced),
    ("lost_distinctions", jsonStrs sc.lostDistinctions),
    ("additionally_answerable_queries", jsonStrs sc.additionallyAnswerableQueries),
    ("reuse_count", Json.num sc.reuseCount)] ++
    (match sc.definitionCondition with
     | some dc => [("definition_condition", Json.str dc)]
     | none => []))

/-- Export synthesized shared concepts and verified types as an Ontology Anything
`--schema` JSON document (matching `contracts/ontology-anything/property_graph.example.json`). -/
def exportOaSchema (a : Analysis) (concepts : Array SynthesizedConcept) : Json := Id.run do
  let c := a.ctx
  let mut entityTypes : Array Json := #[]
  let mut seenNames : Std.HashSet String := {}
  let mut sharedOf : Std.HashMap Nat String := {}
  -- 1. Emit synthesized shared super-concepts first
  for sc in concepts do
    if !sc.subsumptionVerified || sc.newRulesIntroduced > 0 then continue
    if seenNames.contains sc.name then continue
    seenNames := seenNames.insert sc.name
    for mid in sc.memberIds do
      sharedOf := sharedOf.insert mid sc.name
    entityTypes := entityTypes.push (Json.mkObj [
      ("name", Json.str sc.name),
      ("iri", Json.str sc.iri),
      ("description", Json.str s!"Shared super-concept synthesized by meta-ontology {toolVersion} covering {", ".intercalate sc.members.toList}."),
      ("attributes", Json.arr #[Json.mkObj [
        ("name", Json.str "key"), ("data_type", Json.str "string"),
        ("required", Json.bool true), ("is_key", Json.bool true)]])])
  -- 2. Emit member entity types linked via `subclass_of` to their synthesized shared concept
  for sc in concepts do
    if !sc.subsumptionVerified || sc.newRulesIntroduced > 0 then continue
    for mid in sc.memberIds do
      let nm := (c.term mid).name
      if seenNames.contains nm then continue
      seenNames := seenNames.insert nm
      let keyCols := c.keyCols mid
      let attrs := if keyCols.isEmpty then
          #[Json.mkObj [("name", Json.str "key"), ("data_type", Json.str "string"), ("required", Json.bool true), ("is_key", Json.bool true)]]
        else
          keyCols.map fun k => Json.mkObj [("name", Json.str k), ("data_type", Json.str "string"), ("required", Json.bool true), ("is_key", Json.bool true)]
      entityTypes := entityTypes.push (Json.mkObj [
        ("name", Json.str nm),
        ("iri", Json.str (c.term mid).iri),
        ("subclass_of", Json.str sc.name),
        ("description", Json.str s!"Member of {sc.name} (from {c.ontoOfTerm mid})."),
        ("attributes", Json.arr attrs)])
  -- 3. Extract relation types from source ontologies' Rule.dom / Rule.rng rules
  --    and ensure any referenced source/target entity types are included in entity_types.
  let ensureEntityType (tid : Nat) (seen : Std.HashSet String) (ets : Array Json) : Std.HashSet String × Array Json :=
    let nm := (c.term tid).name
    if seen.contains nm then (seen, ets)
    else
      let keyCols := c.keyCols tid
      let attrs := if keyCols.isEmpty then
          #[Json.mkObj [("name", Json.str "key"), ("data_type", Json.str "string"), ("required", Json.bool true), ("is_key", Json.bool true)]]
        else
          keyCols.map fun k => Json.mkObj [("name", Json.str k), ("data_type", Json.str "string"), ("required", Json.bool true), ("is_key", Json.bool true)]
      let obj := Json.mkObj [
        ("name", Json.str nm),
        ("iri", Json.str (c.term tid).iri),
        ("description", Json.str s!"Entity type from {c.ontoOfTerm tid}."),
        ("attributes", Json.arr attrs)]
      (seen.insert nm, ets.push obj)
  -- Group endpoints by trimmed relation name so every emitted relation_type has a unique name
  -- (Ontology Anything's OntologySchema::validate rejects duplicate relation_type names).
  let mut relOrder : Array String := #[]
  let mut relSrcs : Std.HashMap String (Array Nat) := {}
  let mut relTgts : Std.HashMap String (Array Nat) := {}
  for o in c.ws.ontos do
    let mut propOrder : Array Nat := #[]
    let mut doms : Std.HashMap Nat (Array Nat) := {}
    let mut rngs : Std.HashMap Nat (Array Nat) := {}
    for rr in o.rules do
      match rr.rule with
      | .dom p s =>
        if !doms.contains p && !rngs.contains p then propOrder := propOrder.push p
        let prev := doms.getD p #[]
        if !prev.contains s then doms := doms.insert p (prev.push s)
      | .rng p t =>
        if !doms.contains p && !rngs.contains p then propOrder := propOrder.push p
        let prev := rngs.getD p #[]
        if !prev.contains t then rngs := rngs.insert p (prev.push t)
      | _ => pure ()
    for p in propOrder do
      let ds := doms.getD p #[]
      let rs := rngs.getD p #[]
      if ds.isEmpty || rs.isEmpty then continue
      let rname := (c.term p).name.trimAscii.toString
      if rname.isEmpty then continue
      if !relSrcs.contains rname then
        relOrder := relOrder.push rname
      for s in ds do
        let (seen1, ets1) := ensureEntityType s seenNames entityTypes
        seenNames := seen1
        entityTypes := ets1
        let prevS := relSrcs.getD rname #[]
        if !prevS.contains s then relSrcs := relSrcs.insert rname (prevS.push s)
      for t in rs do
        let (seen2, ets2) := ensureEntityType t seenNames entityTypes
        seenNames := seen2
        entityTypes := ets2
        let prevT := relTgts.getD rname #[]
        if !prevT.contains t then relTgts := relTgts.insert rname (prevT.push t)
  let resolveEndpoint (ids : Array Nat) : String :=
    if ids.isEmpty then "*"
    else
      let firstName := (c.term ids[0]!).name
      if ids.all fun tid => (c.term tid).name == firstName then firstName
      else
        match sharedOf.get? ids[0]! with
        | some scName =>
          if ids.all fun tid => sharedOf.get? tid == some scName then scName
          else "*"
        | none => "*"
  let mut relationTypes : Array Json := #[]
  for rname in relOrder do
    let sname := resolveEndpoint (relSrcs.getD rname #[])
    let tname := resolveEndpoint (relTgts.getD rname #[])
    relationTypes := relationTypes.push (Json.mkObj [
      ("name", Json.str rname),
      ("source", Json.str sname),
      ("target", Json.str tname)])
  -- 4. Constraints: `unique` from key rules, `irreflexive` from irrefl rules on an
  --    exported relation type, `different_from` from diffInd rules whose two individuals
  --    share a class. An entity type a constraint names is emitted even with no relation.
  let mut constraints : Array Json := #[]
  let mut seenC : Std.HashSet String := {}
  -- `disjoint_with` of each exported relation type (from disjProp rules)
  let mut relDisj : Std.HashMap String (Array String) := {}
  let mut relParents : Std.HashMap String (Array String) := {}
  let isAux := c.ws.sig.isAux
  let exported (p : Nat) : Option String :=
    let rn := (c.term p).name.trimAscii.toString
    if !isAux p && relOrder.contains rn then some rn else none
  for o in c.ws.ontos do
    -- relation characteristics (Ontology Anything contract 1.3) on exported relation
    -- types: an internal inverse that shares no pair with its relation is `asymmetric`;
    -- internal chain links are expanded back into the chain they stand for
    let auxInvOf : Std.HashMap Nat Nat := o.rules.foldl (fun m rr => match rr.rule with
      | .inv a b =>
        if isAux a && !isAux b then m.insert a b
        else if isAux b && !isAux a then m.insert b a else m
      | _ => m) {}
    let chainOf : Std.HashMap Nat (Nat × Nat) := o.rules.foldl (fun m rr => match rr.rule with
      | .chain p q r => if isAux r then m.insert r (p, q) else m
      | _ => m) {}
    let rec links (p : Nat) (fuel : Nat) : Option (List Nat) :=
      match fuel with
      | 0 => none
      | f + 1 =>
        if !isAux p then some [p]
        else match chainOf.get? p with
          | some (a, b) => do pure ((← links a f) ++ (← links b f))
          | none => none
    let con (k t : String) (ps : List (String × Json)) : Json :=
      Json.mkObj ([("kind", Json.str k), ("target", Json.str t)] ++ (if ps.isEmpty then [] else [("params", Json.mkObj ps)]))
    for rr in o.rules do
      let item : Option (String × Json) := match rr.rule with
        | .refl p => (exported p).map fun rn => (s!"reflexive|{rn}", con "reflexive" rn [])
        | .symm p => (exported p).map fun rn => (s!"symmetric|{rn}", con "symmetric" rn [])
        | .trans p => (exported p).map fun rn => (s!"transitive|{rn}", con "transitive" rn [])
        | .inv p q => match exported p, exported q with
          | some a, some b =>
            let (x, y) := if a ≤ b then (a, b) else (b, a)
            some (s!"inverse_of|{x}|{y}", con "inverse_of" x [("relation", Json.str y)])
          | _, _ => none
        | .disjProp p q => match exported p, exported q with
          | some a, none => if auxInvOf.get? q == some p then some (s!"asymmetric|{a}", con "asymmetric" a []) else none
          | none, some b => if auxInvOf.get? p == some q then some (s!"asymmetric|{b}", con "asymmetric" b []) else none
          | _, _ => none
        | .chain p q r => match exported r, links p 16, links q 16 with
          | some rn, some xs, some ys =>
            let names := (xs ++ ys).filterMap exported
            if names.length == xs.length + ys.length then
              some (s!"property_chain|{rn}|{names}", con "property_chain" rn [("chain", jsonStrs names.toArray)])
            else none
          | _, _, _ => none
        | _ => none
      if let some (ck, j) := item then
        if !seenC.contains ck then
          seenC := seenC.insert ck
          constraints := constraints.push j
      if let .subProp p q := rr.rule then
        if let (some child, some parent) := (exported p, exported q) then
          let parents := relParents.getD child #[]
          if child != parent && !parents.contains parent then
            relParents := relParents.insert child (parents.push parent)
      if let .disjProp p q := rr.rule then
        if let (some a, some b) := (exported p, exported q) then
          if a != b && !(relDisj.getD a #[]).contains b && !(relDisj.getD b #[]).contains a then
            relDisj := relDisj.insert a ((relDisj.getD a #[]).push b)
    let mut classesOf : Std.HashMap Nat (Array Nat) := {}
    let mut labelOf : Std.HashMap Nat String := {}
    for (i, l) in o.indLabels do
      if !labelOf.contains i then labelOf := labelOf.insert i l
    let mut diffs : Array (Nat × Nat) := #[]
    for rr in o.rules do
      match rr.rule with
      | .isA i k => classesOf := classesOf.insert i ((classesOf.getD i #[]).push k)
      | .diffInd i j => if i != j then diffs := diffs.push (i, j)
      | .key k p =>
        let tn := (c.term k).name
        let pn := ((c.term p).name.splitOn ".").getLast!
        let ck := s!"unique|{tn}.{pn}"
        if !tn.isEmpty && !pn.isEmpty && !seenC.contains ck then
          seenC := seenC.insert ck
          let (s1, e1) := ensureEntityType k seenNames entityTypes
          seenNames := s1; entityTypes := e1
          constraints := constraints.push (Json.mkObj [("kind", Json.str "unique"), ("target", Json.str s!"{tn}.{pn}")])
      | .self k p | .selfRev k p =>
        if let some rn := exported p then
          let tn := (c.term k).name
          let kind := if rr.rule == .self k p then "self" else "self_rev"
          let constraint := con kind tn [("relation", Json.str rn)]
          let ck := constraint.compress
          if !seenC.contains ck then
            seenC := seenC.insert ck
            let (s1, e1) := ensureEntityType k seenNames entityTypes
            seenNames := s1; entityTypes := e1
            constraints := constraints.push constraint
      | .irrefl p =>
        let rn := (c.term p).name.trimAscii.toString
        let ck := s!"irreflexive|{rn}"
        if relOrder.contains rn && !seenC.contains ck then
          seenC := seenC.insert ck
          constraints := constraints.push (Json.mkObj [("kind", Json.str "irreflexive"), ("target", Json.str rn)])
      | _ => pure ()
    if diffs.isEmpty then continue
    let nameOf (i : Nat) : String :=
      match labelOf.get? i with
      | some l => l
      | none =>
        let k := c.ws.sig.indNames.getD i ""
        if k.startsWith "key:" then (k.drop 4).toString
        else if k.startsWith "iri:" then localName (k.drop 4).toString
        else ""
    let diffSet : Std.HashSet (Nat × Nat) := diffs.foldl (fun acc (i, j) => (acc.insert (i, j)).insert (j, i)) {}
    -- greedy cliques per class: a member joins a set only if it differs from all of it,
    -- so no pair is written that the rules do not state
    let mut groups : Array (Nat × Array Nat) := #[]
    for (i, j) in diffs do
      let some k := (classesOf.getD i #[]).find? fun k => (classesOf.getD j #[]).contains k | continue
      if nameOf i == "" || nameOf j == "" then continue
      if groups.any fun (k2, ms) => k2 == k && ms.contains i && ms.contains j then continue
      let fits (ms : Array Nat) (x : Nat) : Bool := ms.all fun m => diffSet.contains (m, x)
      match groups.findIdx? fun (k2, ms) => k2 == k && ((ms.contains i && fits ms j) || (ms.contains j && fits ms i)) with
      | some gi =>
        let (k2, ms) := groups[gi]!
        groups := groups.set! gi (k2, if ms.contains i then ms.push j else ms.push i)
      | none => groups := groups.push (k, #[i, j])
    for (k, ms) in groups do
      let mut names : Array String := #[]
      let mut forms : Array String := #[]
      for m in ms do
        let n := nameOf m
        if !forms.contains (oaNameForm n) then
          forms := forms.push (oaNameForm n); names := names.push n
      if names.size < 2 then continue
      let tn := (c.term k).name
      let ck := s!"different_from|{tn}|{names}"
      if seenC.contains ck then continue
      seenC := seenC.insert ck
      let (s1, e1) := ensureEntityType k seenNames entityTypes
      seenNames := s1; entityTypes := e1
      constraints := constraints.push (Json.mkObj [
        ("kind", Json.str "different_from"), ("target", Json.str tn),
        ("params", Json.mkObj [("members", jsonStrs names)])])
  relationTypes := relationTypes.map fun rt =>
    let name := (jStr rt "name").getD ""
    let rt := match relParents.getD name #[] with
      | #[parent] => rt.setObjVal! "subclass_of" (Json.str parent)
      | _ => rt
    match relDisj.get? name with
    | some ds => rt.setObjVal! "disjoint_with" (jsonStrs ds)
    | none => rt
  return Json.mkObj [
    ("name", Json.str "meta_ontology_shared_schema"),
    ("version", Json.str toolVersion),
    ("description", Json.str "Verified shared schema exported by meta-ontology for Ontology Anything (--schema)."),
    ("entity_types", Json.arr entityTypes),
    ("relation_types", Json.arr relationTypes),
    ("constraints", Json.arr constraints)]

/-- The kinds of rules an Ontology Anything schema carries: relation types
(domain, range), `unique`, relation characteristics and `different_from`. -/
def oaCarries : Array String :=
  #["dom", "rng", "key", "irrefl", "symm", "trans", "inv", "disjProp", "chain", "diffInd", "refl", "self", "selfRev", "subProp"]

/-- What the export leaves out, so a round trip can tell a stated loss from a
silent one: rule kinds a schema has no place for (with counts), relations whose
domains or ranges are several classes (written as `*`), and properties with
rules but no relation type. -/
def oaNotExported (a : Analysis) (schema : Json) : Json := Id.run do
  let c := a.ctx
  let isAux := c.ws.sig.isAux
  let rts := jArr schema "relation_types"
  let typed : Std.HashSet String := rts.foldl (fun s r => s.insert ((jStr r "name").getD "")) {}
  let parents : Std.HashMap String String := rts.foldl (fun m rt =>
    match jStr rt "name", jStr rt "subclass_of" with
    | some child, some parent => m.insert child parent
    | _, _ => m) {}
  let wild := rts.filter (fun r => jStr r "source" == some "*" || jStr r "target" == some "*") |>.map fun r => (jStr r "name").getD ""
  let mut counts : Std.HashMap String Nat := {}
  let mut untyped : Array String := #[]
  let mut oneSided : Array String := #[]
  for o in c.ws.ontos do
    -- a relation type comes from an ontology that gives the property both a domain and a range
    let hasDom : Std.HashSet Nat := o.rules.foldl (fun s rr => match rr.rule with | .dom p _ => s.insert p | _ => s) {}
    let hasRng : Std.HashSet Nat := o.rules.foldl (fun s rr => match rr.rule with | .rng p _ => s.insert p | _ => s) {}
    for p in (hasDom.toArray ++ hasRng.toArray).qsort (· < ·) do
      if !(hasDom.contains p && hasRng.contains p) && !isAux p then
        let k := s!"{o.name}:{(c.term p).name.trimAscii.toString}"
        if !oneSided.contains k then oneSided := oneSided.push k
    for rr in o.rules do
      let r := rr.rule
      let k := if r.terms.any isAux then "internal" else Conversion.ruleKind r
      let lostParent := match r with
        | .subProp p q => parents.get? (c.term p).name.trimAscii.toString != some (c.term q).name.trimAscii.toString
        | _ => false
      if !oaCarries.contains k || lostParent then
        counts := counts.insert k (counts.getD k 0 + 1)
        continue
      let ps : List Nat := match r with
        | .dom p _ | .rng p _ | .irrefl p | .symm p | .trans p | .refl p | .self _ p | .selfRev _ p => [p]
        | .inv p q | .disjProp p q => [p, q]
        | .chain p q r => [p, q, r]
        | _ => []
      for p in ps do
        let n := (c.term p).name.trimAscii.toString
        if !typed.contains n && !untyped.contains n then untyped := untyped.push n
  return Json.mkObj [
    ("carries", Json.arr (oaCarries.map Json.str)),
    ("not_carried", Json.mkObj ((counts.toArray.qsort (fun x y => x.1 < y.1)).toList.map fun (k, n) => (k, Lean.toJson n))),
    ("written_as_any", Json.arr (wild.map Json.str)),
    ("without_relation_type", Json.arr ((untyped.qsort (· < ·)).map Json.str)),
    ("domain_or_range_only", Json.arr ((oneSided.qsort (· < ·)).map Json.str))]

/-- Export canonical known entities for `ontology-anything extract --known-entities`. -/
def exportOaKnownEntities (a : Analysis) (concepts : Array SynthesizedConcept) : Json := Id.run do
  let c := a.ctx
  -- Map each member term ID to its synthesized shared concept name
  let mut sharedOf : Std.HashMap Nat String := {}
  for sc in concepts do
    if !sc.subsumptionVerified || sc.newRulesIntroduced > 0 then continue
    for mid in sc.memberIds do
      sharedOf := sharedOf.insert mid sc.name
  -- Group observed instance keys across ontologies
  let mut byKey : Std.HashMap String (Array (String × String × String)) := {}
  for o in c.ws.ontos do
    for cs in o.cases do
      let clsName := (c.term cs.cls).name
      let sh := sharedOf.getD cs.cls clsName
      byKey := pushMap byKey cs.key (o.name, clsName, sh)
  let mut entities : Array Json := #[]
  for k in byKey.toArray.map (·.1) |>.qsort (· < ·) do
    let rows := byKey.getD k #[]
    let primaryType := (rows[0]?.map (·.2.2)).getD "Entity"
    let memberTypes := rows.foldl (fun acc (_, cl, _) => if acc.contains cl then acc else acc.push cl) #[]
    let sources := rows.foldl (fun acc (o, _, _) => if acc.contains o then acc else acc.push o) #[]
    entities := entities.push (Json.mkObj [
      ("name", Json.str k),
      ("entity_type", Json.str primaryType),
      ("canonical_key", Json.str k),
      ("aliases", Json.arr #[]),
      ("member_types", jsonStrs memberTypes),
      ("sources", jsonStrs sources)])
  return Json.mkObj [
    ("format", Json.str "ontology-anything-known-entities"),
    ("version", Json.str toolVersion),
    ("count", Json.num entities.size),
    ("entities", Json.arr entities)]

/-- Combined JSON output for `meta-ontology concepts`. -/
def runConceptsReport (a : Analysis) : Json :=
  let concepts := synthesizeConcepts a
  let totalReuse : Nat := concepts.foldl (fun (acc : Nat) sc => acc + sc.reuseCount) 0
  let totalExtra : Nat := concepts.foldl (fun (acc : Nat) sc => acc + sc.additionallyAnswerableQueries.size) 0
  let totalNew : Nat := concepts.foldl (fun (acc : Nat) sc => acc + sc.newRulesIntroduced) 0
  let schema := exportOaSchema a concepts
  Json.mkObj [
    ("synthesized_count", Json.num concepts.size),
    ("all_subsumptions_verified", Json.bool (concepts.all (·.subsumptionVerified))),
    ("total_new_rules_introduced", Json.num totalNew),
    ("total_additionally_answerable_queries", Json.num totalExtra),
    ("total_reuse", Json.num totalReuse),
    ("concepts", Json.arr (concepts.map synthesizedConceptJson)),
    ("ontology_anything_schema", schema),
    ("not_exported", oaNotExported a schema),
    ("known_entities", exportOaKnownEntities a concepts)]

end MetaOntology
