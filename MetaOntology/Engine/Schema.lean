import MetaOntology.Engine.Items

/-!
# Schema review

An Ontology Anything output made in strict mode keeps a fact that breaks its
schema in `held` instead of dropping it. Each held relation fact is judged on
its own: its two ends with their types, the relation, and the schema rules.
In a property graph a thing has one type, so inside that one fact each end is
read as not being of any type other than its own and the types above it
(`notA`). Classes are not read as disjoint: the same name can have another
type in another document. When the judge proves that the rules and the fact
have no model, the minimal rule set names the source or target rule the fact
breaks, and the proof is checked by the kernel like every other item.

Per rule the review counts the different facts that break it, keeps their
quotes, counts the facts the relation was accepted for, and lists the types
the breaking facts show. It proposes a new type only when at least two
different facts break the rule, they outnumber the accepted facts, and one
type is seen more often than any other. It never proposes removing a rule
because of how often the rule is named.
-/

namespace MetaOntology

open Lean (Json)

/-- One held fact proved to break one end rule of its relation. -/
structure HeldJudged where
  onto : String
  h : HeldRec
  /-- `source` or `target` -/
  side : String
  /-- the type the broken rule names -/
  ruleType : Nat
  item : Item
  deriving Inhabited

/-- One end rule of a relation and the held facts that break it. -/
structure RuleReview where
  onto : String
  rel : Nat
  side : String
  ruleType : Nat
  /-- the breaking facts, one per different (source, target) pair of names -/
  facts : Array HeldJudged
  /-- facts of this relation the output accepted -/
  accepted : Nat
  /-- the types the breaking facts show at this end, most seen first -/
  seen : Array (Nat × Nat)
  proposal : Option Nat
  deriving Inhabited

/-- A schema blind spot detected by comparing open/shadow extraction against the
current schema relation rules (e.g. reversed relation direction or hidden type mismatch). -/
structure BlindSpot where
  onto : String
  rel : Nat
  /-- `"reversed_direction"` or `"type_mismatch"` -/
  pattern : String
  schemaSource : Option Nat := none
  schemaTarget : Option Nat := none
  observedSource : Nat
  observedTarget : Nat
  supporting : Nat
  distinctQuotes : Nat
  accepted : Nat
  quotes : Array String := #[]
  facts : Array HeldJudged := #[]
  deriving Inhabited

structure SchemaReview where
  /-- held facts with reason `schema_violation` -/
  heldTotal : Nat := 0
  /-- of those, the ones with a relation, a found quote and a type at each end -/
  used : Nat := 0
  /-- (ontology, `<file>#<position>`, reason) of the ones not used -/
  skipped : Array (String × String × String) := #[]
  /-- total relation facts read from shadow/open property_graph files -/
  shadowTotal : Nat := 0
  /-- usable shadow relation facts -/
  shadowUsed : Nat := 0
  /-- shadow relation facts proved to break at least one rule -/
  shadowProved : Nat := 0
  /-- shadow relation facts not used -/
  shadowSkipped : Array (String × String × String) := #[]
  /-- used held or shadow facts proved to break at least one rule -/
  proved : Nat := 0
  judged : Array HeldJudged := #[]
  rules : Array RuleReview := #[]
  blindSpots : Array BlindSpot := #[]
  deriving Inhabited

def SchemaReview.items (r : SchemaReview) : Array Item := r.judged.map (·.item)

def SchemaReview.proposals (r : SchemaReview) : Array RuleReview := r.rules.filter (·.proposal.isSome)

/-- `t` and every type above it by the `sub` rules. -/
def typesAbove (subs : Array Rule) (t : Nat) : Array Nat := Id.run do
  let mut out := #[t]
  let mut k := 0
  while k < out.size do
    let x := out[k]!
    k := k + 1
    for r in subs do
      if let .sub a b := r then
        if a == x && !out.contains b then out := out.push b
  return out

/-- `p` and every property above it by the `subProp` rules. -/
def propsAbove (subProps : Array Rule) (p : Nat) : Array Nat := Id.run do
  let mut out := #[p]
  let mut k := 0
  while k < out.size do
    let x := out[k]!
    k := k + 1
    for r in subProps do
      if let .subProp a b := r then
        if a == x && !out.contains b then out := out.push b
  return out

/-- Judge one held fact against each end rule of its relation. -/
def judgeHeld (c : Ctx) (o : Onto) (h : HeldRec) : Array HeldJudged := Id.run do
  let rs := o.rules.map (·.rule)
  let subs := rs.filter fun r => match r with | .sub .. => true | _ => false
  let subProps := rs.filter fun r => match r with | .subProp .. => true | _ => false
  let disjs := rs.filter fun r => match r with | .disj .. => true | _ => false
  let types := o.terms.filter fun i => (c.term i).kind.isClass
  let src := if h.fromShadow then s!"shadow fact {h.at_}" else s!"held fact {h.at_}"
  let oneType (i t : Nat) : Array RuleRec :=
    let up := typesAbove subs t
    #[(⟨.isA i t, src⟩ : RuleRec)] ++
      (types.filter (!up.contains ·)).map fun x => (⟨.notA i x, s!"{src} (a thing has one type)"⟩ : RuleRec)
  let facts : Array RuleRec := #[(⟨.edge h.rel h.srcInd h.tgtInd, src⟩ : RuleRec)] ++
    oneType h.srcInd h.srcType ++ oneType h.tgtInd h.tgtType
  let schema : Array RuleRec := (subs ++ subProps ++ disjs).map fun r => ⟨r, o.name⟩
  let relsUp := propsAbove subProps h.rel
  let ends : List (String × List Rule) := [
    ("source", dedup (rs.filter fun r => match r with | .dom p _ => relsUp.contains p | _ => false).toList),
    ("target", dedup (rs.filter fun r => match r with | .rng p _ => relsUp.contains p | _ => false).toList)]
  let mut out : Array HeldJudged := #[]
  for (side, endRules) in ends do
    for r in endRules do
      let some (min0, depth0) := minimizeWithDepth (schema.push ⟨r, o.name⟩ ++ facts) .incons | continue
      -- every rule shown needed by a countermodel (`minimal_of_witnesses`)
      let (k, minimality) := sharpen { rules := min0, depth := depth0 } .incons
      let (min, depth) := (k.rules, k.depth)
      if !(min.any (·.rule == r)) then continue
      let ruleType := match r with | .dom _ a | .rng _ a => a | _ => 0
      let endType := if side == "source" then h.srcType else h.tgtType
      let key := "\n".intercalate (min.map fun rr => c.ruleText .en rr.rule).toList ++ FKind.heldFact.name
      let thm := if depth == witnessDepth then theoremProved else theoremProvedWith
      let it : Item := {
        id := shortHash key, kind := .heldFact, status := .unconfirmed,
        concepts := #[h.rel, ruleType], ontos := #[o.name], claim := .incons,
        case_ := { real := true, id := shortHash s!"{o.name}/{h.at_}", facts := #[(o.name, #[endType], #[])] },
        verdicts := #[{ where_ := o.name, verdict := "proved", scope := "this data", theorem_ := thm }],
        rules := min,
        proofDepth := depth,
        proof := k.proof,
        minimality }
      out := out.push { onto := o.name, h := h, side := side, ruleType := ruleType, item := it }
  return out

/-- Collect distinct non-empty quotes (deduplicated case-insensitively after trimming). -/
def distinctQuotesOf (facts : Array HeldJudged) : Array String := Id.run do
  let mut seen : Std.HashSet String := {}
  let mut out : Array String := #[]
  for j in facts do
    let qt := trimWs j.h.quote
    if qt.isEmpty then continue
    let k := qt.toLower
    if !seen.contains k then
      seen := seen.insert k
      out := out.push qt
  return out

/-- Judge every held and shadow fact and gather the results per end rule and blind spot. -/
def reviewSchema (c : Ctx) : SchemaReview := Id.run do
  let mut r : SchemaReview := {}
  for o in c.ws.ontos do
    r := { r with
      heldTotal := r.heldTotal + o.heldTotal,
      used := r.used + o.held.size,
      skipped := r.skipped ++ o.heldSkipped.map fun (a, b) => (o.name, a, b),
      shadowTotal := r.shadowTotal + o.shadowTotal,
      shadowUsed := r.shadowUsed + o.shadow.size,
      shadowSkipped := r.shadowSkipped ++ o.shadowSkipped.map fun (a, b) => (o.name, a, b) }
    let mut groups : Array ((Nat × String × Nat) × Array HeldJudged) := #[]
    let mut shadowGroups : Array ((Nat × Nat × Nat) × Array HeldJudged) := #[]
    for h in o.held do
      let js := judgeHeld c o h
      if !js.isEmpty then r := { r with proved := r.proved + 1 }
      r := { r with judged := r.judged ++ js }
      for j in js do
        let k := (h.rel, j.side, j.ruleType)
        match groups.findIdx? (·.1 == k) with
        | some i => groups := groups.modify i fun (k, xs) => (k, xs.push j)
        | none => groups := groups.push (k, #[j])
    for h in o.shadow do
      let js := judgeHeld c o h
      if !js.isEmpty then
        r := { r with proved := r.proved + 1, shadowProved := r.shadowProved + 1 }
        let sk := (h.rel, h.srcType, h.tgtType)
        let firstJ := js[0]!
        match shadowGroups.findIdx? (·.1 == sk) with
        | some i => shadowGroups := shadowGroups.modify i fun (k, xs) => (k, xs.push firstJ)
        | none => shadowGroups := shadowGroups.push (sk, #[firstJ])
      r := { r with judged := r.judged ++ js }
      for j in js do
        let k := (h.rel, j.side, j.ruleType)
        match groups.findIdx? (·.1 == k) with
        | some i => groups := groups.modify i fun (k, xs) => (k, xs.push j)
        | none => groups := groups.push (k, #[j])
    for ((rel, side, rt), js) in groups do
      let mut keys : Std.HashSet String := {}
      let mut facts : Array HeldJudged := #[]
      for j in js do
        let key := s!"{heldNameKey j.h.src}|{heldNameKey j.h.tgt}"
        if !keys.contains key then
          keys := keys.insert key
          facts := facts.push j
      let accepted := (o.accepted.filter (· == rel)).size
      let mut seen : Array (Nat × Nat) := #[]
      for j in facts do
        let t := if side == "source" then j.h.srcType else j.h.tgtType
        match seen.findIdx? (·.1 == t) with
        | some i => seen := seen.modify i fun (t, n) => (t, n + 1)
        | none => seen := seen.push (t, 1)
      seen := seen.qsort fun a b => a.2 > b.2 || (a.2 == b.2 && (c.term a.1).name < (c.term b.1).name)
      let top := match seen[0]?, seen[1]? with
        | some (t, n), some (_, m) => if n > m then some t else none
        | some (t, _), none => some t
        | none, _ => none
      let hasHeld := facts.any fun j => !j.h.fromShadow
      let topQuoteOk := match top with
        | some t =>
          if hasHeld then true
          else
            let supportingTop := facts.filter fun j =>
              (if side == "source" then j.h.srcType else j.h.tgtType) == t
            (distinctQuotesOf supportingTop).size ≥ 2
        | none => false
      let proposal := if facts.size ≥ 2 && facts.size > accepted && topQuoteOk then top.filter (· != rt) else none
      r := { r with rules := r.rules.push { onto := o.name, rel := rel, side := side, ruleType := rt,
                                            facts := facts, accepted := accepted, seen := seen, proposal := proposal } }
    for ((rel, obsSrc, obsTgt), js) in shadowGroups do
      let mut keys : Std.HashSet String := {}
      let mut facts : Array HeldJudged := #[]
      for j in js do
        let key := s!"{heldNameKey j.h.src}|{heldNameKey j.h.tgt}"
        if !keys.contains key then
          keys := keys.insert key
          facts := facts.push j
      let quotes := distinctQuotesOf facts
      let accepted := (o.accepted.filter (· == rel)).size
      if quotes.size ≥ 2 && facts.size > accepted then
        let schemaSrc := o.rules.findSome? fun rr => match rr.rule with
          | .dom p a => if p == rel then some a else none
          | _ => none
        let schemaTgt := o.rules.findSome? fun rr => match rr.rule with
          | .rng p a => if p == rel then some a else none
          | _ => none
        let pattern := if schemaSrc == some obsTgt && schemaTgt == some obsSrc && obsSrc != obsTgt then
            "reversed_direction"
          else "type_mismatch"
        r := { r with blindSpots := r.blindSpots.push {
          onto := o.name, rel := rel, pattern := pattern,
          schemaSource := schemaSrc, schemaTarget := schemaTgt,
          observedSource := obsSrc, observedTarget := obsTgt,
          supporting := facts.size, distinctQuotes := quotes.size,
          accepted := accepted, quotes := quotes, facts := facts } }
  let sideRank (s : String) : Nat := if s == "source" then 0 else 1
  let rules := r.rules.qsort fun a b =>
    if a.onto != b.onto then a.onto < b.onto
    else if (c.term a.rel).name != (c.term b.rel).name then (c.term a.rel).name < (c.term b.rel).name
    else sideRank a.side < sideRank b.side
  let blindSpots := r.blindSpots.qsort fun a b =>
    if a.onto != b.onto then a.onto < b.onto
    else if (c.term a.rel).name != (c.term b.rel).name then (c.term a.rel).name < (c.term b.rel).name
    else if a.pattern != b.pattern then a.pattern < b.pattern
    else (c.term a.observedSource).name < (c.term b.observedSource).name
  return { r with rules := rules, blindSpots := blindSpots }

/-- The ontology's Ontology Anything schema with the proposed types, or none
when nothing is proposed for it. -/
def SchemaReview.revised (r : SchemaReview) (c : Ctx) (o : Onto) : Option Json :=
  let props := r.proposals.filter (·.onto == o.name)
  if props.isEmpty || o.schemaJson.isNull then none else
  let rels := (jArr o.schemaJson "relation_types").map fun rt =>
    let rn := (jStr rt "name").getD ""
    props.foldl (fun acc x => match x.proposal with
      | some t => if (c.term x.rel).name == rn then acc.setObjVal! x.side (Json.str (c.term t).name) else acc
      | none => acc) rt
  some (o.schemaJson.setObjVal! "relation_types" (Json.arr rels))

end MetaOntology
