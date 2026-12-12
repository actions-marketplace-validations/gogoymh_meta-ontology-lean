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

structure SchemaReview where
  /-- held facts with reason `schema_violation` -/
  heldTotal : Nat := 0
  /-- of those, the ones with a relation, a found quote and a type at each end -/
  used : Nat := 0
  /-- (ontology, `<file>#<position>`, reason) of the ones not used -/
  skipped : Array (String × String × String) := #[]
  /-- used held facts proved to break at least one rule -/
  proved : Nat := 0
  judged : Array HeldJudged := #[]
  rules : Array RuleReview := #[]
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

/-- Judge one held fact against each end rule of its relation. -/
def judgeHeld (c : Ctx) (o : Onto) (h : HeldRec) : Array HeldJudged := Id.run do
  let rs := o.rules.map (·.rule)
  let subs := rs.filter fun r => match r with | .sub .. => true | _ => false
  let disjs := rs.filter fun r => match r with | .disj .. => true | _ => false
  let types := o.terms.filter fun i => (c.term i).kind.isClass
  let src := s!"held fact {h.at_}"
  let oneType (i t : Nat) : Array RuleRec :=
    let up := typesAbove subs t
    #[(⟨.isA i t, src⟩ : RuleRec)] ++
      (types.filter (!up.contains ·)).map fun x => (⟨.notA i x, s!"{src} (a thing has one type)"⟩ : RuleRec)
  let facts : Array RuleRec := #[(⟨.edge h.rel h.srcInd h.tgtInd, src⟩ : RuleRec)] ++
    oneType h.srcInd h.srcType ++ oneType h.tgtInd h.tgtType
  let schema : Array RuleRec := (subs ++ disjs).map fun r => ⟨r, o.name⟩
  let ends : List (String × List Rule) := [
    ("source", dedup (rs.filter fun r => match r with | .dom p _ => p == h.rel | _ => false).toList),
    ("target", dedup (rs.filter fun r => match r with | .rng p _ => p == h.rel | _ => false).toList)]
  let mut out : Array HeldJudged := #[]
  for (side, endRules) in ends do
    for r in endRules do
      let some min := minimize (schema.push ⟨r, o.name⟩ ++ facts) .incons | continue
      if !(min.any (·.rule == r)) then continue
      let ruleType := match r with | .dom _ a | .rng _ a => a | _ => 0
      let endType := if side == "source" then h.srcType else h.tgtType
      let key := "\n".intercalate (min.map fun rr => c.ruleText .en rr.rule).toList ++ FKind.heldFact.name
      let it : Item := {
        id := shortHash key, kind := .heldFact, status := .unconfirmed,
        concepts := #[h.rel, ruleType], ontos := #[o.name], claim := .incons,
        case_ := { real := true, id := shortHash s!"{o.name}/{h.at_}", facts := #[(o.name, #[endType], #[])] },
        verdicts := #[{ where_ := o.name, verdict := "proved", scope := "this data", theorem_ := theoremProved }],
        rules := min }
      out := out.push { onto := o.name, h := h, side := side, ruleType := ruleType, item := it }
  return out

/-- Judge every held fact and gather the results per end rule. -/
def reviewSchema (c : Ctx) : SchemaReview := Id.run do
  let mut r : SchemaReview := {}
  for o in c.ws.ontos do
    r := { r with heldTotal := r.heldTotal + o.heldTotal, used := r.used + o.held.size,
                  skipped := r.skipped ++ o.heldSkipped.map fun (a, b) => (o.name, a, b) }
    let mut groups : Array ((Nat × String × Nat) × Array HeldJudged) := #[]
    for h in o.held do
      let js := judgeHeld c o h
      if !js.isEmpty then r := { r with proved := r.proved + 1 }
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
      let proposal := if facts.size ≥ 2 && facts.size > accepted then top.filter (· != rt) else none
      r := { r with rules := r.rules.push { onto := o.name, rel := rel, side := side, ruleType := rt,
                                            facts := facts, accepted := accepted, seen := seen, proposal := proposal } }
  let sideRank (s : String) : Nat := if s == "source" then 0 else 1
  let rules := r.rules.qsort fun a b =>
    if a.onto != b.onto then a.onto < b.onto
    else if (c.term a.rel).name != (c.term b.rel).name then (c.term a.rel).name < (c.term b.rel).name
    else sideRank a.side < sideRank b.side
  return { r with rules := rules }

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
