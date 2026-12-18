import MetaOntology

/-!
# `bench-tool`: measurements behind `bench/results/`

    bench-tool merge <folder>        facts of the merge with every mapping file applied as is
    bench-tool propnew <folder>      the new rules about properties the same merge makes (every
                                     one, before the general ones stand for the others), whether
                                     the judge proves each, and the properties left without a pair
    bench-tool judge <in.json>       the judge's verdict on each (rules, claim) item
    bench-tool triples <file>        the triples `check` reads from one file, as N-Triples
    bench-tool classes <folder>      per ontology: its classes, the ones found necessarily
                                     empty, and every subclass pair derived from it alone
    bench-tool minimality <folder>   per report item: whether every rule of its set has a
                                     countermodel of the others (`minimal_of_witnesses`), the
                                     rules the depth-bounded minimization kept that this
                                     dropped, and whether the judge still proves the claim
                                     with one rule removed
    bench-tool conflicts <folder> [part parts]
                                     the 'same' proposals and same-name candidates that add a
                                     rule or a contradiction under strict safety, alone and
                                     two at a time (one share of the pairs with part, parts)

Not part of the shipped command; `scripts/bench.sh` builds and calls it.
-/

open MetaOntology
open Lean (Json)

def labels (c : Ctx) (xs : Array Nat) : Json := Json.arr ((xs.qsort (· < ·)).map fun x => Json.str (c.label x))

/-- Every class that is empty, and every subclass relation between two classes of
one ontology that holds in the merge but not in that ontology alone. -/
def mergeFacts (dir : System.FilePath) : IO Json := do
  let ws ← loadWorkspace dir
  let (c, _) := buildCtx ws
  let ws := c.ws
  let mut kb : KB := {}
  for o in ws.ontos do kb := kb.addAll o.rules
  let mut nMap : Nat := 0
  for p in ws.proposals ++ ws.decisions do
    kb := kb.addAll (mappingRules c p.src p.dst p.rel "mapping")
    nMap := nMap + 1
  let mut unsatMerged : Array Nat := #[]
  let mut unsatAlone : Array Nat := #[]
  let mut newSub : Array Json := #[]
  for o in ws.ontos do
    let own := c.classesOf.getD o.name {}
    for cl in own.toArray.qsort (· < ·) do
      let (S, clash?) := kb.closeAndClash (hyp [3 * cl])
      let Sa := c.aloneCloseOf cl
      if c.aloneIsUnsat cl then unsatAlone := unsatAlone.push cl
      if clash?.isSome then
        unsatMerged := unsatMerged.push cl
        continue
      for d in classAtoms S do
        if d != cl && own.contains d && !Sa.contains (3 * d) then
          -- skip classes that are empty in the merge: everything is below them
          newSub := newSub.push (Json.arr #[Json.str (c.label cl), Json.str (c.label d)])
  return Json.mkObj [("mappings", Json.num nMap), ("unsat_merged", labels c unsatMerged),
                     ("unsat_alone", labels c unsatAlone), ("new_sub", Json.arr newSub)]

/-- Every rule about a property of one ontology that holds in the merge with every
mapping file applied as is and not in that ontology alone, found by the search the
check runs (`searchProps`) without its limit per property, each confirmed the way
the report confirms its items; and the properties that can have no pair only in the
merge. Every property is searched, not only those the check takes as touched
(`propFindings`): the rules of the others follow from rules the check finds, and are
counted in `beyond`. A rule is `[kind, property, target]`, the target empty for a rule about one
property. -/
def propFacts (dir : System.FilePath) : IO Json := do
  let ws ← loadWorkspace dir
  let (c, _) := buildCtx ws
  let ws := c.ws
  let ms := (ws.proposals ++ ws.decisions).map fun p =>
    ({ cand := { src := p.src, dst := p.dst, rel := p.rel }, rel := some p.rel } : Decision)
  let mut kb : KB := {}
  for o in ws.ontos do kb := kb.addAll o.rules
  for d in ms do
    kb := kb.addAll (mappingRules c d.cand.src d.cand.dst d.cand.rel "mapping")
  let reach := propFindings c kb ms 1000000
  let props := (Array.range c.ws.sig.terms.size).filter fun p =>
    c.isProp p && (c.term p).onto != "" && (c.alonePropOf p).clash.isNone
  let found := searchProps c kb props 1000000
  let dead := (props.zip found).filterMap fun (p, cl, _) => cl.map fun rs =>
    ({ kind := .unusable, onto := (c.term p).onto, claim := .prop (.unusable p), support := rs } : Finding)
  let fresh := found.flatMap (·.2)
  let confirmed (f : Finding) : Bool :=
    match confirmClaim (f.support.filterMap (kb.rules[·]?)) f.claim
        (Thunk.mk fun _ => (kb.widerSupport f.claim).filterMap (kb.rules[·]?)) with
    | some _ => true
    | none => false
  let row (f : Finding) : Option Json := match f.claim with
    | .prop r =>
      let ts := r.terms.map fun t => Json.str (c.label t)
      some (Json.arr #[Json.str r.form.1, ts[0]?.getD (Json.str ""), ts[1]?.getD (Json.str "")])
    | _ => none
  return Json.mkObj [("mappings", Json.num ms.size),
    ("beyond", Json.arr ((dead ++ fresh).filter (fun f => !(reach.1 ++ reach.2).any (·.claim == f.claim)) |>.filterMap row)),
    ("new", Json.arr (fresh.filterMap row)), ("unusable", Json.arr (dead.filterMap row)),
    ("unconfirmed", Json.arr (((dead ++ fresh).filter (!confirmed ·)).filterMap row))]

def judgeAll (input : Json) : Json := Json.arr ((jArr input "items").map fun it =>
  let rules := (jArr it "rules").filterMap Rule.ofJson?
  let claims := (jArr it "claims").filterMap Claim.ofJson?
  Json.arr (claims.map fun cl => Json.str (verdictName (judge rules.toList cl))))

def ntTerm : Node → String
  | .iri s => s!"<{s}>"
  | .blank s => s!"_:{s}"
  | .lit v dt lang =>
    let q := "\"" ++ (((v.replace "\\" "\\\\").replace "\"" "\\\"").replace "\n" "\\n" |>.replace "\r" "\\r") ++ "\""
    if lang != "" then s!"{q}@{lang}" else if dt != "" then s!"{q}^^<{dt}>" else q

/-- The triples of one file, the way `check` reads it, one N-Triples line each. -/
def dumpTriples (f : System.FilePath) : IO UInt32 := do
  match (← readSource f "b").1 with
  | .triples form ts bad =>
    for t in ts do IO.println s!"{ntTerm t.s} <{t.p}> {ntTerm t.o} ."
    IO.eprintln s!"{form}: {ts.size} triples, {bad.size} lines not read"
    return 0
  | .json _ => IO.eprintln "JSON that is not JSON-LD"; return 1
  | .sqlDdl _ => IO.eprintln "SQL DDL has no RDF triples"; return 1
  | .graphqlSdl _ => IO.eprintln "GraphQL SDL has no RDF triples"; return 1
  | .linkml .. => IO.eprintln "LinkML has no RDF triples"; return 1
  | .ogs .. => IO.eprintln "Neo4j OGS has no RDF triples"; return 1
  | .unread why => IO.eprintln why; return 1

/-- Per ontology: classes, classes the engine finds necessarily empty, and every
subclass pair it derives (each ontology alone). -/
def classFacts (dir : System.FilePath) : IO Json := do
  let ws ← loadWorkspace dir
  let (c, _) := buildCtx ws
  let mut out : Array Json := #[]
  for o in c.ws.ontos do
    let own := c.classesOf.getD o.name {}
    let mut unsat : Array Json := #[]
    let mut subs : Array Json := #[]
    let mut classes : Array Json := #[]
    for cl in own.toArray.qsort (· < ·) do
      classes := classes.push (Json.str (c.term cl).iri)
      let S := c.aloneCloseOf cl
      if c.aloneIsUnsat cl then
        unsat := unsat.push (Json.str (c.term cl).iri)
        continue
      for d in classAtoms S do
        if d != cl && own.contains d then subs := subs.push (Json.arr #[Json.str (c.term cl).iri, Json.str (c.term d).iri])
    out := out.push (Json.mkObj [("name", Json.str o.name), ("classes", Json.arr classes),
      ("unsat", Json.arr unsat), ("sub", Json.arr subs), ("unread", jsonStrs o.unread)])
  return Json.arr out

/-- Per ontology alone (the ontologies named in `only`): every subclass pair and
empty class the search (`KB`) derives, confirmed from the rules the search names
for it by `confirmClaim`, the step the report's items use. A finding it does not
confirm reaches the report as undecided. -/
def confirmFacts (dir : System.FilePath) (only : List String) : IO Json := do
  let ws ← loadWorkspace dir
  let (c, _) := buildCtx ws
  let mut checked : Nat := 0
  let mut bad : Array Json := #[]
  for o in c.ws.ontos do
    if !only.contains o.name then continue
    let some kb := c.alone.get? o.name | continue
    let own := c.classesOf.getD o.name {}
    for cl in own.toArray.qsort (· < ·) do
      -- `buildCtx` searched every class already; only an empty class is searched
      -- again, for the rules behind its clash
      let mut items : Array (Claim × Array Nat × String) := #[]
      if c.aloneIsUnsat cl then
        if let (_, some r) := kb.closeAndClash (hyp [3 * cl]) then items := items.push (.empty cl, r, "empty")
      else
        let S := c.aloneCloseOf cl
        for d in classAtoms S do
          if d != cl && own.contains d then items := items.push (.sub cl d, pathRules kb S (3 * d), (c.term d).iri)
      for (claim, support, what) in items do
        checked := checked + 1
        let rs := support.filterMap (kb.rules[·]?)
        if (confirmClaim rs claim (Thunk.mk fun _ => (kb.widerSupport claim).filterMap (kb.rules[·]?))).isNone then
          bad := bad.push (Json.arr #[Json.str o.name, Json.str (c.term cl).iri, Json.str what])
  return Json.mkObj [("checked", Json.num checked), ("unconfirmed", Json.arr bad)]

/-- Strict safety, two mappings at a time: each 'same' proposal checked against the
ontologies alone, and each pair of proposals checked together (`checkCandidate`
rejects a new rule, an emptied class or a contradiction). A set of proposals that
can all stay 'same' has no single and no pair here, so the largest such set of
correct ones bounds what any choice can keep (conflicts of three or more are not
counted, so the bound is optimistic). With `part` and `parts`, only the pairs
whose first proposal `i` has `i % parts == part` are checked, so several
processes can share a large set (the singles are the same in every share). -/
def sameConflicts (dir : System.FilePath) (part : Nat := 0) (parts : Nat := 1) : IO Json := do
  let ws ← loadWorkspace dir
  let (c, _) := buildCtx ws
  -- disjointness in an ontology alone, remembered for the run as `check` does
  let memo ← AloneDisjMemo.new
  let c : Ctx := { c with aloneDisjMemo := some memo }
  let ws := c.ws
  let mut kb : KB := {}
  for o in ws.ontos do
    if !c.broken.contains o.name then kb := kb.addAll o.rules
  let isCls (i : Nat) : Bool := (c.term i).kind.isClass
  let mut ps := (ws.proposals.filter fun p => p.rel == .same && isCls p.src && isCls p.dst) |>.map fun p => (p.src, p.dst)
  -- the same-name candidates `check` adds as well
  let mut byName : Std.HashMap String (Array Nat) := {}
  for o in ws.ontos do
    if o.isLayer then continue
    for i in o.terms do
      if isCls i then byName := pushMap byName (nameKey (c.term i).name) i
  for (_, ids) in byName.toArray.qsort (fun a b => a.1 < b.1) do
    for i in [0:ids.size] do
      for j in [i+1:ids.size] do
        let (a, b) := (ids[i]!, ids[j]!)
        if (c.term a).onto != (c.term b).onto && !ps.any (fun (x, y) => (x == a && y == b) || (x == b && y == a)) then
          ps := ps.push (a, b)
  let mut nodes : Array Json := #[]
  let mut single : Array Json := #[]
  let mut pairs : Array Json := #[]
  for i in [0:ps.size] do
    let (x, y) := ps[i]!
    nodes := nodes.push (Json.arr #[Json.str (c.label x), Json.str (c.label y)])
    -- only whether a check rejects is read, so each stops at its first new rule
    if (checkCandidate c kb x y .same (maxNew := 1)).rejected then
      single := single.push (Json.num i)
      continue
    -- one share of the pairs: the proposals `i` with `i % parts == part`
    if i % parts != part then continue
    let kbi := kb.addAll (mappingRules c x y .same "mapping")
    for j in [i+1:ps.size] do
      let (x2, y2) := ps[j]!
      if (checkCandidate c kbi x2 y2 .same (maxNew := 1)).rejected then pairs := pairs.push (Json.arr #[Json.num i, Json.num j])
  IO.eprintln s!"conflicts: {ps.size} 'same' proposals, {single.size} alone, {pairs.size} pairs (share {part} of {parts})"
  return Json.mkObj [("nodes", Json.arr nodes), ("single", Json.arr single), ("pairs", Json.arr pairs)]

/-- Per report item (`check`'s items and the schema review's): its minimality,
the rules `sharpen` dropped from the set the depth-bounded minimization of the
engine before MOL-134 reported, and whether the judge (every depth within
`judgeBudget`) still proves the claim from the reported set with one rule removed. -/
def minimalityFacts (dir : System.FilePath) : IO Json := do
  let ws ← loadWorkspace dir
  let r ← runForCertificate ws
  let c := r.a.ctx
  let out := r.items.map fun it =>
    let rs := it.rules.map (·.rule)
    let proved := (it.verdicts[0]?.map (·.verdict)) == some "proved"
    let oneShort := proved && (List.range rs.size).any fun i =>
      let wl := (rs.eraseIdx! i).toList
      (affordableDepths wl progressiveDepths).any fun d => (judgeWith d wl it.claim).isProved
    let checked := match it.minimality.models? with
      | some ms => minimalCheck rs.toList it.claim ms
      | none => false
    let unchecked := it.minimality.witnesses.zipIdx.filterMap fun (w, i) => match w with
      | .error why => some (Json.mkObj [("rule", Json.str (c.ruleText .en rs[i]!)), ("reason", Json.str (why.text .en))])
      | .ok _ => none
    Json.mkObj [
      ("id", Json.str it.id), ("kind", Json.str it.kind.name), ("status", Json.str it.status.name),
      ("claim_proved", Json.bool proved), ("rules", Json.num rs.size),
      ("core", Json.bool (rs.all Rule.isCore)),
      ("minimality", Json.str (if it.minimality.proved then "proved" else "unchecked")),
      ("witnesses_check", Json.bool checked),
      ("not_proved", Json.bool it.minimality.notProved),
      ("unchecked", Json.arr unchecked),
      ("dropped", Json.arr (it.minimality.dropped.map fun rr => Json.str (c.ruleText .en rr.rule))),
      ("kept", Json.arr (it.rules.map fun rr => Json.str (c.ruleText .en rr.rule))),
      ("not_minimal_after", Json.bool oneShort)]
  return Json.arr out


def main (args : List String) : IO UInt32 := do
  match args with
  | ["merge", d] => IO.println (← mergeFacts d).compress; return 0
  | ["propnew", d] => IO.println (← propFacts d).compress; return 0
  | ["judge", f] =>
    match ← readJsonFile f with
    | .ok j => IO.println (judgeAll j).compress; return 0
    | .error e => IO.eprintln e; return 2
  | ["triples", f] => dumpTriples f
  | ["classes", d] => IO.println (← classFacts d).compress; return 0
  | ["confirm", d, names] =>
    let only := ((← IO.FS.readFile names).splitOn "\n").filter (· != "")
    IO.println (← confirmFacts d only).compress; return 0
  | ["expressivity", work] =>
    IO.println (← Expressivity.run work).compress; return 0
  | ["conflicts", d] => IO.println (← sameConflicts d).compress; return 0
  | ["minimality", d] => IO.println (← minimalityFacts d).compress; return 0
  | ["conflicts", d, part, parts] =>
    match part.toNat?, parts.toNat? with
    | some k, some n => if k < n then IO.println (← sameConflicts d k n).compress; return 0 else return 2
    | _, _ => IO.eprintln "conflicts: part and parts are numbers"; return 2
  | _ => IO.eprintln "usage: bench-tool merge <folder> | propnew <folder> | judge <in.json> | triples <file> | classes <folder> | confirm <folder> <names file> | conflicts <folder> [part parts] | minimality <folder> | expressivity <work folder>"; return 2
