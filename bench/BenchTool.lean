import MetaOntology

/-!
# `bench-tool`: measurements behind `bench/results/`

    bench-tool merge <folder>        facts of the merge with every mapping file applied as is
    bench-tool judge <in.json>       the judge's verdict on each (rules, claim) item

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
    let alone := c.alone.getD o.name {}
    let own := c.classesOf.getD o.name {}
    for cl in own.toArray.qsort (· < ·) do
      let S := kb.close (hyp [3 * cl])
      let Sa := alone.close (hyp [3 * cl])
      if (alone.clash Sa).isSome then unsatAlone := unsatAlone.push cl
      if (kb.clash S).isSome then
        unsatMerged := unsatMerged.push cl
        continue
      for d in classAtoms S do
        if d != cl && own.contains d && !Sa.contains (3 * d) then
          -- skip classes that are empty in the merge: everything is below them
          newSub := newSub.push (Json.arr #[Json.str (c.label cl), Json.str (c.label d)])
  return Json.mkObj [("mappings", Json.num nMap), ("unsat_merged", labels c unsatMerged),
                     ("unsat_alone", labels c unsatAlone), ("new_sub", Json.arr newSub)]

def judgeAll (input : Json) : Json := Json.arr ((jArr input "items").map fun it =>
  let rules := (jArr it "rules").filterMap Rule.ofJson?
  let claims := (jArr it "claims").filterMap Claim.ofJson?
  Json.arr (claims.map fun cl => Json.str (verdictName (judge rules.toList cl))))

def main (args : List String) : IO UInt32 := do
  match args with
  | ["merge", d] => IO.println (← mergeFacts d).compress; return 0
  | ["judge", f] =>
    match ← readJsonFile f with
    | .ok j => IO.println (judgeAll j).compress; return 0
    | .error e => IO.eprintln e; return 2
  | _ => IO.eprintln "usage: bench-tool merge <folder> | judge <in.json>"; return 2
