import MetaOntology

/-!
# `bench-tool`: measurements behind `bench/results/`

    bench-tool merge <folder>        facts of the merge with every mapping file applied as is
    bench-tool judge <in.json>       the judge's verdict on each (rules, claim) item
    bench-tool triples <file>        the triples `check` reads from one file, as N-Triples
    bench-tool classes <folder>      per ontology: its classes, the ones found necessarily
                                     empty, and every subclass pair derived from it alone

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

def ntTerm : Node → String
  | .iri s => s!"<{s}>"
  | .blank s => s!"_:{s}"
  | .lit v dt lang =>
    let q := "\"" ++ (((v.replace "\\" "\\\\").replace "\"" "\\\"").replace "\n" "\\n" |>.replace "\r" "\\r") ++ "\""
    if lang != "" then s!"{q}@{lang}" else if dt != "" then s!"{q}^^<{dt}>" else q

/-- The triples of one file, the way `check` reads it, one N-Triples line each. -/
def dumpTriples (f : System.FilePath) : IO UInt32 := do
  match ← readSource f "b" with
  | .triples form ts bad =>
    for t in ts do IO.println s!"{ntTerm t.s} <{t.p}> {ntTerm t.o} ."
    IO.eprintln s!"{form}: {ts.size} triples, {bad.size} lines not read"
    return 0
  | .json _ => IO.eprintln "JSON that is not JSON-LD"; return 1
  | .sqlDdl _ => IO.eprintln "SQL DDL has no RDF triples"; return 1
  | .graphqlSdl _ => IO.eprintln "GraphQL SDL has no RDF triples"; return 1
  | .unread why => IO.eprintln why; return 1

/-- Per ontology: classes, classes the engine finds necessarily empty, and every
subclass pair it derives (each ontology alone). -/
def classFacts (dir : System.FilePath) : IO Json := do
  let ws ← loadWorkspace dir
  let (c, _) := buildCtx ws
  let mut out : Array Json := #[]
  for o in c.ws.ontos do
    let alone := c.alone.getD o.name {}
    let own := c.classesOf.getD o.name {}
    let mut unsat : Array Json := #[]
    let mut subs : Array Json := #[]
    let mut classes : Array Json := #[]
    for cl in own.toArray.qsort (· < ·) do
      classes := classes.push (Json.str (c.term cl).iri)
      let S := alone.close (hyp [3 * cl])
      if (alone.clash S).isSome then
        unsat := unsat.push (Json.str (c.term cl).iri)
        continue
      for d in classAtoms S do
        if d != cl then subs := subs.push (Json.arr #[Json.str (c.term cl).iri, Json.str (c.term d).iri])
    out := out.push (Json.mkObj [("name", Json.str o.name), ("classes", Json.arr classes),
      ("unsat", Json.arr unsat), ("sub", Json.arr subs), ("unread", jsonStrs o.unread)])
  return Json.arr out

def main (args : List String) : IO UInt32 := do
  match args with
  | ["merge", d] => IO.println (← mergeFacts d).compress; return 0
  | ["judge", f] =>
    match ← readJsonFile f with
    | .ok j => IO.println (judgeAll j).compress; return 0
    | .error e => IO.eprintln e; return 2
  | ["triples", f] => dumpTriples f
  | ["classes", d] => IO.println (← classFacts d).compress; return 0
  | _ => IO.eprintln "usage: bench-tool merge <folder> | judge <in.json> | triples <file> | classes <folder>"; return 2
