import MetaOntology
open MetaOntology
open Lean (Json)

/-- For every ontology of a working folder: its classes, the classes the engine finds
necessarily empty, and every subclass pair the engine derives (the ontology alone). -/
def main (args : List String) : IO UInt32 := do
  let dir : System.FilePath := args.head!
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
      ("unsat", Json.arr unsat), ("sub", Json.arr subs), ("broken", Json.bool (c.broken.contains o.name))])
  IO.println (Json.arr out).compress
  return 0
