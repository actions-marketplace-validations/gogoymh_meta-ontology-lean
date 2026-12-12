import MetaOntology
open MetaOntology
open Lean (Json toJson)

/-- Prints the term table (id -> IRI) and the individual names of a working folder. -/
def main (args : List String) : IO UInt32 := do
  let dir : System.FilePath := args.head!
  let ws ← loadWorkspace dir
  let (c, _) := buildCtx ws
  let ts := c.ws.sig.terms
  let mut out : Array Json := #[]
  for i in [0:ts.size] do
    out := out.push (Json.mkObj [("id", toJson i), ("iri", Json.str ts[i]!.iri), ("onto", Json.str ts[i]!.onto)])
  IO.println (Json.mkObj [("terms", Json.arr out), ("inds", Json.arr (c.ws.sig.indNames.map Json.str))]).compress
  return 0
