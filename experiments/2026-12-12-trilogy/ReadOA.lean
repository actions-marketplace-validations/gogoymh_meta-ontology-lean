import Lean.Data.Json
open Lean

def str (j : Json) (k : String) : String :=
  match (j.getObjValD k).getStr? with
  | .ok s => s
  | .error _ => "-"

def arr (j : Json) (k : String) : Array Json :=
  match (j.getObjValD k).getArr? with
  | .ok a => a
  | .error _ => #[]

def main (args : List String) : IO Unit := do
  for path in args do
    let text ← IO.FS.readFile path
    match Json.parse text with
    | .error e => IO.eprintln s!"{path}: parse error: {e}"
    | .ok j =>
      let schema := j.getObjValD "schema"
      IO.println s!"{path}: entity_types {(arr schema "entity_types").size}, relation_types {(arr schema "relation_types").size}, constraints {(arr schema "constraints").size}, entities {(arr j "entities").size}, relations {(arr j "relations").size}"
      for t in arr schema "entity_types" do
        IO.println s!"  type {str t "name"} subclass_of={str t "subclass_of"} iri={str t "iri"} same_as={(arr t "same_as").size}"
      for r in arr schema "relation_types" do
        IO.println s!"  relation {str r "name"}: {str r "source"} -> {str r "target"} cardinality={str r "cardinality"}"
      for c in arr schema "constraints" do
        IO.println s!"  constraint {str c "kind"} on {str c "target"}"
