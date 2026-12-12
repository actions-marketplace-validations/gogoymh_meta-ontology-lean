import MetaOntology.Engine.Report

/-!
# Export to auto-ontology-mcp

Mappings with status `match` or `difference` become `save_concept` arguments;
`same` mappings whose types have corresponding keys also become
`set_relationship` arguments (a join). Relation names are fixed: same `same_as`,
narrower `is_a`, broader `is_a` in the other direction, overlaps `overlaps`,
disjoint `disjoint_with`.
-/

namespace MetaOntology

open Lean (Json)

def plainName (label : String) : String :=
  match label.splitOn ":" with
  | [_, n] => n
  | _ :: rest => ":".intercalate rest
  | [] => label

/-- Build the arguments from a report. -/
def exportAom (report : Json) : Json := Id.run do
  let ms := (jArr report "mappings").filter fun m =>
    jStr m "status" == some "match" || jStr m "status" == some "difference"
  -- names that occur in more than one ontology keep their ontology prefix
  let mut seen : Std.HashMap String (Array String) := {}
  for m in ms do
    for side in ["source", "target"] do
      let l := (jStr m side).getD ""
      let n := plainName l
      let prev := seen.getD n #[]
      if !prev.contains l then seen := seen.insert n (prev.push l)
  let nameOf (l : String) : String :=
    let n := plainName l
    if (seen.getD n #[]).size > 1 then l else n
  let mut concepts : Array Json := #[]
  let mut joins : Array Json := #[]
  for m in ms do
    let src := (jStr m "source").getD ""
    let dst := (jStr m "target").getD ""
    let rel := (jStr m "relation").getD ""
    let (from_, to_, verb) := match rel with
      | "same" => (src, dst, "same_as")
      | "narrower" => (src, dst, "is_a")
      | "broader" => (dst, src, "is_a")
      | "overlaps" => (src, dst, "overlaps")
      | _ => (src, dst, "disjoint_with")
    let power := match (m.getObjValD "power") with
      | .null => ""
      | p => s!", check power {(p.getObjValAs? Nat "caught").toOption.getD 0} of {(p.getObjValAs? Nat "tried").toOption.getD 0}"
    let desc := s!"Checked by meta-ontology {toolVersion}: {(jStr m "status").getD ""}, level {(jStr m "level").getD ""}, {(jStr m "scope").getD ""}, theorem {(jStr m "theorem").getD ""}{power}."
    concepts := concepts.push (Json.mkObj [
      ("name", Json.str (nameOf from_)),
      ("relations", Json.arr #[Json.mkObj [
        ("relation", Json.str verb), ("target", Json.str (nameOf to_)),
        ("description", Json.str desc),
        ("evidence", Json.str ((jStr m "sentence").getD ""))]])])
    match m.getObjValD "join" with
    | .null => pure ()
    | j =>
      joins := joins.push (Json.mkObj [
        ("action", "add"),
        ("source", Json.str ((jStr j "source").getD "")),
        ("target", Json.str ((jStr j "target").getD "")),
        ("description", Json.str s!"Same things: {nameOf src} and {nameOf dst}. {desc}")])
  return Json.mkObj [("save_concept", Json.arr concepts), ("set_relationship", Json.arr joins)]

end MetaOntology
