import MetaOntology.Engine.Patch

/-!
# Expressivity probes

For every notation and every construct, write one probe rule with the patch
writer (`Patch.emit`) and read it back (`Patch.validate`). A cell is
`expressed` only when the reader gives back exactly that rule; `no writer`
when no snippet of the notation states it; `fails` when a snippet was written
but the reader gave something else (with the reason). Relations with their own
properties and relations with more than two roles are probed with one file per
notation that has a relation construct of its own (Ontology Anything
`property_graph`, Neo4j OGS, LinkML): `expressed` when the reading has the
reified relation (a class with role properties, and a data property of that
class for an edge property).

`bench/expressivity.py` joins these cells with the conversion losses measured
over the corpora (`bench/results/ohi.json`, `ohi-wild.json`) and the readers'
`unread` lists into `bench/results/expressivity.json` and the README table.
-/

namespace MetaOntology

namespace Expressivity

open Lean Patch

/-- The constructs of the map, each with its probe rule over the probe terms
`A B C` (classes), `p q r` (object properties) and `d` (a data property). -/
def constructs : List (String × String × Rule) :=
  [("subclass", "sub", .sub 0 1), ("disjointness", "disj", .disj 0 1),
   ("domain", "dom", .dom 3 0), ("range", "rng", .rng 3 1),
   ("subproperty", "subProp", .subProp 3 4), ("inverse", "inv", .inv 3 4),
   ("symmetric", "symm", .symm 3), ("transitive", "trans", .trans 3),
   ("functional", "func", .func 3), ("irreflexive", "irrefl", .irrefl 3),
   ("disjoint properties", "disjProp", .disjProp 3 4),
   ("min cardinality", "minCard", .minCard 0 6 1), ("max cardinality", "maxCard", .maxCard 0 6 1),
   ("keys", "key", .key 0 6), ("enums", "enum", .enum 6 ["x", "y"]),
   ("property chains", "chain", .chain 3 4 5),
   ("existential (some values)", "someVal", .someVal 0 3 1), ("universal (only values)", "allVal", .allVal 0 3 1),
   ("union", "union", .union 0 [1, 2])]

def probeNs : String := "https://example.org/probe/"

/-- The probe terms as a notation names them: schema notations that own a
property by its class name it `A.p`. -/
def probeTerms (form : String) : Array TRef :=
  let owned := form == "SQL DDL" || form == "JSON Schema"
  let prop (x : String) (data : Bool := false) : TRef :=
    { iri := probeNs ++ x, name := if owned then s!"A.{x}" else x, isClass := false, data := data }
  #[{ iri := probeNs ++ "A", name := "A", isClass := true }, { iri := probeNs ++ "B", name := "B", isClass := true },
    { iri := probeNs ++ "C", name := "C", isClass := true }, prop "p", prop "q", prop "r", prop "d" true]

/-- The file each schema notation's snippet applies to: the probe terms and nothing more. -/
def probeContext : String → String
  | "SQL DDL" => "CREATE TABLE A (id INTEGER PRIMARY KEY, p INTEGER, q INTEGER, r INTEGER, d VARCHAR(20));\nCREATE TABLE B (id INTEGER PRIMARY KEY);\nCREATE TABLE C (id INTEGER PRIMARY KEY);\n"
  | "JSON Schema" => "{\"$schema\": \"https://json-schema.org/draft/2020-12/schema\", \"$defs\": {\"A\": {\"type\": \"object\", \"properties\": {\"p\": {\"type\": \"object\"}, \"q\": {\"type\": \"object\"}, \"r\": {\"type\": \"object\"}, \"d\": {\"type\": \"string\"}}}, \"B\": {\"type\": \"object\", \"properties\": {}}, \"C\": {\"type\": \"object\", \"properties\": {}}}}"
  | "LinkML" => "id: https://example.org/probe\nname: probe\nprefixes:\n  probe: https://example.org/probe/\ndefault_prefix: probe\nclasses:\n  A:\n    slots: [p, q, r, d]\n  B: {}\n  C: {}\nslots:\n  p:\n    multivalued: true\n  q:\n    multivalued: true\n  r:\n    multivalued: true\n  d:\n    range: string\n    multivalued: true\n"
  | "Neo4j OGS" => "schema: https://neo4j.com/docs/ontology-graph-spec/1.1.0/schema.json\nid: probe\nnodes:\n  a:\n    labels:\n      identifier: A\n    properties:\n      d:\n        type: LIST<STRING>\n  b:\n    labels:\n      identifier: B\nrelationships: {}\n"
  | _ => ""

/-- One cell of the map. -/
structure Cell where
  form : String
  construct : String
  kind : String
  /-- expressed, no writer, fails -/
  status : String
  snippet : String := ""
  how : String := ""
  why : String := ""
  deriving Inhabited

def Cell.toJson (c : Cell) : Json := Json.mkObj [
  ("form", Json.str c.form), ("construct", Json.str c.construct), ("kind", Json.str c.kind),
  ("status", Json.str c.status), ("snippet", Json.str c.snippet), ("how", Json.str c.how), ("why", Json.str c.why)]

/-- Probe every construct in every notation. -/
def probeRules (work : System.FilePath) : IO (Array Cell) := do
  let mut out : Array Cell := #[]
  let mut k := 0
  for form in Patch.forms do
    for (name, kind, r) in constructs do
      k := k + 1
      let nr : NRule := { rule := r, terms := probeTerms form }
      let tgt : Target := { form := form, text := probeContext form }
      match ← emitChecked (work / s!"p{k}") tgt nr with
      | .error e => out := out.push { form, construct := name, kind, status := "no writer", why := e }
      | .ok (s, c) =>
        out := out.push { form, construct := name, kind, status := if c.ok then "expressed" else "fails",
                          snippet := s.text, how := s.how, why := c.why }
  return out

/-! ## Relations with properties and with more than two roles -/

def pgRelationProbe : String :=
  (Json.mkObj [
    ("schema", Json.mkObj [
      ("entity_types", Json.arr (#["Person", "Company", "Buyer", "Seller", "Product"].map fun t =>
        Json.mkObj [("name", Json.str t), ("keys", Json.arr #["id"]), ("properties", Json.mkObj [("id", Json.mkObj [("type", "string")])])])),
      ("relation_types", Json.arr #[
        Json.mkObj [("name", "worksFor"), ("source", "Person"), ("target", "Company"),
          ("properties", Json.mkObj [("since", Json.mkObj [("type", "date"), ("required", true)])])],
        Json.mkObj [("name", "Sale"),
          ("roles", Json.arr #[Json.mkObj [("name", "buyer"), ("type", "Buyer")], Json.mkObj [("name", "seller"), ("type", "Seller")],
            Json.mkObj [("name", "item"), ("type", "Product")]]),
          ("properties", Json.mkObj [("price", Json.mkObj [("type", "number")])])]]),
      ("constraints", Json.arr #[])]),
    ("entities", Json.arr #[]), ("relations", Json.arr #[])]).pretty 100

def ogsRelationProbe : String :=
  "schema: https://neo4j.com/docs/ontology-graph-spec/1.1.0/schema.json\nid: probe\nnodes:\n  person:\n    labels:\n      identifier: Person\n  company:\n    labels:\n      identifier: Company\nrelationships:\n  works-for:\n    type: WORKS_FOR\n    from:\n      node: person\n    to:\n      node: company\n    properties:\n      since:\n        type: DATE\n        must_exist: true\n"

def linkmlRelationProbe : String :=
  "id: https://example.org/probe\nname: probe\nprefixes:\n  probe: https://example.org/probe/\ndefault_prefix: probe\nclasses:\n  Person: {}\n  Company: {}\n  Buyer: {}\n  Seller: {}\n  Product: {}\n  Employment:\n    represents_relationship: true\n    attributes:\n      employee:\n        range: Person\n        relational_role: SUBJECT\n      employer:\n        range: Company\n        relational_role: OBJECT\n      since:\n        range: date\n  Sale:\n    represents_relationship: true\n    attributes:\n      buyer:\n        range: Buyer\n        relational_role: SUBJECT\n      seller:\n        range: Seller\n        relational_role: OBJECT\n      item:\n        range: Product\n        relational_role: OTHER_ROLE\n      price:\n        range: float\n"

/-- The reified relation classes of a reading: a class with two or more role
properties (`dom ρ X` with `rng ρ T`, or `allVal X ρ T`: values of a class),
its role count and whether it has a data property of its own (`dom π X`, or a
cardinality of `X` on `π`). -/
def reified (g : Sig) (rs : Array Rule) : Array (String × Nat × Bool) := Id.run do
  let mut roles : Std.HashMap Nat (Array Nat) := {}
  let mut dataOf : Std.HashMap Nat Bool := {}
  let rngd : Std.HashSet Nat := rs.foldl (fun s r => match r with | .rng p _ => s.insert p | _ => s) {}
  let isData (p : Nat) := (g.term p).kind == .data
  let addRole (m : Std.HashMap Nat (Array Nat)) (x p : Nat) :=
    let cur := m.getD x #[]
    if cur.contains p then m else m.insert x (cur.push p)
  for r in rs do
    match r with
    | .dom p x =>
      if isData p then dataOf := dataOf.insert x true
      else if rngd.contains p then roles := addRole roles x p
    | .allVal x p _ => if !isData p then roles := addRole roles x p
    | .minCard x p _ | .maxCard x p _ => if isData p then dataOf := dataOf.insert x true
    | _ => pure ()
  return (roles.toArray.filter (·.2.size ≥ 2)).map fun (x, ps) => ((g.term x).name, ps.size, dataOf.getD x false)

/-- Probe the relation constructs. -/
def probeRelations (work : System.FilePath) : IO (Array Cell) := do
  let mut out : Array Cell := #[]
  for (form, file, text) in [("Ontology Anything", "probe.json", pgRelationProbe),
                             ("Neo4j OGS", "probe.neo4j.yaml", ogsRelationProbe),
                             ("LinkML", "probe.linkml.yaml", linkmlRelationProbe)] do
    let (g, on, rs) ← readText (work / s!"rel-{nameKey form}") "probe" file text
    let rel := reified g rs
    let edge := rel.any fun (_, n, d) => n ≥ 2 && d
    let nary := rel.any fun (_, n, _) => n ≥ 3
    let note := s!"reified: {rel.toList.map fun (x, n, d) => s!"{x} ({n} roles{if d then ", a property" else ""})"}; unread {on.unread.size}"
    out := out.push { form, construct := "edge properties", kind := "relation", status := if edge then "expressed" else "fails",
                      snippet := text, how := "read the probe file", why := if edge then note else s!"no relationship class with a property of its own: {note}" }
    -- OGS relationships have two ends: no probe of more roles can be written
    if form != "Neo4j OGS" then
      out := out.push { form, construct := "n-ary relations", kind := "relation", status := if nary then "expressed" else "fails",
                        snippet := text, how := "read the probe file", why := if nary then note else s!"no relationship class with three roles: {note}" }
    else
      out := out.push { form, construct := "n-ary relations", kind := "relation", status := "no writer",
                        why := "an OGS relationship type has one from and one to end" }
  return out

def run (work : System.FilePath) : IO Json := do
  let a ← probeRules work
  let b ← probeRelations work
  return Json.mkObj [("cells", Json.arr ((a ++ b).map Cell.toJson))]

end Expressivity

end MetaOntology
