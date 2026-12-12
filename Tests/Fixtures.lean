import MetaOntology

/-!
# Test fixtures

Small working folders written from code, so each fault or harmless change is a
visible edit of a clean base.
-/

namespace Tests

open MetaOntology
open Lean (Json)

/-- Each test process works in a folder of its own, so test runs started at the
same time never remove each other's files. -/
initialize workRootRef : IO.Ref System.FilePath ← do
  IO.mkRef (("." : System.FilePath) / ".lake" / "test-work" / s!"p{← IO.Process.getPID}")

def workRoot : IO System.FilePath := workRootRef.get

/-- Write a working folder from (relative path, content) pairs. -/
def mkWs (name : String) (files : List (String × String)) : IO System.FilePath := do
  let dir := (← workRoot) / name
  if ← dir.pathExists then IO.FS.removeDirAll dir
  for (p, c) in files do
    let f := dir / p
    if let some par := f.parent then IO.FS.createDirAll par
    IO.FS.writeFile f c
  IO.FS.createDirAll dir
  return dir

/-! ## N-Triples -/

def rdfNs := "http://www.w3.org/1999/02/22-rdf-syntax-ns#"
def rdfsNs := "http://www.w3.org/2000/01/rdf-schema#"
def owlNs := "http://www.w3.org/2002/07/owl#"
def xsdNs := "http://www.w3.org/2001/XMLSchema#"
def schemaNs := "https://schema.org/"

def iri (s : String) : String := s!"<{s}>"
def lit (s : String) : String := s!"\"{s}\""
def nnInt (n : Nat) : String := s!"\"{n}\"^^<{xsdNs}nonNegativeInteger>"

def tr (s p o : String) : String := s!"{s} {p} {o} ."

def typeOf (s t : String) : String := tr s (iri (rdfNs ++ "type")) t
def owlClass (s : String) : String := typeOf s (iri (owlNs ++ "Class"))
def subOf (a b : String) : String := tr a (iri (rdfsNs ++ "subClassOf")) b
def disjWith (a b : String) : String := tr a (iri (owlNs ++ "disjointWith")) b
def objProp (p : String) : String := typeOf p (iri (owlNs ++ "ObjectProperty"))
def domOf (p a : String) : String := tr p (iri (rdfsNs ++ "domain")) a
def rngOf (p a : String) : String := tr p (iri (rdfsNs ++ "range")) a
def comment (s t : String) : String := tr s (iri (rdfsNs ++ "comment")) (lit t)
def eqClass (a b : String) : String := tr a (iri (owlNs ++ "equivalentClass")) b
def subPropOf (p q : String) : String := tr p (iri (rdfsNs ++ "subPropertyOf")) q

/-- `a` has at least / at most `n` values of `p`, as an OWL restriction on a blank node. -/
def cardRestr (a p : String) (kind : String) (n : Nat) (blank : String) : List String :=
  [subOf a s!"_:{blank}", typeOf s!"_:{blank}" (iri (owlNs ++ "Restriction")),
   tr s!"_:{blank}" (iri (owlNs ++ "onProperty")) p,
   tr s!"_:{blank}" (iri (owlNs ++ kind)) (nnInt n)]

def ntFile (ls : List String) : String := "\n".intercalate ls ++ "\n"

def A (s : String) : String := iri s!"http://a.example/{s}"
def B (s : String) : String := iri s!"http://b.example/{s}"
def C (s : String) : String := iri s!"http://c.example/{s}"

def baseA : List String := [
  owlClass (A "Agent"), owlClass (A "Person"), owlClass (A "Company"), owlClass (A "Order"),
  subOf (A "Person") (A "Agent"), subOf (A "Company") (A "Agent"),
  disjWith (A "Person") (A "Company"),
  comment (A "Person") "A human being who buys.",
  objProp (A "placedBy"), domOf (A "placedBy") (A "Order"), rngOf (A "placedBy") (A "Agent")]

def baseB : List String := [
  owlClass (B "Actor"), owlClass (B "Human"), owlClass (B "Firm"), owlClass (B "Purchase"),
  subOf (B "Human") (B "Actor"), subOf (B "Firm") (B "Actor"),
  disjWith (B "Human") (B "Firm"),
  objProp (B "buyer"), domOf (B "buyer") (B "Purchase"), rngOf (B "buyer") (B "Actor")]

def casesJson (cs : List (String × String)) : String :=
  (Json.mkObj [("cases", Json.arr (cs.toArray.map fun (t, k) => Json.mkObj [("type", Json.str t), ("key", Json.str k)]))]).compress

def casesA : List (String × String) :=
  [("Person", "alice"), ("Person", "bob"), ("Company", "acme"), ("Order", "o1"), ("Order", "o2")]
def casesB : List (String × String) :=
  [("Human", "alice"), ("Human", "bob"), ("Firm", "acme"), ("Purchase", "o1"), ("Purchase", "o2")]

def mappingsJson (ms : List (String × String × String)) : String :=
  (Json.mkObj [("mappings", Json.arr (ms.toArray.map fun (a, r, b) =>
    Json.mkObj [("from", Json.str a), ("to", Json.str b), ("relation", Json.str r), ("confidence", Json.num ⟨9, 1⟩)]))]).compress

def baseDecisions : List (String × String × String) :=
  [("a:Person", "same", "b:Human"), ("a:Person", "narrower", "b:Actor"), ("a:placedBy", "same", "b:buyer")]

/-- The clean base: two ontologies, their data, three human decisions. -/
structure Base where
  a : List String := baseA
  b : List String := baseB
  ca : List (String × String) := casesA
  cb : List (String × String) := casesB
  decisions : List (String × String × String) := baseDecisions
  extra : List (String × String) := []

def Base.files (x : Base) : List (String × String) :=
  [("ontologies/a/a.nt", ntFile x.a), ("ontologies/a/cases.json", casesJson x.ca),
   ("ontologies/b/b.nt", ntFile x.b), ("ontologies/b/cases.json", casesJson x.cb),
   ("decisions/decisions.json", mappingsJson x.decisions)] ++ x.extra

/-! ## Running -/

structure Out where
  a : Analysis
  items : Array Item
  json : Json
  md : String

def check (dir : System.FilePath) (lang : Lang := .en) : IO Out := do
  let ws ← loadWorkspace dir
  let a ← analyze ws
  let items := buildItems a
  let r : Run := { a := a, items := items, lang := lang }
  return { a := a, items := items, json := r.json, md := r.markdown }

def runBase (name : String) (x : Base) : IO Out := do
  check (← mkWs name x.files)

/-- Mapping rows as `source|target` -> `status relation`. -/
def verdicts (o : Out) : Std.HashMap String String :=
  (jArr o.json "mappings").foldl (fun m r =>
    m.insert s!"{(jStr r "source").getD ""}|{(jStr r "target").getD ""}"
      s!"{(jStr r "status").getD ""} {(jStr r "relation").getD "-"}") {}

def row? (o : Out) (src dst : String) : Option Json :=
  (jArr o.json "mappings").find? fun r =>
    (jStr r "source" == some src && jStr r "target" == some dst) ||
    (jStr r "source" == some dst && jStr r "target" == some src)

def statusOf (o : Out) (src dst : String) : String :=
  match row? o src dst with
  | some r => (jStr r "status").getD "?"
  | none => "absent"

/-- Items whose concepts include all of these labels. -/
def itemsAbout (o : Out) (labels : List String) : Array Json :=
  (jArr o.json "items").filter fun it =>
    let cs := jStrs it "concepts"
    labels.all cs.contains

def itemIds (o : Out) : Array String := (jArr o.json "items").map fun it => (jStr it "id").getD ""

end Tests
