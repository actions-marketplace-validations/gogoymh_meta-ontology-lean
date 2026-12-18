import MetaOntology.Engine.Conversion

/-!
# Verdicts as native patches

When a check proves a rule ("Project (foaf) is narrower than Project
(schema.org)", a disjointness, a required value, a rule a conversion lost),
`Patch.emit` writes that one rule in the notation of the file it belongs to:
an OWL axiom in the file's own syntax (Turtle, N-Triples, RDF/XML, JSON-LD,
OWL/XML, OWL Functional, Manchester), a SHACL shape, a SQL constraint, a JSON
Schema fragment, a LinkML `slot_usage`, a Neo4j OGS constraint. Only the proved
rule, never a conversion of the file.

Every snippet is checked by reading it back (`Patch.validate`): the file it
applies to (or, for the RDF notations, which read statement by statement, the
declarations of the rule's terms) is read before and after the snippet is
applied, with the same reader the checks use; the rules the snippet adds must
be exactly the intended rule. "Exactly": the intended rule follows from the
added rules and every added rule follows from the intended one (the judge,
with the internal classes of unnamed expressions defined both ways, as in
`Conversion`), and the snippet removes no rule. A snippet that fails is not
offered.
-/

namespace MetaOntology

namespace Patch

open Lean

/-! ## Terms and rules as a target names them -/

/-- A term of a rule, as the target file knows it. `name` is the name the
target uses (`Person`, or `Person.email` for a column or a schema property). -/
structure TRef where
  iri : String
  name : String
  isClass : Bool
  /-- a property whose values are literals -/
  data : Bool := false
  deriving Inhabited, Repr, BEq

/-- One rule over the terms `terms` (its ids index `terms`). -/
structure NRule where
  rule : Rule
  terms : Array TRef
  deriving Inhabited, Repr

def NRule.t (r : NRule) (i : Nat) : TRef := r.terms.getD i default

/-- A rule of a signature, over local term indices. -/
def NRule.ofRule (g : Sig) (r : Rule) : NRule := Id.run do
  let ids := r.terms.foldl (fun (acc : Array Nat) i => if acc.contains i then acc else acc.push i) #[]
  let idx (i : Nat) : Nat := (ids.findIdx? (· == i)).getD 0
  let refs := ids.map fun i =>
    let t := g.term i
    ({ iri := t.iri, name := t.name, isClass := t.kind.isClass, data := t.kind == .data } : TRef)
  return { rule := Conversion.mapTerms idx r, terms := refs }

/-! ## Notations -/

/-- The notations a snippet is written in, by the `form` the reader gave the file. -/
def forms : List String :=
  ["Turtle", "N-Triples", "RDF/XML", "JSON-LD", "OWL/XML", "OWL Functional", "Manchester OWL", "SHACL",
   "SQL DDL", "JSON Schema", "LinkML", "Neo4j OGS"]

/-- The notation a snippet is written in, from the form a file was read as and the
style of its ontology: a JSON file read as JSON Schema is JSON Schema. -/
def formFor (form style : String) : String :=
  if form == "JSON" && style == "json-schema" then "JSON Schema" else form

def isRdfForm (f : String) : Bool := ["Turtle", "N-Triples", "RDF/XML", "JSON-LD", "SHACL"].contains f
/-- Notations read axiom by axiom: a snippet is checked against the declarations of its terms. -/
def isAxiomForm (f : String) : Bool := isRdfForm f || ["OWL/XML", "OWL Functional", "Manchester OWL"].contains f

def fileExt : String → String
  | "Turtle" | "SHACL" => "ttl" | "N-Triples" => "nt" | "RDF/XML" => "rdf" | "JSON-LD" => "jsonld"
  | "OWL/XML" => "owx" | "OWL Functional" => "ofn" | "Manchester OWL" => "omn" | "SQL DDL" => "sql"
  | "JSON Schema" => "json" | "LinkML" => "linkml.yaml" | "Neo4j OGS" => "neo4j.yaml" | _ => "txt"

/-! ## RDF: one triple list, four serializations -/

inductive Node where
  | iri (s : String)
  | bnode (n : Nat)
  | lit (s : String)
  deriving Inhabited, BEq, Repr

abbrev Triple3 := Node × String × Node

def rdfT := V.rdf ++ "type"
def owlC (s : String) : String := V.owl ++ s

/-- Builds triples with fresh blank nodes. -/
structure TB where
  next : Nat := 0
  ts : Array Triple3 := #[]

def TB.fresh (b : TB) : TB × Node := ({ b with next := b.next + 1 }, .bnode b.next)
def TB.add (b : TB) (s : Node) (p : String) (o : Node) : TB := { b with ts := b.ts.push (s, p, o) }

/-- An RDF list of nodes. -/
def TB.list (b : TB) (xs : List Node) : TB × Node :=
  match xs with
  | [] => (b, .iri (V.rdf ++ "nil"))
  | x :: rest =>
    let (b, n) := b.fresh
    let (b, tl) := b.list rest
    let b := b.add n (V.rdf ++ "first") x
    (b.add n (V.rdf ++ "rest") tl, n)

/-- A restriction node `[ owl:onProperty p ; k v ]`. -/
def TB.restr (b : TB) (p : String) (k : String) (v : Node) : TB × Node :=
  let (b, n) := b.fresh
  let b := b.add n rdfT (.iri (owlC "Restriction"))
  let b := b.add n (owlC "onProperty") (.iri p)
  (b.add n k v, n)

def xsdNonNeg (n : Nat) : Node := .lit s!"{n}^^{V.xsd}nonNegativeInteger"

/-- The OWL triples of a rule. `none`: not written in RDF. -/
def rdfTriples (r : NRule) : Option (Array Triple3) := do
  let I (i : Nat) : Node := .iri (r.t i).iri
  let s (i : Nat) : String := (r.t i).iri
  let b : TB := {}
  let b ← match r.rule with
    | .sub a c => some (b.add (I a) V.subClassOf (I c))
    | .disj a c => some (b.add (I a) V.disjointWith (I c))
    | .subProp p q => some (b.add (I p) V.subPropertyOf (I q))
    | .dom p a => some (b.add (I p) V.domain (I a))
    | .rng p a => some (b.add (I p) V.range (I a))
    | .domAny p as =>
      let (b, l) := b.list (as.map I)
      let (b, u) := b.fresh
      let b := (b.add u rdfT (.iri (owlC "Class"))).add u (owlC "unionOf") l
      some (b.add (I p) V.domain u)
    | .rngAny p as =>
      let (b, l) := b.list (as.map I)
      let (b, u) := b.fresh
      let b := (b.add u rdfT (.iri (owlC "Class"))).add u (owlC "unionOf") l
      some (b.add (I p) V.range u)
    | .inv p q => some (b.add (I p) (owlC "inverseOf") (I q))
    | .symm p => some (b.add (I p) rdfT (.iri (owlC "SymmetricProperty")))
    | .trans p => some (b.add (I p) rdfT (.iri (owlC "TransitiveProperty")))
    | .func p => some (b.add (I p) rdfT (.iri (owlC "FunctionalProperty")))
    | .irrefl p => some (b.add (I p) rdfT (.iri (owlC "IrreflexiveProperty")))
    | .disjProp p q => some (b.add (I p) (owlC "propertyDisjointWith") (I q))
    | .minCard a p n =>
      let (b, x) := b.restr (s p) (owlC "minCardinality") (xsdNonNeg n)
      some (b.add (I a) V.subClassOf x)
    | .maxCard a p n =>
      let (b, x) := b.restr (s p) (owlC "maxCardinality") (xsdNonNeg n)
      some (b.add (I a) V.subClassOf x)
    | .someVal a p d =>
      let (b, x) := b.restr (s p) (owlC "someValuesFrom") (I d)
      some (b.add (I a) V.subClassOf x)
    | .allVal a p d =>
      let (b, x) := b.restr (s p) (owlC "allValuesFrom") (I d)
      some (b.add (I a) V.subClassOf x)
    | .union a cs =>
      let (b, l) := b.list (cs.map I)
      let (b, u) := b.fresh
      let b := (b.add u rdfT (.iri (owlC "Class"))).add u (owlC "unionOf") l
      some (b.add (I a) V.subClassOf u)
    | .key a p =>
      let (b, l) := b.list [I p]
      some (b.add (I a) (owlC "hasKey") l)
    | .chain p q t =>
      let (b, l) := b.list [I p, I q]
      some (b.add (I t) (owlC "propertyChainAxiom") l)
    | .enum p vs =>
      let (b, l) := b.list (vs.map Node.lit)
      let (b, d) := b.fresh
      let b := (b.add d rdfT (.iri (V.rdfs ++ "Datatype"))).add d (owlC "oneOf") l
      some (b.add (I p) V.range d)
    | .self a p =>
      let (b, x) := b.restr (s p) (owlC "hasSelf") (.lit s!"true^^{V.xsd}boolean")
      some (b.add (I a) V.subClassOf x)
    | .refl p => some (b.add (I p) rdfT (.iri (owlC "ReflexiveProperty")))
    | _ => none
  return b.ts

/-- Declarations of the rule's terms: what kind each is, nothing else. -/
def rdfDecls (r : NRule) : Array Triple3 :=
  r.terms.map fun t =>
    (.iri t.iri, rdfT, .iri (if t.isClass then owlC "Class" else if t.data then owlC "DatatypeProperty" else owlC "ObjectProperty"))

def escLit (s : String) : String :=
  s.foldl (fun acc c => acc ++ (if c == '"' then "\\\"" else if c == '\\' then "\\\\" else if c == '\n' then "\\n" else c.toString)) ""

/-- A literal node's text and datatype (`v^^dt`). -/
def litParts (v : String) : String × Option String :=
  match v.splitOn "^^" with
  | [x, dt] => (x, some dt)
  | _ => (v, none)

def ntNode : Node → String
  | .iri s => s!"<{s}>"
  | .bnode n => s!"_:p{n}"
  | .lit v => match litParts v with
    | (x, some dt) => s!"\"{escLit x}\"^^<{dt}>"
    | (x, none) => s!"\"{escLit x}\""

def nTriples (ts : Array Triple3) : String :=
  String.join (ts.toList.map fun (s, p, o) => s!"{ntNode s} <{p}> {ntNode o} .\n")

def turtle (ts : Array Triple3) : String :=
  "@prefix owl: <http://www.w3.org/2002/07/owl#> .\n@prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> .\n" ++
  String.join (ts.toList.map fun (s, p, o) =>
    let pp := if p == rdfT then "a" else if p.startsWith V.owl then "owl:" ++ (p.drop V.owl.length).toString
      else if p.startsWith V.rdfs then "rdfs:" ++ (p.drop V.rdfs.length).toString else s!"<{p}>"
    let oo := match o with
      | .iri x => if x.startsWith V.owl then "owl:" ++ (x.drop V.owl.length).toString else s!"<{x}>"
      | n => ntNode n
    s!"{ntNode s} {pp} {oo} .\n")

def xmlEsc (s : String) : String :=
  s.foldl (fun acc c => acc ++ (match c with
    | '&' => "&amp;" | '<' => "&lt;" | '>' => "&gt;" | '"' => "&quot;" | _ => c.toString)) ""

/-- RDF/XML elements (no `rdf:RDF` wrapper), one `rdf:Description` per triple. -/
def rdfXmlBody (ts : Array Triple3) : String :=
  String.join (ts.toList.map fun (s, p, o) =>
    let subj := match s with
      | .iri x => s!"rdf:about=\"{xmlEsc x}\""
      | .bnode n => s!"rdf:nodeID=\"p{n}\""
      | .lit _ => ""
    -- the predicate as a qualified name: split at the last # or /
    let cut := (p.toList.reverse.findIdx? (fun c => c == '#' || c == '/')).getD 0
    let ns := (p.take (p.length - cut)).toString
    let local_ := (p.drop (p.length - cut)).toString
    let obj := match o with
      | .iri x => s!" rdf:resource=\"{xmlEsc x}\"/>"
      | .bnode n => s!" rdf:nodeID=\"p{n}\"/>"
      | .lit v => match litParts v with
        | (x, some dt) => s!" rdf:datatype=\"{xmlEsc dt}\">{xmlEsc x}</pp:{local_}>"
        | (x, none) => s!">{xmlEsc x}</pp:{local_}>"
    s!"  <rdf:Description xmlns:pp=\"{xmlEsc ns}\" {subj}><pp:{local_}{obj}</rdf:Description>\n")

def rdfXmlDoc (body : String) : String :=
  "<?xml version=\"1.0\"?>\n<rdf:RDF xmlns:rdf=\"http://www.w3.org/1999/02/22-rdf-syntax-ns#\">\n" ++ body ++ "</rdf:RDF>\n"

/-- JSON-LD in expanded form: one node object per named subject, blank nodes
nested where they are used, RDF lists as `@list`. -/
partial def jsonLdNodes (ts : Array Triple3) : Array Json :=
  let isB (n : Node) := match n with | .bnode _ => true | _ => false
  let objOf (s : Node) := ts.filter fun (x, _, _) => x == s
  let rec value (fuel : Nat) (o : Node) (typ : Bool) : Json :=
    match o with
    | .iri x => if typ then Json.str x else Json.mkObj [("@id", Json.str x)]
    | .lit v => match litParts v with
      | (x, some dt) => Json.mkObj [("@value", Json.str x), ("@type", Json.str dt)]
      | (x, none) => Json.mkObj [("@value", Json.str x)]
    | .bnode _ =>
      if fuel == 0 then Json.null else
      if (objOf o).any (·.2.1 == V.rdf ++ "first") then Json.mkObj [("@list", Json.arr (items fuel o))]
      else node (fuel - 1) o
  , items (fuel : Nat) (n : Node) : Array Json :=
    if fuel == 0 then #[] else
    match (objOf n).find? (·.2.1 == V.rdf ++ "first"), (objOf n).find? (·.2.1 == V.rdf ++ "rest") with
    | some (_, _, x), some (_, _, rest) => #[value (fuel - 1) x false] ++ (if isB rest then items (fuel - 1) rest else #[])
    | _, _ => #[]
  , node (fuel : Nat) (s : Node) : Json :=
    let own := objOf s
    let types := own.filter (·.2.1 == rdfT)
    let preds := (own.filter (·.2.1 != rdfT)).foldl (fun (acc : Array String) (_, p, _) => if acc.contains p then acc else acc.push p) #[]
    let idPart := match s with | .iri x => [("@id", Json.str x)] | _ => []
    let typePart := if types.isEmpty then [] else [("@type", Json.arr (types.map fun (_, _, o) => value fuel o true))]
    Json.mkObj (idPart ++ typePart ++ preds.toList.map fun p =>
      (p, Json.arr ((own.filter (·.2.1 == p)).map fun (_, _, o) => value fuel o false)))
  let subjects := ts.foldl (fun (acc : Array Node) (s, _, _) => if isB s || acc.contains s then acc else acc.push s) #[]
  subjects.map (node 64)

/-! ## OWL syntaxes axiom by axiom -/

def fnIri (t : TRef) : String := s!"<{t.iri}>"

/-- OWL 2 Functional Syntax axiom. -/
def functionalAxiom (r : NRule) : Option String :=
  let I (i : Nat) := fnIri (r.t i)
  let isD (i : Nat) := (r.t i).data
  let objOrData (p : Nat) (o d : String) := if isD p then d else o
  match r.rule with
  | .sub a c => some s!"SubClassOf({I a} {I c})"
  | .disj a c => some s!"DisjointClasses({I a} {I c})"
  | .subProp p q => some s!"{objOrData p "SubObjectPropertyOf" "SubDataPropertyOf"}({I p} {I q})"
  | .dom p a => some s!"{objOrData p "ObjectPropertyDomain" "DataPropertyDomain"}({I p} {I a})"
  | .rng p a => if isD p then none else some s!"ObjectPropertyRange({I p} {I a})"
  | .domAny p as => some s!"{objOrData p "ObjectPropertyDomain" "DataPropertyDomain"}({I p} ObjectUnionOf({" ".intercalate (as.map I)}))"
  | .rngAny p as => if isD p then none else some s!"ObjectPropertyRange({I p} ObjectUnionOf({" ".intercalate (as.map I)}))"
  | .inv p q => some s!"InverseObjectProperties({I p} {I q})"
  | .symm p => some s!"SymmetricObjectProperty({I p})"
  | .trans p => some s!"TransitiveObjectProperty({I p})"
  | .func p => some s!"{objOrData p "FunctionalObjectProperty" "FunctionalDataProperty"}({I p})"
  | .irrefl p => some s!"IrreflexiveObjectProperty({I p})"
  | .disjProp p q => some s!"{objOrData p "DisjointObjectProperties" "DisjointDataProperties"}({I p} {I q})"
  | .minCard a p n => some s!"SubClassOf({I a} {objOrData p "ObjectMinCardinality" "DataMinCardinality"}({n} {I p}))"
  | .maxCard a p n => some s!"SubClassOf({I a} {objOrData p "ObjectMaxCardinality" "DataMaxCardinality"}({n} {I p}))"
  | .someVal a p d => if isD p then none else some s!"SubClassOf({I a} ObjectSomeValuesFrom({I p} {I d}))"
  | .allVal a p d => if isD p then none else some s!"SubClassOf({I a} ObjectAllValuesFrom({I p} {I d}))"
  | .union a cs => some s!"SubClassOf({I a} ObjectUnionOf({" ".intercalate (cs.map I)}))"
  | .key a p => some (if isD p then s!"HasKey({I a} () ({I p}))" else s!"HasKey({I a} ({I p}) ())")
  | .chain p q t => some s!"SubObjectPropertyOf(ObjectPropertyChain({I p} {I q}) {I t})"
  | .enum p vs => if isD p then some s!"DataPropertyRange({I p} DataOneOf({" ".intercalate (vs.map fun v => s!"\"{escLit v}\"")}))" else none
  | .self a p => some s!"SubClassOf({I a} ObjectHasSelf({I p}))"
  | .refl p => some s!"ReflexiveObjectProperty({I p})"
  | _ => none

def functionalDecls (r : NRule) : String :=
  String.join (r.terms.toList.map fun t =>
    s!"Declaration({if t.isClass then "Class" else if t.data then "DataProperty" else "ObjectProperty"}({fnIri t}))\n")

def functionalDoc (body : String) : String :=
  "Ontology(<urn:meta-ontology:patch>\n" ++ body ++ ")\n"

/-- Manchester OWL frames. -/
def manchesterFrames (r : NRule) : Option String :=
  let I (i : Nat) := fnIri (r.t i)
  let pf (p : Nat) := if (r.t p).data then "DataProperty:" else "ObjectProperty:"
  match r.rule with
  | .sub a c => some s!"Class: {I a}\n    SubClassOf: {I c}\n"
  | .disj a c => some s!"Class: {I a}\n    DisjointWith: {I c}\n"
  | .subProp p q => some s!"{pf p} {I p}\n    SubPropertyOf: {I q}\n"
  | .dom p a => some s!"{pf p} {I p}\n    Domain: {I a}\n"
  | .rng p a => if (r.t p).data then none else some s!"{pf p} {I p}\n    Range: {I a}\n"
  | .domAny p as => some s!"{pf p} {I p}\n    Domain: {" or ".intercalate (as.map I)}\n"
  | .rngAny p as => if (r.t p).data then none else some s!"{pf p} {I p}\n    Range: {" or ".intercalate (as.map I)}\n"
  | .inv p q => some s!"ObjectProperty: {I p}\n    InverseOf: {I q}\n"
  | .symm p => some s!"ObjectProperty: {I p}\n    Characteristics: Symmetric\n"
  | .trans p => some s!"ObjectProperty: {I p}\n    Characteristics: Transitive\n"
  | .func p => some s!"{pf p} {I p}\n    Characteristics: Functional\n"
  | .irrefl p => some s!"ObjectProperty: {I p}\n    Characteristics: Irreflexive\n"
  | .disjProp p q => some s!"{pf p} {I p}\n    DisjointWith: {I q}\n"
  | .minCard a p n => some s!"Class: {I a}\n    SubClassOf: {I p} min {n}\n"
  | .maxCard a p n => some s!"Class: {I a}\n    SubClassOf: {I p} max {n}\n"
  | .someVal a p d => some s!"Class: {I a}\n    SubClassOf: {I p} some {I d}\n"
  | .allVal a p d => some s!"Class: {I a}\n    SubClassOf: {I p} only {I d}\n"
  | .union a cs => some s!"Class: {I a}\n    SubClassOf: {" or ".intercalate (cs.map I)}\n"
  | .key a p => some s!"Class: {I a}\n    HasKey: {I p}\n"
  | .chain p q t => some s!"ObjectProperty: {I t}\n    SubPropertyChain: {I p} o {I q}\n"
  | .enum p vs => if (r.t p).data then some s!"DataProperty: {I p}\n    Range: \{{", ".intercalate (vs.map fun v => s!"\"{escLit v}\"")}}\n" else none
  | .self a p => some s!"Class: {I a}\n    SubClassOf: {I p} Self\n"
  | .refl p => some s!"ObjectProperty: {I p}\n    Characteristics: Reflexive\n"
  | _ => none

def manchesterDecls (r : NRule) : String :=
  String.join (r.terms.toList.map fun t =>
    s!"{if t.isClass then "Class:" else if t.data then "DataProperty:" else "ObjectProperty:"} {fnIri t}\n")

def manchesterDoc (body : String) : String := "Ontology: <urn:meta-ontology:patch>\n\n" ++ body

/-- OWL/XML axiom elements. -/
def owlXmlAxiom (r : NRule) : Option String :=
  let C (i : Nat) := s!"<Class IRI=\"{xmlEsc (r.t i).iri}\"/>"
  let P (i : Nat) := if (r.t i).data then s!"<DataProperty IRI=\"{xmlEsc (r.t i).iri}\"/>" else s!"<ObjectProperty IRI=\"{xmlEsc (r.t i).iri}\"/>"
  let isD (i : Nat) := (r.t i).data
  let od (p : Nat) (o d : String) := if isD p then d else o
  match r.rule with
  | .sub a c => some s!"<SubClassOf>{C a}{C c}</SubClassOf>"
  | .disj a c => some s!"<DisjointClasses>{C a}{C c}</DisjointClasses>"
  | .subProp p q => let e := od p "SubObjectPropertyOf" "SubDataPropertyOf"; some s!"<{e}>{P p}{P q}</{e}>"
  | .dom p a => let e := od p "ObjectPropertyDomain" "DataPropertyDomain"; some s!"<{e}>{P p}{C a}</{e}>"
  | .rng p a => if isD p then none else some s!"<ObjectPropertyRange>{P p}{C a}</ObjectPropertyRange>"
  | .inv p q => some s!"<InverseObjectProperties>{P p}{P q}</InverseObjectProperties>"
  | .symm p => some s!"<SymmetricObjectProperty>{P p}</SymmetricObjectProperty>"
  | .trans p => some s!"<TransitiveObjectProperty>{P p}</TransitiveObjectProperty>"
  | .func p => let e := od p "FunctionalObjectProperty" "FunctionalDataProperty"; some s!"<{e}>{P p}</{e}>"
  | .irrefl p => some s!"<IrreflexiveObjectProperty>{P p}</IrreflexiveObjectProperty>"
  | .disjProp p q => let e := od p "DisjointObjectProperties" "DisjointDataProperties"; some s!"<{e}>{P p}{P q}</{e}>"
  | .minCard a p n => let e := od p "ObjectMinCardinality" "DataMinCardinality"
    some s!"<SubClassOf>{C a}<{e} cardinality=\"{n}\">{P p}</{e}></SubClassOf>"
  | .maxCard a p n => let e := od p "ObjectMaxCardinality" "DataMaxCardinality"
    some s!"<SubClassOf>{C a}<{e} cardinality=\"{n}\">{P p}</{e}></SubClassOf>"
  | .someVal a p d => if isD p then none else some s!"<SubClassOf>{C a}<ObjectSomeValuesFrom>{P p}{C d}</ObjectSomeValuesFrom></SubClassOf>"
  | .allVal a p d => if isD p then none else some s!"<SubClassOf>{C a}<ObjectAllValuesFrom>{P p}{C d}</ObjectAllValuesFrom></SubClassOf>"
  | .union a cs => some s!"<SubClassOf>{C a}<ObjectUnionOf>{String.join (cs.map C)}</ObjectUnionOf></SubClassOf>"
  | .key a p => some s!"<HasKey>{C a}{P p}</HasKey>"
  | .chain p q t => some s!"<SubObjectPropertyOf><ObjectPropertyChain>{P p}{P q}</ObjectPropertyChain>{P t}</SubObjectPropertyOf>"
  | .enum p vs => if isD p then some s!"<DataPropertyRange>{P p}<DataOneOf>{String.join (vs.map fun v => s!"<Literal>{xmlEsc v}</Literal>")}</DataOneOf></DataPropertyRange>" else none
  | .self a p => some s!"<SubClassOf>{C a}<ObjectHasSelf>{P p}</ObjectHasSelf></SubClassOf>"
  | .refl p => some s!"<ReflexiveObjectProperty>{P p}</ReflexiveObjectProperty>"
  | _ => none

def owlXmlDecls (r : NRule) : String :=
  String.join (r.terms.toList.map fun t =>
    let e := if t.isClass then "Class" else if t.data then "DataProperty" else "ObjectProperty"
    s!"  <Declaration><{e} IRI=\"{xmlEsc t.iri}\"/></Declaration>\n")

def owlXmlDoc (body : String) : String :=
  "<?xml version=\"1.0\"?>\n<Ontology xmlns=\"http://www.w3.org/2002/07/owl#\" ontologyIRI=\"urn:meta-ontology:patch\">\n" ++ body ++ "</Ontology>\n"

/-- SHACL: cardinalities of a targeted class, the rules the SHACL reader makes. -/
def shaclShape (r : NRule) : Option String :=
  let I (i : Nat) := fnIri (r.t i)
  let shape (a p : Nat) (k : String) (n : Nat) :=
    s!"@prefix sh: <http://www.w3.org/ns/shacl#> .\n[] a sh:NodeShape ;\n  sh:targetClass {I a} ;\n  sh:property [ sh:path {I p} ; sh:{k} {n} ] .\n"
  match r.rule with
  | .minCard a p n => some (shape a p "minCount" n)
  | _ => none

/-! ## Schemas by name -/

/-- The owner and the local part of a schema property name (`Person.email`). -/
def splitProp (name : String) : Option (String × String) :=
  match name.splitOn "." with
  | [a, b] => if a.isEmpty || b.isEmpty then none else some (a, b)
  | _ => none

/-- A property's column (or property) name in a schema notation: its local part. -/
def colOf (t : TRef) : String := ((splitProp t.name).map (·.2)).getD t.name

def sqlQ (s : String) : String := "'" ++ s.replace "'" "''" ++ "'"

/-- SQL statements that add one constraint to a table. -/
def sqlPatch (r : NRule) : Option String :=
  let n (i : Nat) := (r.t i).name
  match r.rule with
  | .key a p => some s!"ALTER TABLE {n a} ADD UNIQUE ({colOf (r.t p)});\n"
  | .enum p vs => do
    let (tbl, col) ← splitProp (n p)
    some s!"ALTER TABLE {tbl} ADD CHECK ({col} IN ({", ".intercalate (vs.map sqlQ)}));\n"
  | .rng p a => do
    let (tbl, col) ← splitProp (n p)
    some s!"ALTER TABLE {tbl} ADD FOREIGN KEY ({col}) REFERENCES {n a};\n"
  | _ => none

/-- A JSON Schema fragment, merged into the schema's `$defs`. -/
def jsonSchemaPatch (r : NRule) : Option Json :=
  let n (i : Nat) := (r.t i).name
  let defs (cls : String) (body : Json) := Json.mkObj [("$defs", Json.mkObj [(cls, body)])]
  match r.rule with
  | .sub a c => some (defs (n a) (Json.mkObj [("allOf", Json.arr #[Json.mkObj [("$ref", Json.str s!"#/$defs/{n c}")]])]))
  | .minCard a p 1 => some (defs (n a) (Json.mkObj [("required", Json.arr #[Json.str (colOf (r.t p))])]))
  | .enum p vs => do
    let (cls, col) ← splitProp (n p)
    some (defs cls (Json.mkObj [("properties", Json.mkObj [(col, Json.mkObj [("enum", Json.arr (vs.toArray.map Json.str))])])]))
  | .rng p a => do
    let (cls, col) ← splitProp (n p)
    some (defs cls (Json.mkObj [("properties", Json.mkObj [(col, Json.mkObj [("$ref", Json.str s!"#/$defs/{n a}")])])]))
  | _ => none

/-- The YAML text of a JSON value (block style, the subset `Yaml.lean` reads). -/
partial def yamlOf (j : Json) (ind : Nat := 0) : String :=
  let pad := String.ofList (List.replicate ind ' ')
  let scalar (j : Json) : String := match j with
    | .str s => if s.isEmpty || s.toList.any (fun c => ":#{}[],&*!|>'\"%@`".toList.contains c) || s.startsWith " " then (Json.str s).compress else s
    | .bool b => toString b
    | .num n => toString n
    | .null => "null"
    | other => other.compress
  match j with
  | .obj kvs => String.join (kvs.toArray.toList.map fun (k, v) =>
      match v with
      | .obj kv2 => if kv2.size == 0 then s!"{pad}{k}: \{}\n" else s!"{pad}{k}:\n{yamlOf v (ind + 2)}"
      | .arr xs => if xs.all (fun x => !(x matches .obj _ | .arr _)) then s!"{pad}{k}: [{", ".intercalate (xs.toList.map scalar)}]\n"
        else s!"{pad}{k}:\n" ++ String.join (xs.toList.map fun x => s!"{pad}  -\n{yamlOf x (ind + 4)}")
      | x => s!"{pad}{k}: {scalar x}\n")
  | x => pad ++ scalar x ++ "\n"

/-- A LinkML fragment, merged into the schema: `is_a`/`mixins`, `disjoint_with`,
slot `domain`/`range`/`inverse`/flags, and per-class `slot_usage`. -/
def linkmlPatch (r : NRule) (hasIsA : String → Bool) : Option Json :=
  let n (i : Nat) := (r.t i).name
  let cls (c : String) (body : Json) := Json.mkObj [("classes", Json.mkObj [(c, body)])]
  let slot (s : String) (body : Json) := Json.mkObj [("slots", Json.mkObj [(s, body)])]
  let usage (c s : String) (body : Json) := cls c (Json.mkObj [("slot_usage", Json.mkObj [(s, body)])])
  match r.rule with
  | .sub a c => some (cls (n a) (if hasIsA (n a) then Json.mkObj [("mixins", Json.arr #[Json.str (n c)])] else Json.mkObj [("is_a", Json.str (n c))]))
  | .disj a c => some (cls (n a) (Json.mkObj [("disjoint_with", Json.arr #[Json.str (n c)])]))
  | .dom p a => some (slot (n p) (Json.mkObj [("domain", Json.str (n a))]))
  | .rng p a => some (slot (n p) (Json.mkObj [("range", Json.str (n a))]))
  | .inv p q => some (slot (n p) (Json.mkObj [("inverse", Json.str (n q))]))
  | .symm p => some (slot (n p) (Json.mkObj [("symmetric", Json.bool true)]))
  | .trans p => some (slot (n p) (Json.mkObj [("transitive", Json.bool true)]))
  | .irrefl p => some (slot (n p) (Json.mkObj [("irreflexive", Json.bool true)]))
  | .disjProp p q => some (slot (n p) (Json.mkObj [("disjoint_with", Json.arr #[Json.str (n q)])]))
  | .subProp p q => some (slot (n p) (Json.mkObj [("is_a", Json.str (n q))]))
  | .minCard a p k => some (usage (n a) (n p) (if k == 1 then Json.mkObj [("required", Json.bool true)] else Json.mkObj [("minimum_cardinality", toJson k)]))
  | .maxCard a p k => some (usage (n a) (n p) (if k == 1 then Json.mkObj [("multivalued", Json.bool false)] else Json.mkObj [("maximum_cardinality", toJson k)]))
  | .allVal a p d => some (usage (n a) (n p) (Json.mkObj [("range", Json.str (n d))]))
  | .key a p => some (usage (n a) (n p) (Json.mkObj [("key", Json.bool true)]))
  | .enum p vs =>
    let en := s!"{n p}_values"
    some (Json.mkObj [("enums", Json.mkObj [(en, Json.mkObj [("permissible_values",
        Json.mkObj (vs.map fun v => (v, Json.mkObj [])))])]),
      ("slots", Json.mkObj [(n p, Json.mkObj [("range", Json.str en)])])])
  | _ => none

/-- A Neo4j OGS fragment: implied labels and property constraints of a node. -/
def ogsPatch (r : NRule) (nodeOf : String → Option String) : Option Json := do
  let n (i : Nat) := (r.t i).name
  let prop (a p : Nat) (body : Json) : Option Json := do
    let node ← nodeOf (n a)
    some (Json.mkObj [("nodes", Json.mkObj [(node, Json.mkObj [("properties", Json.mkObj [(colOf (r.t p), body)])])])])
  match r.rule with
  | .sub a c =>
    let node ← nodeOf (n a)
    some (Json.mkObj [("nodes", Json.mkObj [(node, Json.mkObj [("labels", Json.mkObj [("implied", Json.arr #[Json.str (n c)])])])])])
  | .minCard a p 1 => prop a p (Json.mkObj [("must_exist", Json.bool true)])
  | .key a p => prop a p (Json.mkObj [("unique", Json.bool true)])
  | _ => none

/-! ## Applying a snippet -/

/-- Objects merge key by key, arrays take the new items they lack, other values are replaced. -/
partial def mergeJson (a b : Json) : Json :=
  match a, b with
  | .obj x, .obj y =>
    Json.mkObj ((x.toArray.toList.map fun (k, v) => match y.get? k with
        | some w => (k, mergeJson v w)
        | none => (k, v)) ++
      (y.toArray.toList.filter fun (k, _) => !x.contains k))
  | .arr xs, .arr ys => .arr (ys.foldl (fun acc y => if acc.contains y then acc else acc.push y) xs)
  | _, y => y

/-- Insert `body` before the last occurrence of `closing` (an XML end tag or `)`). -/
def insertBeforeLast (text closing body : String) : String :=
  match text.splitOn closing with
  | [] | [_] => text ++ body
  | parts =>
    let head := closing.intercalate parts.dropLast
    head ++ body ++ closing ++ parts.getLast!

/-! ## Emitting -/

/-- A snippet ready to apply, and how it applies. -/
structure Snippet where
  form : String
  /-- what to paste -/
  text : String
  /-- where: "append", "before </rdf:RDF>", "merge into the JSON", ... -/
  how : String
  deriving Inhabited, Repr

/-- What the target already says, for notations whose snippet depends on it. -/
structure Target where
  form : String
  text : String := ""
  /-- terms of the file's own vocabulary, declared in the read-back context of RDF
  and OWL notations so their readers see the file's own namespace (they take
  rules about their own terms only) -/
  home : Array TRef := #[]
  /-- IRIs of the rule's terms that belong to another vocabulary than the file's -/
  foreign : Array String := #[]
  deriving Inhabited

/-- Classes of a LinkML schema that already have `is_a`. -/
def linkmlIsA (j : Json) (c : String) : Bool :=
  ((j.getObjValD "classes").getObjValD c |>.getObjVal? "is_a").toBool

/-- The node key of an OGS label. -/
def ogsNode (j : Json) (label : String) : Option String :=
  match j.getObjValD "nodes" with
  | .obj kvs => kvs.toArray.toList.findSome? fun (k, v) =>
      let lab := (jStr v "label").getD ((jStr (v.getObjValD "labels") "identifier").getD k)
      if lab == label || k == label then some k else none
  | _ => none

def yamlJson (text : String) : Json :=
  if text.trimAscii.toString.startsWith "{" then (Json.parse text).toOption.getD .null else (Yaml.parse text).1

/-- Snippets of the schema notations, among one vocabulary's own terms. -/
def emitSchema (tgt : Target) (r : NRule) : Except String Snippet := do
  let none_ (what : String) : Except String Snippet := .error s!"{tgt.form} has no way to state {what} that our reader reads back"
  let kind := Conversion.ruleKind r.rule
  match tgt.form with
  | "SQL DDL" =>
    let some s := sqlPatch r | none_ kind
    return { form := tgt.form, text := s, how := "run after the CREATE TABLE statements" }
  | "JSON Schema" =>
    let some j := jsonSchemaPatch r | none_ kind
    return { form := tgt.form, text := j.pretty 100, how := "merge into the schema" }
  | "Neo4j OGS" =>
    let some j := ogsPatch r (ogsNode (yamlJson tgt.text)) | none_ kind
    return { form := tgt.form, text := yamlOf j, how := "merge into the model (YAML keys)" }
  | f => .error s!"no snippet writer for {f}"

/-- The snippet of one rule in one notation, or why there is none. -/
def emit (tgt : Target) (r : NRule) : Except String Snippet := do
  let none_ (what : String) : Except String Snippet := .error s!"{tgt.form} has no way to state {what} that our reader reads back"
  let kind := Conversion.ruleKind r.rule
  match tgt.form with
  | "Turtle" | "N-Triples" | "RDF/XML" | "JSON-LD" =>
    let some ts := rdfTriples r | none_ kind
    match tgt.form with
    | "Turtle" => return { form := tgt.form, text := turtle ts, how := "append to the file" }
    | "N-Triples" => return { form := tgt.form, text := nTriples ts, how := "append to the file" }
    | "RDF/XML" => return { form := tgt.form, text := rdfXmlBody ts, how := "insert before </rdf:RDF>" }
    | _ => return { form := tgt.form, text := (Json.mkObj [("@graph", Json.arr (jsonLdNodes ts))]).pretty 100, how := "add the nodes to the document's @graph" }
  | "SHACL" =>
    let some s := shaclShape r | none_ kind
    return { form := "SHACL", text := s, how := "append to the shapes file" }
  | "OWL Functional" =>
    let some s := functionalAxiom r | none_ kind
    return { form := tgt.form, text := s ++ "\n", how := "insert before the closing ) of Ontology(...)" }
  | "Manchester OWL" =>
    let some s := manchesterFrames r | none_ kind
    return { form := tgt.form, text := s, how := "append to the file" }
  | "OWL/XML" =>
    let some s := owlXmlAxiom r | none_ kind
    return { form := tgt.form, text := "  " ++ s ++ "\n", how := "insert before </Ontology>" }
  | "SQL DDL" | "JSON Schema" | "Neo4j OGS" =>
    if r.terms.any (tgt.foreign.contains ·.iri) then
      throw s!"{tgt.form} has no way to name a term of another vocabulary"
    emitSchema tgt r
  | "LinkML" =>
    if r.terms.any (tgt.foreign.contains ·.iri) then
      -- across vocabularies LinkML states a subclass as a mapping slot
      match r.rule with
      | .sub a c =>
        if tgt.foreign.contains (r.t a).iri then throw "LinkML states rules about the schema's own classes only"
        let ct := r.t c
        let ns := namespaceOf ct.iri
        let segs := (ns.splitOn "/").flatMap (·.splitOn ":") |>.flatMap (·.splitOn "#") |>.filter (fun x => !x.isEmpty && x.all Char.isAlphanum)
        let px := match segs.getLast? with | some x => if x.front.isAlpha then x else "ext" | none => "ext"
        let j := Json.mkObj [("prefixes", Json.mkObj [(px, Json.str ns)]),
          ("classes", Json.mkObj [((r.t a).name, Json.mkObj [("broad_mappings", Json.arr #[Json.str s!"{px}:{(ct.iri.drop ns.length).toString}"])])])]
        return { form := tgt.form, text := yamlOf j, how := "merge into the schema (YAML keys)" }
      | _ => throw s!"LinkML has no way to state a {kind} with a term of another vocabulary"
    let some j := linkmlPatch r (linkmlIsA (yamlJson tgt.text)) | none_ kind
    return { form := tgt.form, text := yamlOf j, how := "merge into the schema (YAML keys)" }
  | f => .error s!"no snippet writer for {f}"

/-- The context a snippet is read against when no target text is given: the
declarations of the rule's terms (axiom notations), else empty. -/
def declContext (form : String) (r : NRule) : String :=
  match form with
  | "Turtle" | "SHACL" => turtle (rdfDecls r)
  | "N-Triples" => nTriples (rdfDecls r)
  | "RDF/XML" => rdfXmlDoc (rdfXmlBody (rdfDecls r))
  | "JSON-LD" => (Json.mkObj [("@graph", Json.arr (jsonLdNodes (rdfDecls r)))]).pretty 100
  | "OWL Functional" => functionalDoc (functionalDecls r)
  | "Manchester OWL" => manchesterDoc (manchesterDecls r)
  | "OWL/XML" => owlXmlDoc (owlXmlDecls r)
  | _ => ""

/-- The target with the snippet applied. -/
def apply (form ctx : String) (s : Snippet) : Except String String :=
  match form with
  | "Turtle" | "N-Triples" | "SHACL" | "Manchester OWL" | "SQL DDL" => .ok (ctx ++ "\n" ++ s.text)
  | "RDF/XML" => .ok (insertBeforeLast ctx "</rdf:RDF>" s.text)
  | "OWL/XML" => .ok (insertBeforeLast ctx "</Ontology>" s.text)
  | "OWL Functional" => .ok (insertBeforeLast ctx ")" s.text)
  | "JSON-LD" => do
    let a ← Json.parse ctx
    let b ← Json.parse s.text
    let graph (j : Json) : Array Json := match j.getObjValD "@graph" with
      | .arr xs => xs
      | _ => match j with | .arr xs => xs | .null => #[] | o => #[o]
    let base := match a with | .obj _ => a | _ => Json.mkObj []
    return (base.setObjVal! "@graph" (Json.arr (graph a ++ graph b))).pretty 100
  | "JSON Schema" => do
    let a ← Json.parse ctx
    let b ← Json.parse s.text
    return (mergeJson a b).pretty 100
  | "LinkML" | "Neo4j OGS" =>
    -- the snippet is YAML; it is read with our YAML reader, merged, and written as JSON,
    -- which both readers take
    let (b, notes) := Yaml.parse s.text
    if !notes.isEmpty then .error s!"the snippet's YAML is not read whole: {notes}" else
    .ok ((mergeJson (yamlJson ctx) b).pretty 100)
  | f => .error s!"cannot apply a snippet to {f}"

/-! ## Reading back -/

/-- Rules of RDF and OWL files that name a term of another vocabulary are kept
as declarations by the reader; here, as in `Conversion.run`, they are rules. -/
def withDeclRules (ws : Workspace) (on : Onto) (crossVocab : Bool := true) : Sig × Array Rule := Id.run do
  let mut g := ws.sig
  let mut extra : Array Rule := #[]
  if crossVocab || (on.style != "linkml" && on.style != "neo4j_ogs") then
    for d in on.decls do
      if d.viaIri then continue
      let k := (g.term d.src).kind
      let (g1, dst) := g.termId d.dstIri on.name
      g := g1.setTerm dst fun t => if t.onto == "" && t.kind != k then { t with kind := k } else t
      let mk (a b : Nat) : Option Rule :=
        if k.isClass then some (.sub a b) else if k.isProp then some (.subProp a b) else none
      match d.rel with
      | .narrower => if let some r := mk d.src dst then extra := extra.push r
      | .same =>
        if let some r := mk d.src dst then extra := extra.push r
        if let some r := mk dst d.src then extra := extra.push r
      | .broader => if crossVocab then if let some r := mk dst d.src then extra := extra.push r
      | .disjoint => if crossVocab && k.isClass then extra := extra.push (.disj d.src dst)
      | _ => pure ()
  return (g, on.rules.map (·.rule) ++ extra)

/-- Read one text as one ontology named `name` in a fresh workspace. -/
def readText (dir : System.FilePath) (name file : String) (text : String) : IO (Sig × Onto × Array Rule) := do
  IO.FS.createDirAll dir
  let f := dir / file
  IO.FS.writeFile f text
  let ws ← loadOntology { root := dir.toString } dir (some (name, #[f]))
  let on := ws.ontos.back!
  let (g, rs) := withDeclRules ws on
  return (g, on, rs)

/-- A rule's key by its terms' IRIs: equal keys, equal rules, across two readings. -/
def ruleKeyIri (g : Sig) (r : Rule) : String :=
  let ts := r.terms
  s!"{(Conversion.mapTerms (fun i => ts.idxOf i) r).toLean}|{ts.map fun i => (g.term i).iri}"

/-- The intended rule's terms in the reading after the patch: by IRI, else by name. -/
def resolve (g : Sig) (on : Onto) (r : NRule) : Except String Rule := do
  let used := r.rule.terms
  let mut ids : Array Nat := #[]
  for (t, k) in r.terms.toList.zip (List.range r.terms.size) do
    if !used.contains k then
      ids := ids.push 0
      continue
    let byIri := (g.lookup t.iri).filter fun i => (g.term i).kind.isClass == t.isClass
    let byName := on.terms.find? fun i =>
      let ti := g.term i
      ti.kind.isClass == t.isClass && (nameKey ti.name == nameKey t.name || nameKey ti.name == nameKey (colOf t))
    match byIri <|> byName with
    | some i => ids := ids.push i
    | none => throw s!"the term {t.name} is not in the patched reading"
  return Conversion.mapTerms (fun i => ids.getD i 0) r.rule

/-- The result of reading a snippet back. -/
structure Check where
  ok : Bool
  /-- rules the snippet added, as sentences -/
  added : Array String := #[]
  removed : Nat := 0
  why : String := ""
  deriving Inhabited

/-- Read the target before and after the snippet and decide whether the snippet
adds exactly the intended rule. -/
def validate (work : System.FilePath) (form ctx : String) (s : Snippet) (r : NRule) : IO Check := do
  let after ← match apply form ctx s with
    | .ok t => pure t
    | .error e => return { ok := false, why := e }
  let file := s!"patch.{fileExt form}"
  let (g0, _, before) ← match ← (readText (work / "before") "patch" file ctx).toBaseIO with
    | .ok x => pure x
    | .error e => return { ok := false, why := s!"the target is not read: {oneLine (toString e)}" }
  let (g1, on1, aft) ← match ← (readText (work / "after") "patch" file after).toBaseIO with
    | .ok x => pure x
    | .error e => return { ok := false, why := s!"the patched file is not read: {oneLine (toString e)}" }
  if !on1.unreadFiles.isEmpty then
    return { ok := false, why := s!"the patched file is not read: {on1.unreadFiles}" }
  let bKeys : Std.HashSet String := before.foldl (fun s x => s.insert (ruleKeyIri g0 x)) {}
  let aKeys : Std.HashSet String := aft.foldl (fun s x => s.insert (ruleKeyIri g1 x)) {}
  let added := aft.filter fun x => !bKeys.contains (ruleKeyIri g1 x)
  let removed := before.filter fun x => !aKeys.contains (ruleKeyIri g0 x)
  let intended ← match resolve g1 on1 r with
    | .ok x => pure x
    | .error e => return { ok := false, why := e, removed := removed.size }
  let aux := g1.isAux
  let sentences := added.filter (!Conversion.isAuxDef aux added ·) |>.map (Conversion.ruleSentence g1 added aux)
  if added.isEmpty then
    return { ok := false, why := "the snippet adds no rule", removed := removed.size }
  -- the intended rule follows from what the snippet adds
  let (g2, rowsI) := Conversion.compareSide g1 "original" #[intended] #[intended] added aux 0
  -- and everything the snippet adds follows from the intended rule
  let (_, rowsA) := Conversion.compareSide g2 "converted" added added #[intended] aux 1000
  let gives := rowsI.all (·.status == "preserved")
  let only := rowsA.all (·.status == "follows")
  let ok := gives && only && removed.isEmpty
  let why := if ok then "" else
    if !removed.isEmpty then s!"the snippet removes {removed.size} rules"
    else if !gives then "the snippet does not give the intended rule"
    else s!"the snippet adds more than the intended rule: {(rowsA.filter (·.status != "follows")).map fun x => Conversion.ruleSentence g1 added aux x.rule}"
  return { ok, added := sentences, removed := removed.size, why }

/-- Emit and check one rule for one target. -/
def emitChecked (work : System.FilePath) (tgt : Target) (r : NRule) : IO (Except String (Snippet × Check)) := do
  match emit tgt r with
  | .error e => return .error e
  | .ok s =>
    let home := tgt.home.filter fun t => !r.terms.any (·.iri == t.iri)
    let ctx := if isAxiomForm tgt.form then declContext tgt.form { r with terms := r.terms ++ home } else tgt.text
    let c ← validate work tgt.form ctx s r
    return .ok (s, c)

end Patch

end MetaOntology
