import MetaOntology.Read.NTriples
import MetaOntology.Logic.Syntax
import MetaOntology.Logic.ClosedWorld

/-! Runtime records of a workspace: terms, rules with their source, declarations
and cases. -/

namespace MetaOntology

inductive Kind where
  | cls | prop | data | ind
  deriving BEq, Repr, Inhabited, Hashable

def Kind.isClass : Kind → Bool | .cls => true | _ => false
def Kind.isProp : Kind → Bool | .prop | .data => true | _ => false

/-- The five relations a mapping can state. `narrower` means "from is inside to". -/
inductive Rel where
  | same | narrower | broader | overlaps | disjoint
  deriving BEq, Repr, Inhabited, Hashable, DecidableEq

def Rel.name : Rel → String
  | .same => "same" | .narrower => "narrower" | .broader => "broader"
  | .overlaps => "overlaps" | .disjoint => "disjoint"

def Rel.nameKo : Rel → String
  | .same => "같다" | .narrower => "더 좁다" | .broader => "더 넓다"
  | .overlaps => "겹친다" | .disjoint => "겹치지 않는다"

def Rel.parse : String → Option Rel
  | "same" | "equivalent" | "same_as" | "=" => some .same
  | "narrower" | "is_a" | "subclass" | "<" => some .narrower
  | "broader" | ">" => some .broader
  | "overlaps" | "overlap" => some .overlaps
  | "disjoint" | "disjoint_with" => some .disjoint
  | _ => none

def Rel.flip : Rel → Rel
  | .narrower => .broader | .broader => .narrower | r => r

/-- Strength order used when a relation has to be weakened. -/
def Rel.strength : Rel → Nat
  | .same => 4 | .narrower => 3 | .broader => 3 | .overlaps => 1 | .disjoint => 2

/-- Authority document metadata backing a layer, concept, or mapping. -/
structure Authority where
  source : String
  quote : String := ""
  version : String := ""
  deriving Inhabited, Repr, BEq

structure TermInfo where
  iri : String
  key : String
  onto : String := ""
  name : String
  kind : Kind := .cls
  text : String := ""
  /-- auto-ontology-mcp table of a type, as an Ontology Anything output
  (contract 1.1) names it; empty when the output does not say -/
  store : String := ""
  /-- auto-ontology-mcp column of each property of that type, by property name -/
  storeCols : List (String × String) := []
  /-- authority document metadata when defined in a layer -/
  authority : Option Authority := none
  deriving Inhabited, Repr

/-- A rule and who states it. `src` names an ontology, a layer, a mapping or a
decision. -/
structure RuleRec where
  rule : Rule
  src : String
  deriving Inhabited, Repr

/-- How a rule is meant. An inference rule (an axiom) says what follows from
the data. A constraint says what the data must keep: SHACL shapes, Ontology
Anything `required`, `cardinality` and `relation_count`, JSON Schema
`required`, SQL `NOT NULL` and GraphQL `!`. A constraint still joins the
mapping checks as a rule about classes, as before; on cases it is checked in
closed world (`CW.violations`) and never adds a class or a value to a case. -/
inductive RuleUse where
  | inference | constraint
  deriving BEq, Repr, Inhabited

def RuleUse.name : RuleUse → String
  | .inference => "inference" | .constraint => "constraint"

/-- How much a reader takes in. A file over a limit is not read, and the
report says which limit and by how much, instead of the run stalling or
running out of memory. -/
structure ReadLimits where
  /-- a file larger than this is not read at all (checked before reading) -/
  maxFileBytes : Nat := 512 * 1024 * 1024
  /-- characters the declared XML entities of one file may add -/
  maxEntityGrowth : Nat := 16 * 1024 * 1024
  deriving Inhabited, Repr

/-- One file as it was read: its path under the working folder, the SHA-256 of
its bytes, how many bytes, the notation it was read as, and how many
statements it gave. A file over the size limit has no hash and form
`not read`. -/
structure SourceRec where
  file : String
  sha256 : String
  bytes : Nat
  form : String := ""
  statements : Nat := 0
  deriving Inhabited, Repr, BEq

/-- Facts and the constraints they must keep, read from one source of an
ontology (its RDF files, or one Ontology Anything output), for the
closed-world check. -/
structure CwInput where
  /-- what was read, for messages -/
  label : String := ""
  graph : Array CW.Fact := #[]
  shapes : Array CW.Shape := #[]
  /-- per shape: what states it (a shape IRI, or a schema entry) -/
  shapeSrc : Array String := #[]
  /-- per shape: the file that states it -/
  shapeFile : Array String := #[]
  /-- the file each node is stated in -/
  nodeFile : Std.HashMap CW.Val String := {}
  /-- names to show for nodes that have no IRI of their own -/
  nodeName : Std.HashMap CW.Val String := {}
  deriving Inhabited

/-- A statement in one ontology about a term of another one. -/
structure Decl where
  src : Nat
  dstIri : String
  rel : Rel
  declBy : String
  /-- false: Ontology Anything filled the `iri` from the type name, or nothing
  says who wrote it -/
  declared : Bool := true
  /-- read from an Ontology Anything `iri` -/
  viaIri : Bool := false
  deriving Inhabited, Repr

/-- A data case: one thing, by key value, in one class of one ontology. -/
structure CaseRec where
  key : String
  cls : Nat
  onto : String
  human : Bool := false
  negated : Bool := false
  props : List (Nat × String) := []
  /-- an AI put the thing in the class (the case's `by`, or its file's) -/
  byAi : Bool := false
  deriving Inhabited, Repr

/-- A relation fact an Ontology Anything output held back because it breaks the
schema (`held`, reason `schema_violation`), with the type of each end. Its two
ends are individuals of their own, so the fact never joins the ontology's data. -/
structure HeldRec where
  /-- `<file>#<position in held>` -/
  at_ : String
  rel : Nat
  src : String
  tgt : String
  srcInd : Nat
  tgtInd : Nat
  srcType : Nat
  tgtType : Nat
  quote : String
  /-- true when read from an open/shadow property_graph rather than strict `held` -/
  fromShadow : Bool := false
  deriving Inhabited, Repr

/-- An instance-level attribute or relation fact read from a `property_graph`,
with its source, cardinality, temporal bounds and provenance quote. -/
structure FactRec where
  onto : String
  file : String := ""
  /-- `"attribute"` or `"relation"` -/
  kind : String
  entityKey : String
  entityMatch : String
  entityType : String
  prop : String
  propId : Option Nat := none
  cardinality : String := ""
  singleValued : Bool := false
  value : String
  valueMatch : String
  quote : String := ""
  validFrom : Option String := none
  validUntil : Option String := none
  recordedAt : Option String := none
  supersededAt : Option String := none
  deriving Inhabited, Repr

/-- What a reader produced for one ontology or layer. -/
structure Onto where
  name : String
  style : String
  isLayer : Bool := false
  files : Array String := #[]
  terms : Array Nat := #[]
  rules : Array RuleRec := #[]
  unread : Array String := #[]
  /-- files of the folder that were not read, each with the reason -/
  unreadFiles : Array String := #[]
  decls : Array Decl := #[]
  cases : Array CaseRec := #[]
  /-- individuals used as values that are also classes -/
  punned : Array String := #[]
  title : String := ""
  version : String := ""
  /-- held facts that can be judged against the schema -/
  held : Array HeldRec := #[]
  /-- held facts with reason `schema_violation`, used or not -/
  heldTotal : Nat := 0
  /-- held facts that could not be used: `<file>#<position>` and the reason -/
  heldSkipped : Array (String × String) := #[]
  /-- shadow/open relation facts that can be judged against the schema -/
  shadow : Array HeldRec := #[]
  /-- total relation facts read from shadow property_graph files -/
  shadowTotal : Nat := 0
  /-- shadow relation facts that could not be used: `<file>#<position>` and the reason -/
  shadowSkipped : Array (String × String) := #[]
  /-- one entry per relation fact the output accepted: its relation -/
  accepted : Array Nat := #[]
  /-- Keep original RDF individual IRIs before rule interning normalizes them.
  This data is for observation only, never additional mapping evidence. -/
  observedRdf : Array Triple := #[]
  /-- Raw scalar attributes before comparison trims their values. -/
  graphAttrs : Array (Nat × String × String) := #[]
  graphKeys : Array String := #[]
  queryIssue : Option String := none
  /-- instance-level facts read from `property_graph` outputs -/
  facts : Array FactRec := #[]
  /-- facts a `property_graph` output marks `superseded` or `retracted` (contract 1.3),
  left out of every check: (entities, relations, relations with a retired end) -/
  retired : Nat × Nat × Nat := (0, 0, 0)
  /-- names of individuals a reader knows them by (`different_from` members), to write them back -/
  indLabels : Array (Nat × String) := #[]
  /-- the `schema` of a `property_graph` output, kept to write a revised schema -/
  schemaJson : Lean.Json := .null
  /-- rules of `rules` meant as constraints (`RuleUse.constraint`) -/
  constraintRules : Array Rule := #[]
  /-- facts and constraints for the closed-world check -/
  closedWorld : Array CwInput := #[]
  /-- ontologies named by `owl:imports`: never fetched, listed in the report -/
  imports : Array String := #[]
  deriving Inhabited

/-- Whether a rule of the ontology is meant as an inference rule or a constraint. -/
def Onto.useOf (o : Onto) (r : Rule) : RuleUse :=
  if o.constraintRules.contains r then .constraint else .inference

/-- How many facts were left out as `superseded` or `retracted`. -/
def Onto.retiredFacts (o : Onto) : Nat := o.retired.1 + o.retired.2.1 + o.retired.2.2

def addRetired (a b : Nat × Nat × Nat) : Nat × Nat × Nat := (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)

/-- Mark the cardinality rules a schema reader made (`required`, `NOT NULL`,
`cardinality`, ...) as constraints. -/
def Onto.markCardConstraints (o : Onto) : Onto :=
  let cs := o.rules.filterMap fun r => match r.rule with
    | .minCard .. | .maxCard .. => some r.rule
    | _ => none
  { o with constraintRules := o.constraintRules ++ cs.filter (!o.constraintRules.contains ·) }

/-- Terms of other ontologies an ontology's rules name (external terms), as
distinct sorted ids: not its own terms and not the internal names a reader gives
to unnamed expressions (`_aux:`). -/
def Onto.externalIn (o : Onto) (isAux : Nat → Bool) : Array Nat := Id.run do
  let own : Std.HashSet Nat := o.terms.foldl (·.insert ·) {}
  let mut seen : Std.HashSet Nat := {}
  for r in o.rules do
    for i in r.rule.terms do
      if !own.contains i && !isAux i then seen := seen.insert i
  return seen.toArray.qsort (· < ·)

/-- The symbol table of a workspace. -/
structure Sig where
  ids : Std.HashMap String Nat := {}
  terms : Array TermInfo := #[]
  inds : Std.HashMap String Nat := {}
  indNames : Array String := #[]
  /-- normal key -> spellings seen, with the ontology that used each -/
  spellings : Std.HashMap String (Array (String × String)) := {}
  /-- name keys (`nameKey`) of the labels of a class: `rdfs:label`,
  `skos:prefLabel` and `oboInOwl:hasExactSynonym`, by term id. Only classes
  with a label whose key differs from their IRI name have an entry. -/
  labelKeys : Std.HashMap Nat (Array String) := {}
  /-- name keys of the related synonyms (`oboInOwl:hasRelatedSynonym`) and
  `skos:altLabel` of a class, by term id: not names of the class, only weaker
  evidence for a candidate (`synonym`). Keys equal to its IRI name or a label
  key are left out. -/
  synonymKeys : Std.HashMap Nat (Array String) := {}
  deriving Inhabited

namespace Sig

/-- Id of a term by IRI, creating it if needed. Records the spelling. -/
def termId (g : Sig) (iri : String) (user : String) (name : String := "") : Sig × Nat :=
  let k := iriKey iri
  let sp := (g.spellings.getD k #[])
  let g := if sp.any (·.1 == iri) then g else { g with spellings := g.spellings.insert k (sp.push (iri, user)) }
  match g.ids.get? k with
  | some i => (g, i)
  | none =>
    let i := g.terms.size
    let t : TermInfo := { iri := iri, key := k, name := if name == "" then localName iri else name }
    ({ g with ids := g.ids.insert k i, terms := g.terms.push t }, i)

def lookup (g : Sig) (iri : String) : Option Nat := g.ids.get? (iriKey iri)

def setTerm (g : Sig) (i : Nat) (f : TermInfo → TermInfo) : Sig :=
  { g with terms := g.terms.modify i f }

def indId (g : Sig) (key : String) : Sig × Nat :=
  match g.inds.get? key with
  | some i => (g, i)
  | none =>
    let i := g.indNames.size
    ({ g with inds := g.inds.insert key i, indNames := g.indNames.push key }, i)

def term (g : Sig) (i : Nat) : TermInfo := g.terms.getD i default

/-- An internal name a reader gave to an unnamed class or property expression. -/
def isAux (g : Sig) (i : Nat) : Bool := (g.term i).iri.startsWith "_aux:"

/-- `onto:Name` for display. -/
def label (g : Sig) (i : Nat) : String :=
  let t := g.term i
  if t.onto == "" then t.iri else s!"{t.onto}:{t.name}"

end Sig

end MetaOntology
