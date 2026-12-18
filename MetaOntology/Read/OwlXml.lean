import MetaOntology.Read.RdfXml

/-!
# OWL/XML reader and shared OWL triple emitter

Reads OWL/XML documents (`<Ontology xmlns="http://www.w3.org/2002/07/owl#">`)
directly in core Lean using the XML parser in `RdfXml.lean`, emitting standard
RDF/OWL triples for `readRdf` and recording any unsupported axioms in `bad`
(which `Workspace.lean` surfaces in `Onto.unread`).
-/

namespace MetaOntology

namespace OwlEmit

def rdfNs : String := "http://www.w3.org/1999/02/22-rdf-syntax-ns#"
def rdfsNs : String := "http://www.w3.org/2000/01/rdf-schema#"
def owlNs : String := "http://www.w3.org/2002/07/owl#"
def xsdNs : String := "http://www.w3.org/2001/XMLSchema#"

/-- Synonym annotations whose value may be a node with an `rdfs:label`. -/
def synonymAnnotation (ap : String) : Bool :=
  ap == "http://www.geneontology.org/formats/oboInOwl#hasExactSynonym" ||
  ap == "http://www.geneontology.org/formats/oboInOwl#hasRelatedSynonym" ||
  ap == "http://www.w3.org/2004/02/skos/core#altLabel"

/-- Annotations kept as triples: the text of a term (`rdfs:label`,
`rdfs:comment`), the names a class goes by (`skos:prefLabel`,
`oboInOwl:hasExactSynonym`), which `readRdf` reads as labels, and its related
synonyms (`oboInOwl:hasRelatedSynonym`, `skos:altLabel`), read as synonym keys. -/
def keptAnnotation (ap : String) : Bool :=
  ap == rdfsNs ++ "label" || ap == rdfsNs ++ "comment" ||
  ap == "http://www.w3.org/2004/02/skos/core#prefLabel" || synonymAnnotation ap

structure St where
  out : Array Triple := #[]
  bad : Array String := #[]
  bn : Nat := 0
  tag : String := "o"
  prefixes : Std.HashMap String String := {}
  base : String := ""

abbrev M := StateM St

def defaultPrefixes : Std.HashMap String String :=
  let m : Std.HashMap String String := {}
  let m := m.insert "owl" owlNs
  let m := m.insert "rdf" rdfNs
  let m := m.insert "rdfs" rdfsNs
  let m := m.insert "xsd" xsdNs
  m.insert "xml" "http://www.w3.org/XML/1998/namespace"

def fresh : M Node := do
  let s ← get
  set { s with bn := s.bn + 1 }
  return .blank s!"{s.tag}{s.bn}"

def emit (s : Node) (p : String) (o : Node) : M Unit :=
  modify fun st => { st with out := st.out.push { s := s, p := p, o := o } }

def addUnread (msg : String) : M Unit :=
  modify fun st => { st with bad := st.bad.push msg }

def setPrefix (pfx iri : String) : M Unit :=
  modify fun st => { st with prefixes := st.prefixes.insert pfx iri }

def setBase (b : String) : M Unit :=
  modify fun st => { st with base := b }

def resolvePrefixed (ab : String) : M String := do
  let st ← get
  if ab.startsWith "http://" || ab.startsWith "https://" || ab.startsWith "urn:" then
    return ab
  match ab.splitOn ":" with
  | pfx :: rest =>
    let loc := ":".intercalate rest
    match st.prefixes.get? pfx with
    | some ns => return ns ++ loc
    | none =>
      if pfx == "" && !st.base.isEmpty then
        let sep := if st.base.endsWith "#" || st.base.endsWith "/" then "" else "#"
        return st.base ++ sep ++ loc
      else return ab
  | [] => return ab

def resolveFull (iri : String) : M String := do
  let st ← get
  if st.base.isEmpty then return iri
  else return resolveIri st.base iri

def emitList (items : List Node) : M Node := do
  match items with
  | [] => return .iri (rdfNs ++ "nil")
  | x :: xs =>
    let h ← fresh
    emit h (rdfNs ++ "first") x
    let r ← emitList xs
    emit h (rdfNs ++ "rest") r
    return h

def emitRestriction (prop : String) (pred : String) (val : Node) : M Node := do
  let b ← fresh
  emit b (rdfNs ++ "type") (.iri (owlNs ++ "Restriction"))
  emit b (owlNs ++ "onProperty") (.iri prop)
  emit b pred val
  return b

def emitCardRestriction (prop : String) (cardPred : String) (n : Nat) (filler : Option Node := none) : M Node := do
  let b ← fresh
  emit b (rdfNs ++ "type") (.iri (owlNs ++ "Restriction"))
  emit b (owlNs ++ "onProperty") (.iri prop)
  let nonNegInt := xsdNs ++ "nonNegativeInteger"
  match filler with
  | none =>
    emit b cardPred (.lit (toString n) nonNegInt "")
  | some (.iri c) =>
    if c == owlNs ++ "Thing" || c == rdfsNs ++ "Literal" then
      emit b cardPred (.lit (toString n) nonNegInt "")
    else
      let qPred :=
        if cardPred == owlNs ++ "minCardinality" then owlNs ++ "minQualifiedCardinality"
        else if cardPred == owlNs ++ "maxCardinality" then owlNs ++ "maxQualifiedCardinality"
        else owlNs ++ "qualifiedCardinality"
      emit b qPred (.lit (toString n) nonNegInt "")
      emit b (owlNs ++ "onClass") (.iri c)
  | some other =>
    let qPred :=
      if cardPred == owlNs ++ "minCardinality" then owlNs ++ "minQualifiedCardinality"
      else if cardPred == owlNs ++ "maxCardinality" then owlNs ++ "maxQualifiedCardinality"
      else owlNs ++ "qualifiedCardinality"
    emit b qPred (.lit (toString n) nonNegInt "")
    emit b (owlNs ++ "onClass") other
  return b

def emitIntersection (items : List Node) : M Node := do
  let b ← fresh
  let l ← emitList items
  emit b (owlNs ++ "intersectionOf") l
  return b

def emitUnion (items : List Node) : M Node := do
  let b ← fresh
  let l ← emitList items
  emit b (owlNs ++ "unionOf") l
  return b

def emitComplement (c : Node) : M Node := do
  let b ← fresh
  emit b (owlNs ++ "complementOf") c
  return b

def emitOneOf (items : List Node) : M Node := do
  let b ← fresh
  let l ← emitList items
  emit b (owlNs ++ "oneOf") l
  return b

/-- A data range that is exactly these literals: the same triples Turtle writes
for `Rule.enum` (`rdfs:Datatype` with `owl:oneOf`). -/
def emitDataOneOf (items : List Node) : M Node := do
  let b ← emitOneOf items
  emit b (rdfNs ++ "type") (.iri (rdfsNs ++ "Datatype"))
  return b

/-- `owl:hasKey` of these properties. One property is `Rule.key`; two or more
stay unread in the RDF reader. -/
def emitHasKey (cls : String) (props : List String) : M Unit := do
  let l ← emitList (props.map Node.iri)
  emit (.iri cls) (owlNs ++ "hasKey") l

/-- Emit `EquivalentClasses` for a list of class expression nodes. -/
def emitEquivClasses (nodes : List Node) : M Unit := do
  let named := nodes.filterMap fun n => match n with | .iri s => some s | _ => none
  match named with
  | [] => addUnread "EquivalentClasses with no named class"
  | c0 :: _ =>
    for n in nodes do
      match n with
      | .iri c => if c != c0 then emit (.iri c0) (owlNs ++ "equivalentClass") (.iri c)
      | other => emit (.iri c0) (owlNs ++ "equivalentClass") other

/-- Emit a property chain `p1 ∘ … ∘ pn ⊑ sup`. -/
def emitChain (props : List String) (sup : String) : M Unit := do
  let l ← emitList (props.map Node.iri)
  emit (.iri sup) (owlNs ++ "propertyChainAxiom") l

/-- Emit `DisjointObjectProperties` / `DisjointDataProperties`. -/
def emitDisjointProps (props : List String) : M Unit := do
  match props with
  | [a, b] => emit (.iri a) (owlNs ++ "propertyDisjointWith") (.iri b)
  | _ :: _ :: _ =>
    let bn ← fresh
    emit bn (rdfNs ++ "type") (.iri (owlNs ++ "AllDisjointProperties"))
    let l ← emitList (props.map Node.iri)
    emit bn (owlNs ++ "members") l
  | _ => pure ()

/-- Emit `DisjointClasses` for a list of class expression nodes. -/
def emitDisjointClasses (nodes : List Node) : M Unit := do
  let named := nodes.filterMap fun n => match n with | .iri s => some s | _ => none
  if named.length < nodes.length then
    addUnread "DisjointClasses containing a complex class expression"
  match named with
  | [a, b] => emit (.iri a) (owlNs ++ "disjointWith") (.iri b)
  | a :: b :: rest =>
    let bn ← fresh
    emit bn (rdfNs ++ "type") (.iri (owlNs ++ "AllDisjointClasses"))
    let l ← emitList ((a :: b :: rest).map Node.iri)
    emit bn (owlNs ++ "members") l
  | _ => pure ()

end OwlEmit

namespace OwlXml

open OwlEmit

def localTag (name : String) : String :=
  match name.splitOn ":" with
  | [_, l] => l
  | _ => name

def attrVal? (attrs : Array (String × String)) (k : String) : Option String :=
  (attrs.find? (·.1 == k)).map (·.2)

def childElems (kids : Array Xml.Node) : Array Xml.Node :=
  kids.filter fun
    | .elem n _ _ => localTag n != "Annotation"
    | .text _ => false

def elemText (kids : Array Xml.Node) : String :=
  kids.foldl (fun a k => match k with | .text t => a ++ t | _ => a) ""

/-- Resolve the IRI of an OWL/XML entity element (`IRI` or `abbreviatedIRI` attribute). -/
def entityIri? (e : Xml.Node) : M (Option String) := do
  match e with
  | .elem n attrs kids =>
    let tag := localTag n
    if tag == "IRI" then
      let raw := (elemText kids).trimAscii.toString
      return some (← resolveFull raw)
    else if tag == "AbbreviatedIRI" then
      let raw := (elemText kids).trimAscii.toString
      return some (← resolvePrefixed raw)
    else
      match attrVal? attrs "IRI", attrVal? attrs "abbreviatedIRI" with
      | some iri, _ => return some (← resolveFull iri)
      | none, some ab => return some (← resolvePrefixed ab)
      | none, none => return none
  | .text _ => return none

def parseInd (e : Xml.Node) : M (Option Node) := do
  match e with
  | .elem n attrs _ =>
    let tag := localTag n
    if tag == "NamedIndividual" then
      return (← entityIri? e).map Node.iri
    else if tag == "AnonymousIndividual" then
      let st ← get
      let nid := (attrVal? attrs "nodeID").getD s!"a{st.bn}"
      return some (.blank s!"{st.tag}_{nid}")
    else return none
  | .text _ => return none

def parseLit (e : Xml.Node) : M (Option Node) := do
  match e with
  | .elem n attrs kids =>
    if localTag n != "Literal" then return none
    let txt := elemText kids
    let lang := (attrVal? attrs "xml:lang").getD ""
    let dt ← match attrVal? attrs "datatypeIRI" with
      | some d => resolveFull d
      | none => pure ""
    return some (.lit txt dt lang)
  | .text _ => return none

/-- `DataOneOf` of literals, as a datatype node. Anything else is `none`. -/
def dataOneOfNode (e : Xml.Node) : M (Option Node) := do
  match e with
  | .elem n _ kids =>
    if localTag n != "DataOneOf" then return none
    let mut lits : List Node := []
    for c in childElems kids do
      match ← parseLit c with
      | some lit => lits := lits ++ [lit]
      | none => return none
    if lits.isEmpty then return none
    return some (← emitDataOneOf lits)
  | .text _ => return none

/-- Emit triples for an OWL/XML class expression, returning its RDF node. -/
partial def parseClassExpr (e : Xml.Node) : M (Option Node) := do
  match e with
  | .text _ => return none
  | .elem n attrs kids =>
    let tag := localTag n
    let ch := childElems kids
    match tag with
    | "Class" =>
      return (← entityIri? e).map Node.iri
    | "ObjectSomeValuesFrom" | "DataSomeValuesFrom" =>
      if ch.size < 2 then return none
      let some p ← entityIri? ch[0]! | addUnread s!"{tag}: complex property expression"; return none
      let some filler ← parseClassOrRange ch[1]! | addUnread s!"{tag}: unsupported filler"; return none
      return some (← emitRestriction p (owlNs ++ "someValuesFrom") filler)
    | "ObjectAllValuesFrom" | "DataAllValuesFrom" =>
      if ch.size < 2 then return none
      let some p ← entityIri? ch[0]! | addUnread s!"{tag}: complex property expression"; return none
      let some filler ← parseClassOrRange ch[1]! | addUnread s!"{tag}: unsupported filler"; return none
      return some (← emitRestriction p (owlNs ++ "allValuesFrom") filler)
    | "ObjectHasValue" =>
      if ch.size < 2 then return none
      let some p ← entityIri? ch[0]! | addUnread "ObjectHasValue: complex property expression"; return none
      let some ind ← parseInd ch[1]! | addUnread "ObjectHasValue: missing individual"; return none
      return some (← emitRestriction p (owlNs ++ "hasValue") ind)
    | "DataHasValue" =>
      if ch.size < 2 then return none
      let some p ← entityIri? ch[0]! | addUnread "DataHasValue: missing property"; return none
      let some lit ← parseLit ch[1]! | addUnread "DataHasValue: missing literal"; return none
      return some (← emitRestriction p (owlNs ++ "hasValue") lit)
    | "ObjectIntersectionOf" =>
      let mut items : List Node := []
      for c in ch do
        let some cn ← parseClassExpr c | addUnread "ObjectIntersectionOf: unsupported member"; return none
        items := items ++ [cn]
      return some (← emitIntersection items)
    | "ObjectUnionOf" =>
      let mut items : List Node := []
      for c in ch do
        let some cn ← parseClassExpr c | addUnread "ObjectUnionOf: unsupported member"; return none
        items := items ++ [cn]
      return some (← emitUnion items)
    | "ObjectComplementOf" =>
      if ch.isEmpty then return none
      let some cn ← parseClassExpr ch[0]! | addUnread "ObjectComplementOf: unsupported inner expression"; return none
      return some (← emitComplement cn)
    | "ObjectMinCardinality" | "DataMinCardinality"
    | "ObjectMaxCardinality" | "DataMaxCardinality"
    | "ObjectExactCardinality" | "DataExactCardinality" =>
      if ch.isEmpty then return none
      let some nStr := attrVal? attrs "cardinality" | addUnread s!"{tag}: missing cardinality"; return none
      let some num := nStr.toNat? | addUnread s!"{tag}: bad cardinality {nStr}"; return none
      let some p ← entityIri? ch[0]! | addUnread s!"{tag}: complex property expression"; return none
      let pred :=
        if tag.endsWith "MinCardinality" then owlNs ++ "minCardinality"
        else if tag.endsWith "MaxCardinality" then owlNs ++ "maxCardinality"
        else owlNs ++ "cardinality"
      let filler ← if ch.size ≥ 2 then parseClassOrRange ch[1]! else pure none
      return some (← emitCardRestriction p pred num filler)
    | "ObjectOneOf" =>
      let mut inds : List Node := []
      for c in ch do
        if let some ind ← parseInd c then inds := inds ++ [ind]
      return some (← emitOneOf inds)
    | other =>
      addUnread s!"unsupported OWL/XML class expression: {other}"
      return none
where
  parseClassOrRange (e : Xml.Node) : M (Option Node) := do
    match e with
    | .elem n _ _ =>
      if localTag n == "Datatype" then
        return (← entityIri? e).map Node.iri
      else parseClassExpr e
    | .text _ => return none

def processAxiom (e : Xml.Node) : M Unit := do
  let .elem n attrs kids := e | return
  let tag := localTag n
  let ch := childElems kids
  match tag with
  | "Prefix" =>
    match attrVal? attrs "name", attrVal? attrs "IRI" with
    | some pfx, some iri => setPrefix pfx iri
    | _, _ => pure ()
  | "Import" | "Annotation" => pure ()
  | "Declaration" =>
    if let some ent := ch[0]? then
      if let .elem en _ _ := ent then
        let etag := localTag en
        if let some iri ← entityIri? ent then
          let ty : Option String := match etag with
            | "Class" => some (owlNs ++ "Class")
            | "ObjectProperty" => some (owlNs ++ "ObjectProperty")
            | "DataProperty" => some (owlNs ++ "DatatypeProperty")
            | "NamedIndividual" => some (owlNs ++ "NamedIndividual")
            | "AnnotationProperty" => some (owlNs ++ "AnnotationProperty")
            | "Datatype" => some (rdfsNs ++ "Datatype")
            | _ => none
          if let some t := ty then emit (.iri iri) (rdfNs ++ "type") (.iri t)
  | "SubClassOf" =>
    if ch.size < 2 then addUnread "SubClassOf: missing operands"; return
    match ← parseClassExpr ch[0]!, ← parseClassExpr ch[1]! with
    | some (.iri c1), some n2 => emit (.iri c1) (rdfsNs ++ "subClassOf") n2
    | some _, some _ => addUnread "SubClassOf: complex subclass expression (GCI)"
    | _, _ => pure ()
  | "EquivalentClasses" =>
    let mut nodes : List Node := []
    let mut ok := true
    for c in ch do
      match ← parseClassExpr c with
      | some cn => nodes := nodes ++ [cn]
      | none => ok := false
    if ok && nodes.length ≥ 2 then emitEquivClasses nodes
    else if ok then addUnread "EquivalentClasses: fewer than 2 classes"
  | "DisjointClasses" =>
    let mut nodes : List Node := []
    let mut ok := true
    for c in ch do
      match ← parseClassExpr c with
      | some cn => nodes := nodes ++ [cn]
      | none => ok := false
    if ok && nodes.length ≥ 2 then emitDisjointClasses nodes
  | "ObjectPropertyDomain" | "DataPropertyDomain" =>
    if ch.size < 2 then addUnread s!"{tag}: missing operands"; return
    let some p ← entityIri? ch[0]! | addUnread s!"{tag}: complex property expression"; return
    let some c ← parseClassExpr ch[1]! | return
    emit (.iri p) (rdfsNs ++ "domain") c
  | "ObjectPropertyRange" =>
    if ch.size < 2 then addUnread "ObjectPropertyRange: missing operands"; return
    let some p ← entityIri? ch[0]! | addUnread "ObjectPropertyRange: complex property expression"; return
    let some c ← parseClassExpr ch[1]! | return
    emit (.iri p) (rdfsNs ++ "range") c
  | "DataPropertyRange" =>
    if ch.size < 2 then addUnread "DataPropertyRange: missing operands"; return
    let some p ← entityIri? ch[0]! | addUnread "DataPropertyRange: missing property"; return
    if let some dt ← entityIri? ch[1]! then
      emit (.iri p) (rdfsNs ++ "range") (.iri dt)
    else if let some node ← dataOneOfNode ch[1]! then
      emit (.iri p) (rdfsNs ++ "range") node
    else addUnread s!"DataPropertyRange on {localName p}: complex data range"
  | "HasKey" =>
    if ch.isEmpty then addUnread "HasKey: missing class"; return
    let some cls ← parseClassExpr ch[0]! | addUnread "HasKey: unsupported class"; return
    let .iri c := cls | addUnread "HasKey: complex class"; return
    let mut ps : List String := []
    let mut ok := true
    for p in ch.toList.drop 1 do
      match ← entityIri? p with
      | some iri => ps := ps ++ [iri]
      | none => ok := false
    if !ok || ps.isEmpty then addUnread s!"{localName c}: hasKey"
    else emitHasKey c ps
  | "SubObjectPropertyOf" | "SubDataPropertyOf" =>
    if ch.size < 2 then addUnread s!"{tag}: missing operands"; return
    match ch[0]! with
    | .elem pn _ pch =>
      if localTag pn == "ObjectPropertyChain" then
        let some sup ← entityIri? ch[1]! | addUnread "property chain: complex super-property"; return
        let mut ps : List String := []
        for c in childElems pch do
          let some q ← entityIri? c | addUnread s!"{localName sup}: property chain"; return
          ps := ps ++ [q]
        emitChain ps sup
        return
    | _ => pure ()
    let some p1 ← entityIri? ch[0]! | addUnread s!"{tag}: complex sub-property"; return
    let some p2 ← entityIri? ch[1]! | addUnread s!"{tag}: complex super-property"; return
    emit (.iri p1) (rdfsNs ++ "subPropertyOf") (.iri p2)
  | "EquivalentObjectProperties" | "EquivalentDataProperties" =>
    let mut ps : List String := []
    for c in ch do
      if let some p ← entityIri? c then ps := ps ++ [p]
      else addUnread s!"{tag}: complex property expression"; return
    match ps with
    | p0 :: rest =>
      for p in rest do emit (.iri p0) (owlNs ++ "equivalentProperty") (.iri p)
    | _ => pure ()
  | "DisjointObjectProperties" | "DisjointDataProperties" =>
    let mut ps : List String := []
    for c in ch do
      let some q ← entityIri? c | addUnread s!"{tag}: complex property expression"; return
      ps := ps ++ [q]
    emitDisjointProps ps
  | "InverseObjectProperties" =>
    if ch.size < 2 then addUnread "InverseObjectProperties: missing operands"; return
    let some p ← entityIri? ch[0]! | addUnread "InverseObjectProperties: complex property"; return
    let some q ← entityIri? ch[1]! | addUnread "InverseObjectProperties: complex property"; return
    emit (.iri p) (owlNs ++ "inverseOf") (.iri q)
  | "TransitiveObjectProperty" =>
    if let some c0 := ch[0]? then
      if let some p ← entityIri? c0 then emit (.iri p) (rdfNs ++ "type") (.iri (owlNs ++ "TransitiveProperty"))
      else addUnread "TransitiveObjectProperty: complex property"
  | "SymmetricObjectProperty" =>
    if let some c0 := ch[0]? then
      if let some p ← entityIri? c0 then emit (.iri p) (rdfNs ++ "type") (.iri (owlNs ++ "SymmetricProperty"))
      else addUnread "SymmetricObjectProperty: complex property"
  | "FunctionalObjectProperty" | "FunctionalDataProperty" =>
    if let some c0 := ch[0]? then
      if let some p ← entityIri? c0 then emit (.iri p) (rdfNs ++ "type") (.iri (owlNs ++ "FunctionalProperty"))
      else addUnread s!"{tag}: complex property"
  | "IrreflexiveObjectProperty" =>
    if let some c0 := ch[0]? then
      if let some p ← entityIri? c0 then emit (.iri p) (rdfNs ++ "type") (.iri (owlNs ++ "IrreflexiveProperty"))
      else addUnread "IrreflexiveObjectProperty: complex property"
  | "InverseFunctionalObjectProperty" =>
    if let some c0 := ch[0]? then
      if let some p ← entityIri? c0 then emit (.iri p) (rdfNs ++ "type") (.iri (owlNs ++ "InverseFunctionalProperty"))
      else addUnread "InverseFunctionalObjectProperty: complex property"
  | "AsymmetricObjectProperty" =>
    if let some c0 := ch[0]? then
      if let some p ← entityIri? c0 then emit (.iri p) (rdfNs ++ "type") (.iri (owlNs ++ "AsymmetricProperty"))
      else addUnread "AsymmetricObjectProperty: complex property"
  | "ReflexiveObjectProperty" =>
    if let some c0 := ch[0]? then
      if let some p ← entityIri? c0 then emit (.iri p) (rdfNs ++ "type") (.iri (owlNs ++ "ReflexiveProperty"))
      else addUnread "ReflexiveObjectProperty: complex property"
  | "ClassAssertion" =>
    if ch.size < 2 then addUnread "ClassAssertion: missing operands"; return
    let some c ← parseClassExpr ch[0]! | return
    let some ind ← parseInd ch[1]! | addUnread "ClassAssertion: missing individual"; return
    match c with
    | .iri ci => emit ind (rdfNs ++ "type") (.iri ci)
    | _ => addUnread "ClassAssertion with complex class expression"
  | "ObjectPropertyAssertion" =>
    if ch.size < 3 then addUnread "ObjectPropertyAssertion: missing operands"; return
    let some p ← entityIri? ch[0]! | addUnread "ObjectPropertyAssertion: complex property"; return
    let some s ← parseInd ch[1]! | addUnread "ObjectPropertyAssertion: missing subject"; return
    let some o ← parseInd ch[2]! | addUnread "ObjectPropertyAssertion: missing object"; return
    emit s p o
  | "DataPropertyAssertion" =>
    if ch.size < 3 then addUnread "DataPropertyAssertion: missing operands"; return
    let some p ← entityIri? ch[0]! | addUnread "DataPropertyAssertion: missing property"; return
    let some s ← parseInd ch[1]! | addUnread "DataPropertyAssertion: missing subject"; return
    let some v ← parseLit ch[2]! | addUnread "DataPropertyAssertion: missing literal"; return
    emit s p v
  | "SameIndividual" =>
    let mut inds : List Node := []
    for c in ch do
      if let some ind ← parseInd c then inds := inds ++ [ind]
    match inds with
    | i0 :: rest =>
      for ind in rest do emit i0 (owlNs ++ "sameAs") ind
    | _ => pure ()
  | "DifferentIndividuals" =>
    let mut inds : List Node := []
    for c in ch do
      if let some ind ← parseInd c then inds := inds ++ [ind]
    let arr := inds.toArray
    for i in [0:arr.size] do
      for j in [i + 1 : arr.size] do
        emit arr[i]! (owlNs ++ "differentFrom") arr[j]!
  | "AnnotationAssertion" =>
    if ch.size ≥ 3 then
      let some ap ← entityIri? ch[0]! | return
      if keptAnnotation ap then
        -- the subject: an IRI, or an anonymous individual (a synonym node)
        let subj? ← match ← entityIri? ch[1]! with
          | some s => pure (some (Node.iri s))
          | none => parseInd ch[1]!
        let some subj := subj? | return
        if let some lit ← parseLit ch[2]! then
          emit subj ap lit
        else if synonymAnnotation ap then
          -- a synonym written as a node: its `rdfs:label` is the text
          let val? ← match ← entityIri? ch[2]! with
            | some v => pure (some (Node.iri v))
            | none => parseInd ch[2]!
          if let some v := val? then emit subj ap v
  | other =>
    addUnread s!"unsupported OWL/XML axiom: {other}"

end OwlXml

/-- Read an already-parsed OWL/XML `<Ontology>` root element into RDF/OWL triples
and a list of unread/unsupported axiom descriptions. -/
def parseOwlXml (root : Xml.Node) (tag : String := "ox") : Array Triple × Array String :=
  match root with
  | .elem _ attrs kids =>
    let base := (OwlXml.attrVal? attrs "xml:base" <|> OwlXml.attrVal? attrs "ontologyIRI").getD ""
    let init : OwlEmit.St := { tag := tag, prefixes := OwlEmit.defaultPrefixes, base := base }
    let (_, st) := (do
      for k in kids do
        OwlXml.processAxiom k).run init
    (st.out, st.bad)
  | .text _ => (#[], #["OWL/XML root is not an element"])

end MetaOntology
