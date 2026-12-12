import MetaOntology.Read.Types
import MetaOntology.Read.JsonLd

/-!
# Reading RDFS, OWL and schema.org triples

Restrictions whose value is a named class of the ontology are read as rules
(`someValuesFrom` as `someVal`, `allValuesFrom` as `allVal`), also inside
`owl:equivalentClass` and `owl:intersectionOf`; a class defined as the
intersection of named classes is read both ways (`sub` to each part, `inter`
back).

The same triples can mean different things depending on the vocabulary:
several `rdfs:domain` values must all hold, several `schema:domainIncludes`
values mean one of them. Rules this reader cannot express are kept in
`unread` with a short description, never dropped silently.
-/

namespace MetaOntology

namespace V
def rdf := "http://www.w3.org/1999/02/22-rdf-syntax-ns#"
def rdfs := "http://www.w3.org/2000/01/rdf-schema#"
def owl := "http://www.w3.org/2002/07/owl#"
def xsd := "http://www.w3.org/2001/XMLSchema#"
def type := rdf ++ "type"
def subClassOf := rdfs ++ "subClassOf"
def subPropertyOf := rdfs ++ "subPropertyOf"
def domain := rdfs ++ "domain"
def range := rdfs ++ "range"
def label := rdfs ++ "label"
def comment := rdfs ++ "comment"
def equivalentClass := owl ++ "equivalentClass"
def equivalentProperty := owl ++ "equivalentProperty"
def disjointWith := owl ++ "disjointWith"
def sameAs := owl ++ "sameAs"
def thing := owl ++ "Thing"
def resource := rdfs ++ "Resource"
def literal := rdfs ++ "Literal"
end V

def isSchemaNs (iri : String) (suffix : String) : Bool :=
  iri == "https://schema.org/" ++ suffix || iri == "http://schema.org/" ++ suffix

def isDcamNs (iri : String) (suffix : String) : Bool :=
  iri == "http://purl.org/dc/dcam/" ++ suffix

def classTypes : List String :=
  [V.owl ++ "Class", V.rdfs ++ "Class", V.rdfs ++ "Datatype"]

def propTypes : List String :=
  [V.owl ++ "ObjectProperty", V.owl ++ "DatatypeProperty", V.rdf ++ "Property",
   V.owl ++ "FunctionalProperty", V.owl ++ "InverseFunctionalProperty",
   V.owl ++ "TransitiveProperty", V.owl ++ "SymmetricProperty", V.owl ++ "AnnotationProperty",
   V.owl ++ "AsymmetricProperty", V.owl ++ "IrreflexiveProperty", V.owl ++ "ReflexiveProperty"]

/-- OWL predicates that state no rule about the model. -/
def owlAnnotations : List String :=
  ["versionInfo", "versionIRI", "priorVersion", "backwardCompatibleWith", "incompatibleWith",
   "deprecated", "imports", "annotatedSource", "annotatedProperty", "annotatedTarget"].map (V.owl ++ ·)

def nodeIri? : Node → Option String
  | .iri s => some s
  | _ => none

def nodeText : Node → String
  | .iri s => s
  | .blank s => "_:" ++ s
  | .lit s _ _ => s

structure RdfIndex where
  out : Std.HashMap Node (Array (String × Node)) := {}

def RdfIndex.get (x : RdfIndex) (n : Node) (p : String) : List Node :=
  ((x.out.getD n #[]).filter (·.1 == p)).toList.map (·.2)

def RdfIndex.get1 (x : RdfIndex) (n : Node) (p : String) : Option Node :=
  (x.get n p).head?

partial def RdfIndex.list (x : RdfIndex) (n : Node) (fuel : Nat := 10000) : List Node :=
  if fuel == 0 then [] else
  match n with
  | .iri s => if s == V.rdf ++ "nil" then [] else []
  | _ =>
    match x.get1 n (V.rdf ++ "first") with
    | none => []
    | some f => f :: (match x.get1 n (V.rdf ++ "rest") with
      | some r => x.list r (fuel - 1)
      | none => [])

/-- The namespace of an IRI: everything up to the last `/` or `#`. -/
def namespaceOf (iri : String) : String :=
  let l := localName iri
  (iri.dropEnd l.length).toString

/-- Read one ontology from triples. Terms belong to it when they are defined in
the file and live in its main namespace (or one of `extraNs`); files such as
schema.org also declare terms of other vocabularies, which stay foreign. -/
def readRdf (g0 : Sig) (name : String) (triples : Array Triple) (extraNs : List String := []) :
    Sig × Onto := Id.run do
  let mut g := g0
  let mut idx : RdfIndex := {}
  for t in triples do
    idx := { out := idx.out.insert t.s ((idx.out.getD t.s #[]).push (t.p, t.o)) }
  -- defined terms
  let mut classes : Std.HashSet String := {}
  let mut props : Std.HashSet String := {}
  let mut dataProps : Std.HashSet String := {}
  let mut schemaStyle := false
  for t in triples do
    if t.p == V.type then
      if let (.iri s, .iri o) := (t.s, t.o) then
        if classTypes.contains o then classes := classes.insert s
        if propTypes.contains o then props := props.insert s
        if o == V.owl ++ "DatatypeProperty" then dataProps := dataProps.insert s
    if isSchemaNs t.p "domainIncludes" || isSchemaNs t.p "rangeIncludes" then schemaStyle := true
  -- data properties by range
  for t in triples do
    if t.p == V.range then
      if let (.iri s, .iri o) := (t.s, t.o) then
        if o.startsWith V.xsd || o == V.literal then dataProps := dataProps.insert s
  -- terms used by a rule without an `rdf:type`: RDFS makes both sides of
  -- `subClassOf` classes, both sides of `subPropertyOf` properties, and the
  -- subject of `domain` or `range` a property whose value is a class
  let mut usedC : Std.HashSet String := {}
  let mut usedP : Std.HashSet String := {}
  let skipC (o : String) : Bool :=
    o == V.thing || o == V.resource || o == V.literal || o.startsWith V.xsd || o.startsWith V.rdf || o.startsWith V.rdfs
  for t in triples do
    if let .iri s := t.s then
      if t.p == V.subClassOf || t.p == V.equivalentClass || t.p == V.disjointWith then
        usedC := usedC.insert s
        if let .iri o := t.o then if !skipC o then usedC := usedC.insert o
      else if t.p == V.subPropertyOf || t.p == V.equivalentProperty then
        usedP := usedP.insert s
        if let .iri o := t.o then usedP := usedP.insert o
      else if t.p == V.domain || t.p == V.range then
        usedP := usedP.insert s
        if let .iri o := t.o then if !skipC o then usedC := usedC.insert o
  -- main namespace: from declared terms, or from used ones when nothing is declared
  let mut nsCount : Std.HashMap String Nat := {}
  for c in (if classes.isEmpty && props.isEmpty then usedC.toArray ++ usedP.toArray else classes.toArray ++ props.toArray) do
    let k := iriKey (namespaceOf c)
    nsCount := nsCount.insert k (nsCount.getD k 0 + 1)
  let mainNs := (nsCount.toArray.qsort (fun a b => a.2 > b.2 || (a.2 == b.2 && a.1 < b.1)))[0]?.map (·.1) |>.getD ""
  for c in usedC.toArray.qsort (· < ·) do
    if !classes.contains c && !props.contains c then
      classes := classes.insert c
  for p in usedP.toArray.qsort (· < ·) do
    if !classes.contains p && !props.contains p then
      props := props.insert p
  let nsOk (s : String) : Bool :=
    let k := iriKey (namespaceOf s)
    k == mainNs || extraNs.any (fun e => iriKey e == k)
  classes := classes.toArray.filter nsOk |>.foldl (·.insert ·) {}
  props := props.toArray.filter nsOk |>.foldl (·.insert ·) {}
  -- individuals: typed by a class defined here
  let mut indivs : Array (String × String) := #[]
  let mut punned : Array String := #[]
  for t in triples do
    if t.p == V.type then
      if let (.iri s, .iri o) := (t.s, t.o) then
        if classes.contains o && !classTypes.contains o then
          indivs := indivs.push (s, o)
          if classes.contains s then punned := punned.push (localName s)
  let isOwn (s : String) : Bool := classes.contains s || props.contains s
  let mut o : Onto := { name := name, style := if schemaStyle then "schema.org" else "rdfs-owl" }
  -- register own terms
  let sortedC := classes.toArray.qsort (· < ·)
  let sortedP := props.toArray.qsort (· < ·)
  for c in sortedC do
    let (g', i) := g.termId c name
    g := g'
    let text := (idx.get (.iri c) V.label ++ idx.get (.iri c) V.comment).map nodeText
    let tx := takeS (" ".intercalate text) 400
    g := g.setTerm i fun t => { t with onto := name, kind := .cls, text := tx }
    o := { o with terms := o.terms.push i }
  for p in sortedP do
    if classes.contains p then continue
    let (g', i) := g.termId p name
    g := g'
    let text := (idx.get (.iri p) V.label ++ idx.get (.iri p) V.comment).map nodeText
    let k : Kind := if dataProps.contains p then .data else .prop
    let tx := takeS (" ".intercalate text) 400
    g := g.setTerm i fun t => { t with onto := name, kind := k, text := tx }
    o := { o with terms := o.terms.push i }
  let mut rules : Array RuleRec := #[]
  -- `c` is one of the named classes `ms` (read after all rules: `c` is below what they all share)
  let mut covers : Array (Nat × List Nat) := #[]
  let mut unread : Array String := #[]
  let mut decls : Array Decl := #[]
  let trivial (s : String) : Bool := s == V.thing || s == V.resource
  let idOf (g : Sig) (s : String) : Sig × Nat := g.termId s name
  -- class expressions under a named class `a`: returns rules and unread notes
  let superExpr (g : Sig) (a : String) (aId : Nat) (e : Node) (depth : Nat) :
      Sig × Array Rule × Array String := Id.run do
    let mut g := g
    let mut rs : Array Rule := #[]
    let mut un : Array String := #[]
    let mut stack : List (Node × Nat) := [(e, depth)]
    while !stack.isEmpty do
      let (e, d) := stack.head!
      stack := stack.tail!
      if d > 6 then un := un.push s!"{localName a}: nested class expression"; continue
      match e with
      | .iri _ => pure ()
      | _ =>
        let types := (idx.get e V.type).filterMap nodeIri?
        if types.contains (V.owl ++ "Restriction") then
          match idx.get1 e (V.owl ++ "onProperty") with
          | some (.iri p) =>
            if !isOwn p then
              un := un.push s!"{localName a}: restriction on a property of another ontology ({localName p})"
            else
              let (g', pid) := idOf g p
              g := g'
              let num (k : String) : Option Nat := match idx.get1 e (V.owl ++ k) with
                | some (.lit v _ _) => v.toNat?
                | _ => none
              let mut done := false
              if let some f := idx.get1 e (V.owl ++ "someValuesFrom") then
                done := true
                match f with
                | .iri fc =>
                  if fc == V.thing then rs := rs.push (.minCard aId pid 1)
                  else if isOwn fc then
                    let (g', fid) := idOf g fc
                    g := g'
                    rs := rs.push (.someVal aId pid fid)
                  else
                    rs := rs.push (.minCard aId pid 1)
                    un := un.push s!"{localName a}: the class required for {localName p} values"
                | _ =>
                  rs := rs.push (.minCard aId pid 1)
                  un := un.push s!"{localName a}: the class required for {localName p} values"
              if let some n := num "minCardinality" then rs := rs.push (.minCard aId pid n); done := true
              if let some n := num "cardinality" then
                rs := rs.push (.minCard aId pid n) |>.push (.maxCard aId pid n); done := true
              if let some n := num "maxCardinality" then rs := rs.push (.maxCard aId pid n); done := true
              if let some n := num "minQualifiedCardinality" then
                rs := rs.push (.minCard aId pid n); done := true
                un := un.push s!"{localName a}: the class required for {localName p} values"
              if let some n := num "qualifiedCardinality" then
                rs := rs.push (.minCard aId pid n); done := true
                un := un.push s!"{localName a}: at most {n} {localName p} values of one class"
              if (num "maxQualifiedCardinality").isSome then
                un := un.push s!"{localName a}: at most some {localName p} values of one class"; done := true
              if let some f := idx.get1 e (V.owl ++ "allValuesFrom") then
                done := true
                match f with
                | .iri fc =>
                  if fc == V.thing then pure ()
                  else if isOwn fc then
                    let (g', fid) := idOf g fc
                    g := g'
                    rs := rs.push (.allVal aId pid fid)
                  else un := un.push s!"{localName a}: every {localName p} value is of one class"
                | _ => un := un.push s!"{localName a}: every {localName p} value is of one class"
              if let some v := idx.get1 e (V.owl ++ "hasValue") then
                rs := rs.push (.minCard aId pid 1); done := true
                un := un.push s!"{localName a}: {localName p} has the value {localName (nodeText v)}"
              if !done then un := un.push s!"{localName a}: restriction on {localName p}"
          | _ => un := un.push s!"{localName a}: restriction"
        else if let some l := idx.get1 e (V.owl ++ "intersectionOf") then
          for m in idx.list l do
            match m with
            | .iri c =>
              if trivial c then pure ()
              else if isOwn c then
                let (g', cid) := idOf g c
                g := g'
                rs := rs.push (.sub aId cid)
              else un := un.push s!"{localName a}: part of a class of another ontology ({localName c})"
            | other => stack := (other, d + 1) :: stack
        else if (idx.get1 e (V.owl ++ "unionOf")).isSome then
          un := un.push s!"{localName a}: is one of several classes"
        else if (idx.get1 e (V.owl ++ "complementOf")).isSome then
          un := un.push s!"{localName a}: is not of a class"
        else if (idx.get1 e (V.owl ++ "oneOf")).isSome then
          un := un.push s!"{localName a}: is one of listed things"
        else un := un.push s!"{localName a}: class expression"
    return (g, rs, un)
  let ownSubjects := triples.filter fun t => match t.s with
    | .iri s => isOwn s
    | _ => false
  -- schema.org style domains and ranges collect per property
  let mut domInc : Std.HashMap String (Array String) := {}
  let mut rngInc : Std.HashMap String (Array String) := {}
  for t in ownSubjects do
    let s := (nodeIri? t.s).getD ""
    let (g1, sid) := idOf g s
    g := g1
    let p := t.p
    let unionMembers : Node → Option (List String) := fun e =>
      match idx.get1 e (V.owl ++ "unionOf") with
      | some l =>
        let ms := (idx.list l)
        let named := ms.filterMap nodeIri?
        if named.length == ms.length && !named.isEmpty && named.all isOwn then some named else none
      | none => none
    if p == V.subClassOf && (match t.o with | .iri _ => false | e => (unionMembers e).isSome) then
      let ms := (unionMembers t.o).getD []
      let mut ids : List Nat := []
      for m in ms do
        let (g', mid) := idOf g m; g := g'; ids := ids ++ [mid]
      covers := covers.push (sid, ids)
      unread := unread.push s!"{localName s}: is one of several classes (read as far as their shared classes)"
    else if p == V.equivalentClass && (match t.o with | .iri _ => false | e => (unionMembers e).isSome) then
      let ms := (unionMembers t.o).getD []
      let mut ids : List Nat := []
      for m in ms do
        let (g', mid) := idOf g m; g := g'; ids := ids ++ [mid]
        rules := rules.push ⟨.sub mid sid, name⟩
      covers := covers.push (sid, ids)
      unread := unread.push s!"{localName s}: is exactly one of several classes (read: each of them is a {localName s}, and {localName s} is below the classes they all share)"
    else if p == V.subClassOf then
      match t.o with
      | .iri c =>
        if trivial c then pure ()
        else if isOwn c then
          let (g', cid) := idOf g c; g := g'; rules := rules.push ⟨.sub sid cid, name⟩
        else decls := decls.push { src := sid, dstIri := c, rel := .narrower, declBy := name }
      | e =>
        let (g', rs, un) := superExpr g s sid e 0
        g := g'
        rules := rules ++ rs.map (⟨·, name⟩); unread := unread ++ un
    else if p == V.equivalentClass then
      match t.o with
      | .iri c =>
        if isOwn c then
          let (g', cid) := idOf g c; g := g'
          rules := rules.push ⟨.sub sid cid, name⟩ |>.push ⟨.sub cid sid, name⟩
        else decls := decls.push { src := sid, dstIri := c, rel := .same, declBy := name }
      | e =>
        -- `a` is exactly `b` with `p` = `v`
        let parts := match idx.get1 e (V.owl ++ "intersectionOf") with
          | some l => idx.list l
          | none => []
        let named := parts.filterMap nodeIri?
        let rest := parts.filter fun n => (nodeIri? n).isNone
        let hv := rest.filterMap fun r =>
          match idx.get1 r (V.owl ++ "onProperty"), idx.get1 r (V.owl ++ "hasValue") with
          | some (.iri pp), some v => some (pp, nodeText v)
          | _, _ => none
        let namedOwn := named.filter fun c => !trivial c
        if named.length == 1 && rest.length == 1 && hv.length == 1 && isOwn named.head! && isOwn hv.head!.1 then
          let (g', bid) := idOf g named.head!; g := g'
          let (g'', pid) := idOf g hv.head!.1; g := g''
          rules := rules.push ⟨.defn sid bid pid hv.head!.2, name⟩
        else if !parts.isEmpty && rest.isEmpty && !namedOwn.isEmpty && namedOwn.all isOwn then
          -- exactly the things in all of these named classes: both directions
          let mut ids : List Nat := []
          for c in namedOwn do
            let (g', cid) := idOf g c; g := g'; ids := ids ++ [cid]
            rules := rules.push ⟨.sub sid cid, name⟩
          rules := rules.push ⟨.inter sid ids, name⟩
        else
          let (g', rs, un) := superExpr g s sid e 0
          g := g'
          rules := rules ++ rs.map (⟨·, name⟩)
          unread := unread ++ un |>.push s!"{localName s}: definition by conditions (only its 'is a' half was read)"
    else if p == V.disjointWith then
      match t.o with
      | .iri c =>
        if isOwn c then
          let (g', cid) := idOf g c; g := g'; rules := rules.push ⟨.disj sid cid, name⟩
        else decls := decls.push { src := sid, dstIri := c, rel := .disjoint, declBy := name }
      | _ => unread := unread.push s!"{localName s}: disjoint with a class expression"
    else if p == V.subPropertyOf then
      match t.o with
      | .iri q =>
        if isOwn q then
          let (g', qid) := idOf g q; g := g'; rules := rules.push ⟨.subProp sid qid, name⟩
        else decls := decls.push { src := sid, dstIri := q, rel := .narrower, declBy := name }
      | _ => unread := unread.push s!"{localName s}: subproperty of an expression"
    else if p == V.equivalentProperty then
      match t.o with
      | .iri q =>
        if isOwn q then
          let (g', qid) := idOf g q; g := g'
          rules := rules.push ⟨.subProp sid qid, name⟩ |>.push ⟨.subProp qid sid, name⟩
        else decls := decls.push { src := sid, dstIri := q, rel := .same, declBy := name }
      | _ => pure ()
    else if p == V.sameAs then
      if let .iri q := t.o then
        if !isOwn q then decls := decls.push { src := sid, dstIri := q, rel := .same, declBy := name }
    else if p == V.domain || p == V.range then
      let isDom := p == V.domain
      match t.o with
      | .iri c =>
        if trivial c || c.startsWith V.xsd || c == V.literal then pure ()
        else if isOwn c then
          let (g', cid) := idOf g c; g := g'
          rules := rules.push ⟨if isDom then .dom sid cid else .rng sid cid, name⟩
        else unread := unread.push s!"{localName s}: {if isDom then "domain" else "range"} in another ontology ({localName c})"
      | e =>
        match idx.get1 e (V.owl ++ "unionOf") with
        | some l =>
          let ms := (idx.list l).filterMap nodeIri?
          if ms.all isOwn && !ms.isEmpty then
            let mut ids : List Nat := []
            for m in ms do
              let (g', mid) := idOf g m; g := g'; ids := ids ++ [mid]
            rules := rules.push ⟨if isDom then .domAny sid ids else .rngAny sid ids, name⟩
          else unread := unread.push s!"{localName s}: {if isDom then "domain" else "range"} of several classes"
        | none => unread := unread.push s!"{localName s}: {if isDom then "domain" else "range"} expression"
    else if isSchemaNs p "domainIncludes" || isDcamNs p "domainIncludes" then
      if let .iri c := t.o then domInc := domInc.insert s ((domInc.getD s #[]).push c)
    else if isSchemaNs p "rangeIncludes" || isDcamNs p "rangeIncludes" then
      if let .iri c := t.o then rngInc := rngInc.insert s ((rngInc.getD s #[]).push c)
    else if p == V.type then
      match t.o with
      | .iri ty =>
        if ty == V.owl ++ "FunctionalProperty" then
          let doms := (idx.get t.s V.domain).filterMap nodeIri? |>.filter isOwn
          if doms.isEmpty then unread := unread.push s!"{localName s}: has at most one value"
          for d in doms do
            let (g', did) := idOf g d; g := g'; rules := rules.push ⟨.maxCard did sid 1, name⟩
        else if ty == V.owl ++ "InverseFunctionalProperty" then
          unread := unread.push s!"{localName s}: identifies its subject"
        else if ty == V.owl ++ "TransitiveProperty" then
          unread := unread.push s!"{localName s}: is transitive"
        else if ty == V.owl ++ "SymmetricProperty" then
          unread := unread.push s!"{localName s}: is symmetric"
        else if ty == V.owl ++ "IrreflexiveProperty" then
          rules := rules.push ⟨.irrefl sid, name⟩
        else pure ()
      | _ => pure ()
    else if p == V.owl ++ "intersectionOf" then
      -- `a owl:intersectionOf (...)`: `a` is exactly the things in all the parts
      let parts := idx.list t.o
      let named := parts.filterMap nodeIri? |>.filter fun c => !trivial c
      let restN := parts.filter fun n => (nodeIri? n).isNone
      let mut ids : List Nat := []
      let mut allOwn := true
      for c in named do
        if isOwn c then
          let (g', cid) := idOf g c; g := g'; ids := ids ++ [cid]
          rules := rules.push ⟨.sub sid cid, name⟩
        else
          allOwn := false
          unread := unread.push s!"{localName s}: part of a class of another ontology ({localName c})"
      for e in restN do
        let (g', rs, un) := superExpr g s sid e 0
        g := g'
        rules := rules ++ rs.map (⟨·, name⟩); unread := unread ++ un
      if restN.isEmpty && allOwn && !ids.isEmpty then rules := rules.push ⟨.inter sid ids, name⟩
      else if !parts.isEmpty then
        unread := unread.push s!"{localName s}: definition by conditions (only its 'is a' half was read)"
    else if p == V.owl ++ "inverseOf" then
      unread := unread.push s!"{localName s}: inverse of {localName (nodeText t.o)}"
    else if p == V.owl ++ "propertyChainAxiom" then
      unread := unread.push s!"{localName s}: property chain"
    else if p.startsWith V.owl && !owlAnnotations.contains p then
      -- an OWL axiom this reader has no rule for: listed, never dropped
      unread := unread.push s!"{localName s}: {localName p} {localName (nodeText t.o)}"
    else pure ()
  -- `domainIncludes`: one listed class is a plain domain, several mean "one of"
  for (s, cs) in domInc.toArray.qsort (fun a b => a.1 < b.1) do
    let (g1, sid) := idOf g s; g := g1
    let own := cs.filter isOwn
    if own.size < cs.size then
      unread := unread.push s!"{localName s}: domain includes classes of another ontology"
    if own.size == 1 then
      let (g', cid) := idOf g own[0]!; g := g'; rules := rules.push ⟨.dom sid cid, name⟩
    else if own.size > 1 && own.size == cs.size then
      let mut ids : List Nat := []
      for c in own.qsort (· < ·) do
        let (g', cid) := idOf g c; g := g'; ids := ids ++ [cid]
      rules := rules.push ⟨.domAny sid ids, name⟩
  for (s, cs) in rngInc.toArray.qsort (fun a b => a.1 < b.1) do
    let (g1, sid) := idOf g s; g := g1
    let own := cs.filter isOwn
    if own.size < cs.size then
      unread := unread.push s!"{localName s}: range includes classes of another ontology"
    if own.size == 1 then
      let (g', cid) := idOf g own[0]!; g := g'; rules := rules.push ⟨.rng sid cid, name⟩
    else if own.size > 1 && own.size == cs.size then
      let mut ids : List Nat := []
      for c in own.qsort (· < ·) do
        let (g', cid) := idOf g c; g := g'; ids := ids ++ [cid]
      rules := rules.push ⟨.rngAny sid ids, name⟩
  -- AllDisjointClasses
  for t in triples do
    if t.p == V.type && t.o == .iri (V.owl ++ "AllDisjointClasses") then
      match idx.get1 t.s (V.owl ++ "members") with
      | some l =>
        let ms := (idx.list l).filterMap nodeIri? |>.filter isOwn
        let msA := ms.toArray
        for i in [0:msA.size] do
          for j in [i+1:msA.size] do
            let (g', a) := idOf g msA[i]!; g := g'
            let (g'', b) := idOf g msA[j]!; g := g''
            rules := rules.push ⟨.disj a b, name⟩
      | none => pure ()
  -- a class that is one of several named classes is below every class they all share
  if !covers.isEmpty then
    let mut up : Std.HashMap Nat (Array Nat) := {}
    for r in rules do
      match r.rule with
      | .sub a b => up := up.insert a ((up.getD a #[]).push b)
      | _ => pure ()
    let ancestors (x : Nat) : Std.HashSet Nat := Id.run do
      let mut seen : Std.HashSet Nat := {}
      let mut todo := #[x]
      let mut k := 0
      while k < todo.size do
        let y := todo[k]!
        k := k + 1
        for z in up.getD y #[] do
          if !seen.contains z then
            seen := seen.insert z
            todo := todo.push z
      return seen
    for (c, ms) in covers do
      match ms with
      | [] => pure ()
      | m0 :: rest =>
        let common := (ancestors m0).toArray.filter fun a => a != c && rest.all fun m => (ancestors m).contains a
        for a in common.qsort (· < ·) do
          rules := rules.push ⟨.sub c a, name⟩
  -- enumeration members (schema.org) and other individuals: facts
  for (s, c) in indivs.qsort (fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 < b.2)) do
    let (g', ii) := g.indId ("iri:" ++ iriKey s); g := g'
    let (g'', cid) := idOf g c; g := g''
    rules := rules.push ⟨.isA ii cid, name⟩
  -- values of individuals: `x p y` and `x p "v"` with `p` a property defined here.
  -- An individual is a typed one above, or anything that is not a term of this
  -- ontology and has a value of such a property.
  let annotationProps : Std.HashSet String := triples.foldl (fun acc t =>
    match t.s, t.o with
    | .iri s, .iri o => if t.p == V.type && o == V.owl ++ "AnnotationProperty" then acc.insert s else acc
    | _, _ => acc) {}
  let valueProp (p : String) : Bool := props.contains p && !classes.contains p && !annotationProps.contains p
  let subjKey : Node → Option String
    | .iri x => if isOwn x then none else some x
    | .blank b => some ("_:" ++ b)
    | _ => none
  let mut valued : Std.HashSet String := indivs.foldl (fun acc (x, _) => acc.insert x) {}
  for t in triples do
    if valueProp t.p then
      if let some k := subjKey t.s then valued := valued.insert k
  let quiet (p : String) : Bool :=
    p == V.type || p == V.label || p == V.comment || p == V.rdfs ++ "seeAlso" ||
      p == V.rdfs ++ "isDefinedBy" || owlAnnotations.contains p || annotationProps.contains p
  let mut foreign : Std.HashMap String Nat := {}
  for t in triples do
    let some sk := subjKey t.s | continue
    if !valued.contains sk then continue
    if valueProp t.p then
      let (g1, ii) := g.indId ("iri:" ++ iriKey sk); g := g1
      let (g2, pid) := idOf g t.p; g := g2
      match t.o with
      | .lit v _ _ => rules := rules.push ⟨.attr pid ii v, name⟩
      | obj =>
        let ok := match obj with | .blank b => "_:" ++ b | other => nodeText other
        let (g3, jj) := g.indId ("iri:" ++ iriKey ok); g := g3
        rules := rules.push ⟨.edge pid ii jj, name⟩
    else if !quiet t.p then
      foreign := foreign.insert t.p (foreign.getD t.p 0 + 1)
  for (p, n) in foreign.toArray.qsort (fun a b => a.1 < b.1) do
    unread := unread.push s!"values of {localName p} on individuals ({n}): {localName p} is not a property of this ontology"
  -- dedup rules
  let mut seen : Std.HashSet Rule := {}
  let mut uniq : Array RuleRec := #[]
  for r in rules do
    if !seen.contains r.rule then
      seen := seen.insert r.rule
      uniq := uniq.push r
  o := { o with rules := uniq, unread := unread, decls := decls, punned := punned.qsort (· < ·) }
  return (g, o)

end MetaOntology
