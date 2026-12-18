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
def prefLabel := "http://www.w3.org/2004/02/skos/core#prefLabel"
def exactSynonym := "http://www.geneontology.org/formats/oboInOwl#hasExactSynonym"
def relatedSynonym := "http://www.geneontology.org/formats/oboInOwl#hasRelatedSynonym"
def altLabel := "http://www.w3.org/2004/02/skos/core#altLabel"
def comment := rdfs ++ "comment"
def equivalentClass := owl ++ "equivalentClass"
def equivalentProperty := owl ++ "equivalentProperty"
def disjointWith := owl ++ "disjointWith"
def sameAs := owl ++ "sameAs"
def differentFrom := owl ++ "differentFrom"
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

/-- The literal `true` of `owl:hasSelf`. `false` is not a self-restriction. -/
private def litBoolTrue : Node → Bool
  | .lit v _ _ => v == "true"
  | _ => false

/-- RDF 1.1 canonical literal key for `hasLit`, `hasLitRev`, and `attr`.
Simple string literals (`lang == ""` and `dt == ""` or `xsd:string`) keep their
lexical form for compatibility with `enum`/`defn` (escaping only the internal
separator 0x1F if present). Language-tagged literals (lowercased tag) and other
datatype literals use disjoint prefixes so they never collide with plain strings
or with each other. -/
def litKey (v dt lang : String) : String :=
  let sep := String.singleton (Char.ofNat 31)
  let esc (s : String) : String := s.replace sep (sep ++ "0")
  if lang != "" then
    sep ++ "@" ++ esc lang.toLower ++ sep ++ "1" ++ esc v
  else if dt == "" || dt == V.xsd ++ "string" then
    esc v
  else
    sep ++ "^" ++ esc dt ++ sep ++ "1" ++ esc v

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
      else if t.p == V.subPropertyOf || t.p == V.equivalentProperty || t.p == V.owl ++ "inverseOf" then
        usedP := usedP.insert s
        if let .iri o := t.o then usedP := usedP.insert o
      else if t.p == V.domain || t.p == V.range then
        usedP := usedP.insert s
        if let .iri o := t.o then if !skipC o then usedC := usedC.insert o
      else if t.p == V.owl ++ "propertyDisjointWith" then
        usedP := usedP.insert s
        if let .iri o := t.o then usedP := usedP.insert o
      else if t.p == V.owl ++ "propertyChainAxiom" then
        -- OWL makes the chain's super-property and its members properties
        usedP := usedP.insert s
        for m in idx.list t.o do
          if let .iri o := m then usedP := usedP.insert o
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
  -- the texts of `ps` on a class: a literal, or a node whose `rdfs:label` is
  -- one (OBO writes synonyms as nodes)
  let textsOf (c : String) (ps : List String) : Array String := Id.run do
    let mut out : Array String := #[]
    for p in ps do
      for n in idx.get (.iri c) p do
        match n with
        | .lit v _ _ => out := out.push v
        | other =>
          if p != V.label && p != V.prefLabel then
            for m in idx.get other V.label do
              if let .lit v _ _ := m then out := out.push v
    return out
  -- names a class goes by: `rdfs:label`, `skos:prefLabel` and exact synonyms;
  -- related synonyms and `skos:altLabel` are kept apart as synonym keys, never
  -- names; broad and narrow synonyms are not read
  let labelTexts (c : String) : Array String := textsOf c [V.label, V.prefLabel, V.exactSynonym]
  let synonymTexts (c : String) : Array String := textsOf c [V.relatedSynonym, V.altLabel]
  for c in sortedC do
    let (g', i) := g.termId c name
    g := g'
    let text := (idx.get (.iri c) V.label ++ idx.get (.iri c) V.comment).map nodeText
    let tx := takeS (" ".intercalate text) 400
    g := g.setTerm i fun t => { t with onto := name, kind := .cls, text := tx }
    let own := nameKey (g.term i).name
    let keys := (labelTexts c).foldl (fun (acc : Array String) l =>
      let k := nameKey l
      if k == "" || k == own || acc.contains k then acc else acc.push k) #[]
    if !keys.isEmpty then g := { g with labelKeys := g.labelKeys.insert i keys }
    let syn := (synonymTexts c).foldl (fun (acc : Array String) l =>
      let k := nameKey l
      if k == "" || k == own || keys.contains k || acc.contains k then acc else acc.push k) #[]
    if !syn.isEmpty then g := { g with synonymKeys := g.synonymKeys.insert i syn }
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
  let mut unread : Array String := #[]
  let mut decls : Array Decl := #[]
  let trivial (s : String) : Bool := s == V.thing || s == V.resource
  let idOf (g : Sig) (s : String) : Sig × Nat := g.termId s name
  -- Any IRI but `owl:Thing` names a term: one of this ontology, or an external
  -- term of another one (the same IRI is the same thing, as in OWL). Rules about
  -- external terms say only what this file says about them.
  let isTerm (s : String) : Bool := !trivial s
  -- A property expression: a property, or the inverse of one, which gets a new
  -- internal property tied to it both ways by `inv`. Returns the id, a canonical
  -- key, a display name and the rules that tie the internal name.
  let propOf (g : Sig) (n : Node) : Option (Sig × Nat × String × String × Array Rule) :=
    match n with
    | .iri p => if trivial p then none else
        let (g', pid) := idOf g p
        some (g', pid, iriKey p, localName p, #[])
    | other => match idx.get1 other (V.owl ++ "inverseOf") with
      | some (.iri q) =>
        let (g1, qid) := idOf g q
        let k := "_aux:inv:" ++ iriKey q
        let (g2, aid) := idOf g1 k
        some (g2, aid, k, "inverse of " ++ localName q, #[.inv aid qid])
      | _ => none
  -- Read an `owl:oneOf` list of individuals into canonical sorted `(indId, iriKey)` pairs.
  let readOneOfInds (g : Sig) (l : Node) : Option (Sig × List (Nat × String)) := Id.run do
    let isNil := match l with | .iri s => s == V.rdf ++ "nil" | _ => false
    if !isNil && (idx.get1 l (V.rdf ++ "first")).isNone then return none
    let ms := idx.list l
    let mut g := g
    let mut items : Array (Nat × String) := #[]
    for m in ms do
      match m with
      | .lit .. => return none
      | other =>
        let okKey := match other with | .blank b => "_:" ++ b | x => nodeText x
        let iKey := iriKey okKey
        let (g', iid) := g.indId ("iri:" ++ iKey); g := g'
        items := items.push (iid, iKey)
    let sorted := items.qsort (fun a b => a.2 < b.2)
    let mut uniq : Array (Nat × String) := #[]
    for it in sorted do
      if uniq.isEmpty || uniq.back!.2 != it.2 then uniq := uniq.push it
    return some (g, uniq.toList)
  -- Read an exact class expression (both forward and reverse directions),
  -- allocating canonical auxiliary class ids (not added to `o.terms`) so
  -- direct and converted readings produce identical rules.
  let rec readExpr (g : Sig) (e : Node) : Nat →
      Sig × Option (Nat × String) × Array Rule
    | 0 => (g, none, #[])
    | fuel + 1 =>
    match e with
    | .iri c =>
      if isTerm c then
        let (g', cid) := idOf g c
        (g', some (cid, "iri:" ++ iriKey c), #[])
      else (g, none, #[])
    | _ => Id.run do
      let mut g := g
      let types := (idx.get e V.type).filterMap nodeIri?
      if types.contains (V.owl ++ "Restriction") then
        match (idx.get1 e (V.owl ++ "onProperty")).bind (propOf g) with
        | some (g', pid, pKey, _, pAux) =>
          g := g'
          let num (k : String) : Option Nat := match idx.get1 e (V.owl ++ k) with
            | some (.lit v _ _) => v.toNat?
            | _ => none
          -- Qualified counts are exact only when the counted class is any class
          -- (then they are plain counts) or for "at least one" (then `someValuesFrom`).
          let qf := (idx.get1 e (V.owl ++ "onClass")) <|> (idx.get1 e (V.owl ++ "onDataRange"))
          let qAny := match qf with | none => true | some (.iri c) => trivial c | _ => false
          let minQ := num "minQualifiedCardinality"
          let maxQ := num "maxQualifiedCardinality"
          let exQ := num "qualifiedCardinality"
          if (exQ.isSome || maxQ.isSome) && !qAny then return (g, none, #[])
          if !qAny && minQ.isSome && minQ != some 1 then return (g, none, #[])
          let minN := (num "minCardinality") <|> (if qAny then minQ else none)
          let maxN := (num "maxCardinality") <|> (if qAny then maxQ else none)
          let exN := (num "cardinality") <|> exQ
          let someQ : Option Node := if !qAny && minQ == some 1 then qf else none
          let mut parts : Array (Nat × String) := #[]
          let mut aux : Array Rule := pAux
          let mut ok := true
          if let some n := exN then
            -- exactly `n`: at least `n` and at most `n`, each part tied both ways
            let k1 := s!"_aux:minCard:{pKey}:{n}"
            let (g', c1) := idOf g k1; g := g'
            let k2 := s!"_aux:maxCard:{pKey}:{n}"
            let (g', c2) := idOf g k2; g := g'
            let k := s!"_aux:card:{pKey}:{n}"
            let (g', cid) := idOf g k; g := g'
            aux := aux.push (.minCard c1 pid n) |>.push (.minCardRev c1 pid n)
              |>.push (.maxCard c2 pid n) |>.push (.maxCardRev c2 pid n)
              |>.push (.inter cid [c1, c2]) |>.push (.sub cid c1) |>.push (.sub cid c2)
            parts := parts.push (cid, k)
          if let some f := (idx.get1 e (V.owl ++ "someValuesFrom")) <|> someQ then
            match f with
            | .iri fc =>
              if fc == V.thing then
                let k := s!"_aux:minCard:{pKey}:1"
                let (g', cid) := idOf g k; g := g'
                aux := aux.push (.minCard cid pid 1) |>.push (.minCardRev cid pid 1)
                parts := parts.push (cid, k)
              else
                let (g', res, rs) := readExpr g f fuel; g := g'; aux := aux ++ rs
                match res with
                | some (fid, fKey) =>
                  let k := s!"_aux:some:{pKey}:{fKey}"
                  let (g', cid) := idOf g k; g := g'
                  aux := aux.push (.someVal cid pid fid) |>.push (.someValRev cid pid fid)
                  parts := parts.push (cid, k)
                | none => ok := false
            | _ =>
              let (g', res, rs) := readExpr g f fuel; g := g'; aux := aux ++ rs
              match res with
              | some (fid, fKey) =>
                let k := s!"_aux:some:{pKey}:{fKey}"
                let (g', cid) := idOf g k; g := g'
                aux := aux.push (.someVal cid pid fid) |>.push (.someValRev cid pid fid)
                parts := parts.push (cid, k)
              | none => ok := false
          if let some f := idx.get1 e (V.owl ++ "allValuesFrom") then
            match f with
            | .iri fc =>
              if fc == V.thing then pure ()
              else
                let (g', res, rs) := readExpr g f fuel; g := g'; aux := aux ++ rs
                match res with
                | some (fid, fKey) =>
                  let k := s!"_aux:all:{pKey}:{fKey}"
                  let (g', cid) := idOf g k; g := g'
                  aux := aux.push (.allVal cid pid fid) |>.push (.allValRev cid pid fid)
                  parts := parts.push (cid, k)
                | none => ok := false
            | _ =>
              let (g', res, rs) := readExpr g f fuel; g := g'; aux := aux ++ rs
              match res with
              | some (fid, fKey) =>
                let k := s!"_aux:all:{pKey}:{fKey}"
                let (g', cid) := idOf g k; g := g'
                aux := aux.push (.allVal cid pid fid) |>.push (.allValRev cid pid fid)
                parts := parts.push (cid, k)
              | none => ok := false
          if let some v := idx.get1 e (V.owl ++ "hasValue") then
            match v with
            | .lit litS dt lang =>
              let lv := litKey litS dt lang
              let k := s!"_aux:hasLit:{pKey}:{lv}"
              let (g', cid) := idOf g k; g := g'
              aux := aux.push (.hasLit cid pid lv) |>.push (.hasLitRev cid pid lv)
              parts := parts.push (cid, k)
            | other =>
              let okKey := match other with | .blank b => "_:" ++ b | x => nodeText x
              let iKey := iriKey okKey
              let (g', iid) := g.indId ("iri:" ++ iKey); g := g'
              let k := s!"_aux:hasVal:{pKey}:{iKey}"
              let (g', cid) := idOf g k; g := g'
              aux := aux.push (.hasVal cid pid iid) |>.push (.hasValRev cid pid iid)
              parts := parts.push (cid, k)
          if let some n := minN then
            let k := s!"_aux:minCard:{pKey}:{n}"
            let (g', cid) := idOf g k; g := g'
            aux := aux.push (.minCard cid pid n) |>.push (.minCardRev cid pid n)
            parts := parts.push (cid, k)
          if let some n := maxN then
            let k := s!"_aux:maxCard:{pKey}:{n}"
            let (g', cid) := idOf g k; g := g'
            aux := aux.push (.maxCard cid pid n) |>.push (.maxCardRev cid pid n)
            parts := parts.push (cid, k)
          if let some v := idx.get1 e (V.owl ++ "hasSelf") then
            if litBoolTrue v then
              let k := s!"_aux:self:{pKey}"
              let (g', cid) := idOf g k; g := g'
              aux := aux.push (.self cid pid) |>.push (.selfRev cid pid)
              parts := parts.push (cid, k)
            else ok := false
          if ok && parts.size == 1 then
            return (g, some parts[0]!, aux)
          else return (g, none, #[])
        | _ => return (g, none, #[])
      else if let some f := idx.get1 e (V.owl ++ "complementOf") then
        let (g', res, rs) := readExpr g f fuel; g := g'
        match res with
        | some (fid, fKey) =>
          let k := s!"_aux:comp:{fKey}"
          let (g', cid) := idOf g k; g := g'
          return (g, some (cid, k), rs.push (.comp cid fid))
        | none => return (g, none, #[])
      else if let some l := idx.get1 e (V.owl ++ "unionOf") then
        let ms := idx.list l
        if ms.isEmpty then return (g, none, #[])
        let mut items : Array (Nat × String) := #[]
        let mut aux : Array Rule := #[]
        for m in ms do
          let (g', res, rs) := readExpr g m fuel; g := g'
          match res with
          | some pair => items := items.push pair; aux := aux ++ rs
          | none => return (g, none, #[])
        let sorted := items.qsort (fun a b => a.2 < b.2)
        let ids := sorted.toList.map (·.1)
        let k := "_aux:union:" ++ ",".intercalate (sorted.toList.map (·.2))
        let (g', cid) := idOf g k; g := g'
        aux := aux.push (.union cid ids)
        for mid in ids do aux := aux.push (.sub mid cid)
        return (g, some (cid, k), aux)
      else if let some l := idx.get1 e (V.owl ++ "intersectionOf") then
        let ms := idx.list l
        let mut items : Array (Nat × String) := #[]
        let mut aux : Array Rule := #[]
        for m in ms do
          match m with
          | .iri c =>
            if trivial c then continue
            let (g', res, rs) := readExpr g m fuel; g := g'
            match res with
            | some pair => items := items.push pair; aux := aux ++ rs
            | none => return (g, none, #[])
          | _ =>
            let (g', res, rs) := readExpr g m fuel; g := g'
            match res with
            | some pair => items := items.push pair; aux := aux ++ rs
            | none => return (g, none, #[])
        if items.isEmpty then return (g, none, #[])
        let sorted := items.qsort (fun a b => a.2 < b.2)
        let ids := sorted.toList.map (·.1)
        let k := "_aux:inter:" ++ ",".intercalate (sorted.toList.map (·.2))
        let (g', cid) := idOf g k; g := g'
        aux := aux.push (.inter cid ids)
        for mid in ids do aux := aux.push (.sub cid mid)
        return (g, some (cid, k), aux)
      else if let some l := idx.get1 e (V.owl ++ "oneOf") then
        match readOneOfInds g l with
        | some (g', items) =>
          let ids := items.map (·.1)
          let k := "_aux:oneOf:" ++ ",".intercalate (items.map (·.2))
          let (g'', cid) := idOf g' k
          return (g'', some (cid, k), #[.oneOf cid ids])
        | none => return (g, none, #[])
      else return (g, none, #[])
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
          match (idx.get1 e (V.owl ++ "onProperty")).bind (propOf g) with
          | some (g', pid, _, p, pAux) =>
            g := g'
            rs := rs ++ pAux
            let num (k : String) : Option Nat := match idx.get1 e (V.owl ++ k) with
              | some (.lit v _ _) => v.toNat?
              | _ => none
            let mut done := false
            if let some f := idx.get1 e (V.owl ++ "someValuesFrom") then
              done := true
              match f with
              | .iri fc =>
                if trivial fc then rs := rs.push (.minCard aId pid 1)
                else
                  let (g', fid) := idOf g fc
                  g := g'
                  rs := rs.push (.someVal aId pid fid)
              | _ =>
                let (g', res, aux) := readExpr g f (6 - d); g := g'
                match res with
                | some (fid, _) =>
                  rs := (rs ++ aux).push (.someVal aId pid fid)
                | none =>
                  rs := rs.push (.minCard aId pid 1)
                  un := un.push s!"{localName a}: the class required for {localName p} values"
            if let some n := num "minCardinality" then rs := rs.push (.minCard aId pid n); done := true
            if let some n := num "cardinality" then
              rs := rs.push (.minCard aId pid n) |>.push (.maxCard aId pid n); done := true
            if let some n := num "maxCardinality" then rs := rs.push (.maxCard aId pid n); done := true
            -- qualified counts: the class of the counted values (`owl:Thing` when it is any)
            let qf := (idx.get1 e (V.owl ++ "onClass")) <|> (idx.get1 e (V.owl ++ "onDataRange"))
            let mut qAny := qf.isNone
            let mut qid : Option Nat := none
            if (num "minQualifiedCardinality").isSome || (num "qualifiedCardinality").isSome ||
                (num "maxQualifiedCardinality").isSome then
              match qf with
              | some (.iri fc) =>
                if trivial fc then qAny := true
                else
                  let (g', fid) := idOf g fc; g := g'; qid := some fid
              | some f =>
                let (g', res, aux) := readExpr g f (6 - d); g := g'
                if let some (fid, _) := res then
                  rs := rs ++ aux; qid := some fid
              | none => pure ()
            if let some n := num "minQualifiedCardinality" then
              done := true
              if n > 0 then rs := rs.push (.minCard aId pid n)
              if n == 0 || qAny then pure ()
              else if n == 1 && qid.isSome then rs := rs.push (.someVal aId pid qid.get!)
              else un := un.push s!"{localName a}: the class required for {localName p} values"
            if let some n := num "qualifiedCardinality" then
              done := true
              if qAny then rs := rs.push (.minCard aId pid n) |>.push (.maxCard aId pid n)
              else
                if n > 0 then rs := rs.push (.minCard aId pid n)
                if n == 1 && qid.isSome then rs := rs.push (.someVal aId pid qid.get!)
                un := un.push s!"{localName a}: at most {n} {localName p} values of one class"
            if let some n := num "maxQualifiedCardinality" then
              done := true
              if qAny then rs := rs.push (.maxCard aId pid n)
              else un := un.push s!"{localName a}: at most some {localName p} values of one class"
            if let some f := idx.get1 e (V.owl ++ "allValuesFrom") then
              done := true
              match f with
              | .iri fc =>
                if trivial fc then pure ()
                else
                  let (g', fid) := idOf g fc
                  g := g'
                  rs := rs.push (.allVal aId pid fid)
              | _ =>
                let (g', res, aux) := readExpr g f (6 - d); g := g'
                match res with
                | some (fid, _) =>
                  rs := (rs ++ aux).push (.allVal aId pid fid)
                | none => un := un.push s!"{localName a}: every {localName p} value is of one class"
            if let some v := idx.get1 e (V.owl ++ "hasValue") then
              done := true
              match v with
              | .lit litS dt lang => rs := rs.push (.hasLit aId pid (litKey litS dt lang))
              | other =>
                let okKey := match other with | .blank b => "_:" ++ b | x => nodeText x
                let (g', iid) := g.indId ("iri:" ++ iriKey okKey); g := g'
                rs := rs.push (.hasVal aId pid iid)
            if let some v := idx.get1 e (V.owl ++ "hasSelf") then
              if litBoolTrue v then
                done := true
                rs := rs.push (.self aId pid)
            if !done then un := un.push s!"{localName a}: restriction on {localName p}"
          | _ => un := un.push s!"{localName a}: restriction"
        else if let some l := idx.get1 e (V.owl ++ "intersectionOf") then
          for m in idx.list l do
            match m with
            | .iri c =>
              if trivial c then pure ()
              else
                let (g', cid) := idOf g c
                g := g'
                rs := rs.push (.sub aId cid)
            | other => stack := (other, d + 1) :: stack
        else if let some l := idx.get1 e (V.owl ++ "unionOf") then
          let ms := idx.list l
          let mut ids : Array (Nat × String) := #[]
          let mut aux : Array Rule := #[]
          let mut ok := !ms.isEmpty
          for m in ms do
            let (g', res, mrs) := readExpr g m (6 - d); g := g'
            match res with
            | some pair => ids := ids.push pair; aux := aux ++ mrs
            | none => ok := false
          if ok then
            let sorted := ids.qsort (fun x y => x.2 < y.2)
            rs := (rs ++ aux).push (.union aId (sorted.toList.map (·.1)))
          else un := un.push s!"{localName a}: is one of several classes"
        else if let some f := idx.get1 e (V.owl ++ "complementOf") then
          let (g', res, aux) := readExpr g f (6 - d); g := g'
          match res with
          | some (fid, _) => rs := (rs ++ aux).push (.disj aId fid)
          | none => un := un.push s!"{localName a}: is not of a class"
        else if let some l := idx.get1 e (V.owl ++ "oneOf") then
          match readOneOfInds g l with
          | some (g', items) =>
            let ids := items.map (·.1)
            let k := "_aux:oneOf:" ++ ",".intercalate (items.map (·.2))
            let (g'', cid) := idOf g' k; g := g''
            rs := rs.push (.oneOf cid ids) |>.push (.sub aId cid)
          | none => un := un.push s!"{localName a}: is one of listed things"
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
    if p == V.subClassOf then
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
        -- Try exact bidirectional reading first
        if let some l := idx.get1 e (V.owl ++ "unionOf") then
          let ms := idx.list l
          let mut items : Array (Nat × String) := #[]
          let mut aux : Array Rule := #[]
          let mut ok := !ms.isEmpty
          for m in ms do
            let (g', res, mrs) := readExpr g m 7; g := g'
            match res with
            | some pair => items := items.push pair; aux := aux ++ mrs
            | none => ok := false
          if ok then
            let sorted := items.qsort (fun a b => a.2 < b.2)
            let ids := sorted.toList.map (·.1)
            rules := rules ++ aux.map (⟨·, name⟩)
            rules := rules.push ⟨.union sid ids, name⟩
            for mid in ids do rules := rules.push ⟨.sub mid sid, name⟩
          else
            unread := unread.push s!"{localName s}: is exactly one of several classes"
        else if let some f := idx.get1 e (V.owl ++ "complementOf") then
          let (g', res, aux) := readExpr g f 7; g := g'
          match res with
          | some (fid, _) =>
            rules := rules ++ aux.map (⟨·, name⟩)
            rules := rules.push ⟨.comp sid fid, name⟩
          | none =>
            unread := unread.push s!"{localName s}: is not of a class"
        else if let some l := idx.get1 e (V.owl ++ "oneOf") then
          match readOneOfInds g l with
          | some (g', items) =>
            g := g'
            rules := rules.push ⟨.oneOf sid (items.map (·.1)), name⟩
          | none =>
            unread := unread.push s!"{localName s}: is one of listed things"
        else if let some l := idx.get1 e (V.owl ++ "intersectionOf") then
          let parts := idx.list l
          let mut items : Array (Nat × String) := #[]
          let mut aux : Array Rule := #[]
          let mut ok := true
          for m in parts do
            match m with
            | .iri c =>
              if trivial c then continue
              let (g', res, mrs) := readExpr g m 7; g := g'
              match res with
              | some pair => items := items.push pair; aux := aux ++ mrs
              | none => ok := false
            | _ =>
              let (g', res, mrs) := readExpr g m 7; g := g'
              match res with
              | some pair => items := items.push pair; aux := aux ++ mrs
              | none => ok := false
          if ok && !items.isEmpty then
            let sorted := items.qsort (fun a b => a.2 < b.2)
            let ids := sorted.toList.map (·.1)
            rules := rules ++ aux.map (⟨·, name⟩)
            for mid in ids do rules := rules.push ⟨.sub sid mid, name⟩
            rules := rules.push ⟨.inter sid ids, name⟩
          else
            let (g', rs, un) := superExpr g s sid e 0
            g := g'
            rules := rules ++ rs.map (⟨·, name⟩)
            unread := unread ++ un |>.push s!"{localName s}: definition by conditions (only its 'is a' half was read)"
        else
          let (g', res, aux) := readExpr g e 7; g := g'
          match res with
          | some (cid, _) =>
            rules := rules ++ aux.map (⟨·, name⟩)
            rules := rules.push ⟨.sub sid cid, name⟩ |>.push ⟨.sub cid sid, name⟩
          | none =>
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
      | e =>
        let (g', res, aux) := readExpr g e 7; g := g'
        match res with
        | some (cid, _) =>
          rules := rules ++ aux.map (⟨·, name⟩)
          rules := rules.push ⟨.disj sid cid, name⟩
        | none => unread := unread.push s!"{localName s}: disjoint with a class expression"
    else if p == V.subPropertyOf then
      match t.o with
      | .iri q =>
        if isOwn q then
          let (g', qid) := idOf g q; g := g'; rules := rules.push ⟨.subProp sid qid, name⟩
        else decls := decls.push { src := sid, dstIri := q, rel := .narrower, declBy := name }
      | e =>
        match idx.get1 e (V.owl ++ "inverseOf") with
        | some (.iri q) =>
          let k := "_aux:inv:" ++ iriKey q
          let (g', aid) := idOf g k; g := g'
          let (g', qid) := idOf g q; g := g'
          rules := rules.push ⟨.inv aid qid, name⟩ |>.push ⟨.subProp sid aid, name⟩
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
        else
          let (g', cid) := idOf g c; g := g'
          rules := rules.push ⟨if isDom then .dom sid cid else .rng sid cid, name⟩
      | e =>
        let lits : Option (List String) := match idx.get1 e (V.owl ++ "oneOf") with
          | some l =>
            let ms := idx.list l
            let ls := ms.filterMap fun (n : Node) => match n with
              | .lit v dt lang => some (litKey v dt lang)
              | _ => none
            if !ms.isEmpty && ls.length == ms.length then some ls else none
          | none => none
        match idx.get1 e (V.owl ++ "unionOf"), lits with
        | some l, _ =>
          let ms := idx.list l
          -- a union with `owl:Thing` in it is everything: no rule to state
          if ms.any (fun m => match m with | .iri c => trivial c | _ => false) then continue
          let mut items : Array (Nat × String) := #[]
          let mut aux : Array Rule := #[]
          let mut ok := !ms.isEmpty
          for m in ms do
            let (g', res, mrs) := readExpr g m 7; g := g'
            match res with
            | some pair => items := items.push pair; aux := aux ++ mrs
            | none => ok := false
          if ok then
            let ids := (items.qsort (fun x y => x.2 < y.2)).toList.map (·.1)
            rules := rules ++ aux.map (⟨·, name⟩)
            rules := rules.push ⟨if isDom then .domAny sid ids else .rngAny sid ids, name⟩
          else unread := unread.push s!"{localName s}: {if isDom then "domain" else "range"} of several classes"
        | none, some ls =>
          if isDom then unread := unread.push s!"{localName s}: domain expression"
          else rules := rules.push ⟨.enum sid ls, name⟩
        | none, none =>
          let (g', res, aux) := readExpr g e 7; g := g'
          match res with
          | some (cid, _) =>
            rules := rules ++ aux.map (⟨·, name⟩)
            rules := rules.push ⟨if isDom then .dom sid cid else .rng sid cid, name⟩
          | none => unread := unread.push s!"{localName s}: {if isDom then "domain" else "range"} expression"
    else if isSchemaNs p "domainIncludes" || isDcamNs p "domainIncludes" then
      if let .iri c := t.o then domInc := domInc.insert s ((domInc.getD s #[]).push c)
    else if isSchemaNs p "rangeIncludes" || isDcamNs p "rangeIncludes" then
      if let .iri c := t.o then rngInc := rngInc.insert s ((rngInc.getD s #[]).push c)
    else if p == V.type then
      match t.o with
      | .iri ty =>
        if ty == V.owl ++ "FunctionalProperty" then
          rules := rules.push ⟨.func sid, name⟩
        else if ty == V.owl ++ "InverseFunctionalProperty" then
          -- functional inverse: a new internal property tied to `s` both ways by `inv`
          let k := "_aux:inv:" ++ iriKey s
          let (g', aid) := idOf g k; g := g'
          rules := rules.push ⟨.inv aid sid, name⟩ |>.push ⟨.func aid, name⟩
        else if ty == V.owl ++ "TransitiveProperty" then
          rules := rules.push ⟨.trans sid, name⟩
        else if ty == V.owl ++ "SymmetricProperty" then
          rules := rules.push ⟨.symm sid, name⟩
        else if ty == V.owl ++ "IrreflexiveProperty" then
          rules := rules.push ⟨.irrefl sid, name⟩
        else if ty == V.owl ++ "AsymmetricProperty" then
          -- asymmetric: no pair holds both ways, i.e. `s` shares no pair with its
          -- inverse (an internal property tied to `s` by `inv`), as the
          -- property_graph and LinkML readers read it; irreflexive follows
          let k := "_aux:inv:" ++ iriKey s
          let (g', aid) := idOf g k; g := g'
          rules := rules.push ⟨.irrefl sid, name⟩ |>.push ⟨.inv aid sid, name⟩ |>.push ⟨.disjProp sid aid, name⟩
        else if ty == V.owl ++ "ReflexiveProperty" then
          rules := rules.push ⟨.refl sid, name⟩
        else pure ()
      | _ => pure ()
    else if p == V.owl ++ "intersectionOf" then
      -- `a owl:intersectionOf (...)`: `a` is exactly the things in all the parts
      let parts := idx.list t.o
      let mut items : Array (Nat × String) := #[]
      let mut aux : Array Rule := #[]
      let mut ok := true
      for m in parts do
        match m with
        | .iri c =>
          if trivial c then continue
          let (g', res, mrs) := readExpr g m 7; g := g'
          match res with
          | some pair => items := items.push pair; aux := aux ++ mrs
          | none => ok := false
        | _ =>
          let (g', res, mrs) := readExpr g m 7; g := g'
          match res with
          | some pair => items := items.push pair; aux := aux ++ mrs
          | none => ok := false
      if ok && !items.isEmpty then
        let sorted := items.qsort (fun a b => a.2 < b.2)
        let ids := sorted.toList.map (·.1)
        rules := rules ++ aux.map (⟨·, name⟩)
        for mid in ids do rules := rules.push ⟨.sub sid mid, name⟩
        rules := rules.push ⟨.inter sid ids, name⟩
      else
        let named := parts.filterMap nodeIri? |>.filter fun c => !trivial c
        let restN := parts.filter fun n => (nodeIri? n).isNone
        for c in named do
          if isOwn c then
            let (g', cid) := idOf g c; g := g'
            rules := rules.push ⟨.sub sid cid, name⟩
          else
            unread := unread.push s!"{localName s}: part of a class of another ontology ({localName c})"
        for e in restN do
          let (g', rs, un) := superExpr g s sid e 0
          g := g'
          rules := rules ++ rs.map (⟨·, name⟩); unread := unread ++ un
        if !parts.isEmpty then
          unread := unread.push s!"{localName s}: definition by conditions (only its 'is a' half was read)"
    else if p == V.owl ++ "unionOf" then
      let ms := idx.list t.o
      let mut items : Array (Nat × String) := #[]
      let mut aux : Array Rule := #[]
      let mut ok := !ms.isEmpty
      for m in ms do
        let (g', res, mrs) := readExpr g m 7; g := g'
        match res with
        | some pair => items := items.push pair; aux := aux ++ mrs
        | none => ok := false
      if ok then
        let sorted := items.qsort (fun a b => a.2 < b.2)
        let ids := sorted.toList.map (·.1)
        rules := rules ++ aux.map (⟨·, name⟩)
        rules := rules.push ⟨.union sid ids, name⟩
        for mid in ids do rules := rules.push ⟨.sub mid sid, name⟩
      else
        unread := unread.push s!"{localName s}: is exactly one of several classes"
    else if p == V.owl ++ "complementOf" then
      let (g', res, aux) := readExpr g t.o 7; g := g'
      match res with
      | some (fid, _) =>
        rules := rules ++ aux.map (⟨·, name⟩)
        rules := rules.push ⟨.comp sid fid, name⟩
      | none =>
        unread := unread.push s!"{localName s}: is not of a class"
    else if p == V.owl ++ "oneOf" then
      match readOneOfInds g t.o with
      | some (g', items) =>
        g := g'
        rules := rules.push ⟨.oneOf sid (items.map (·.1)), name⟩
      | none =>
        unread := unread.push s!"{localName s}: is one of listed things"
    else if p == V.owl ++ "inverseOf" then
      match propOf g t.o with
      | some (g', qid, _, _, aux) =>
        g := g'
        rules := rules ++ aux.map (⟨·, name⟩); rules := rules.push ⟨.inv sid qid, name⟩
      | none => unread := unread.push s!"{localName s}: inverse of {localName (nodeText t.o)}"
    else if p == V.owl ++ "hasKey" then
      match idx.list t.o with
      | [.iri prop] =>
        if isTerm prop then
          let (g', pid) := idOf g prop; g := g'
          rules := rules.push ⟨.key sid pid, name⟩
        else
          unread := unread.push s!"{localName s}: {localName p} {localName (nodeText t.o)}"
      | _ =>
        unread := unread.push s!"{localName s}: {localName p} {localName (nodeText t.o)}"
    else if p == V.owl ++ "propertyChainAxiom" then
      -- `p1 ∘ … ∘ pn ⊑ s`: from the right, each suffix of two or more below the
      -- whole chain gets a new internal property (`p(n-1) ∘ pn ⊑ c(n-1)`, …,
      -- `p1 ∘ c2 ⊑ s`), which any model extends to by reading `ck` as that
      -- suffix; a value's own required values then carry the chain inward
      let ms := idx.list t.o
      let mut ps : Array (Nat × String) := #[]
      let mut aux : Array Rule := #[]
      let mut ok := !ms.isEmpty
      for m in ms do
        match propOf g m with
        | some (g', pid, k, _, rs) => g := g'; ps := ps.push (pid, k); aux := aux ++ rs
        | none => ok := false
      if !ok then unread := unread.push s!"{localName s}: property chain"
      else if ps.size == 1 then
        rules := rules ++ aux.map (⟨·, name⟩); rules := rules.push ⟨.subProp ps[0]!.1 sid, name⟩
      else
        let mut cur := ps[ps.size - 1]!
        for i' in [0:ps.size - 1] do
          let i := ps.size - 2 - i'
          let pre := ps[i]!
          if i == 0 then
            aux := aux.push (.chain pre.1 cur.1 sid)
          else
            let k := "_aux:chain:" ++ pre.2 ++ "/" ++ cur.2
            let (g', cid) := idOf g k; g := g'
            aux := aux.push (.chain pre.1 cur.1 cid)
            cur := (cid, k)
        rules := rules ++ aux.map (⟨·, name⟩)
    else if p == V.owl ++ "propertyDisjointWith" then
      match propOf g t.o with
      | some (g', qid, _, _, aux) =>
        g := g'
        rules := rules ++ aux.map (⟨·, name⟩); rules := rules.push ⟨.disjProp sid qid, name⟩
      | none => unread := unread.push s!"{localName s}: {localName p} {localName (nodeText t.o)}"
    else if p == V.owl ++ "disjointUnionOf" then
      -- `s` is the union of the listed classes, which do not overlap
      let ms := idx.list t.o
      let mut items : Array (Nat × String) := #[]
      let mut aux : Array Rule := #[]
      let mut ok := !ms.isEmpty
      for m in ms do
        let (g', res, mrs) := readExpr g m 7; g := g'
        match res with
        | some pair => items := items.push pair; aux := aux ++ mrs
        | none => ok := false
      if ok then
        let ids := (items.qsort (fun x y => x.2 < y.2)).toList.map (·.1)
        rules := rules ++ aux.map (⟨·, name⟩); rules := rules.push ⟨.union sid ids, name⟩
        for mid in ids do rules := rules.push ⟨.sub mid sid, name⟩
        let idsA := ids.toArray
        for i in [0:idsA.size] do
          for j in [i+1:idsA.size] do
            rules := rules.push ⟨.disj idsA[i]! idsA[j]!, name⟩
      else unread := unread.push s!"{localName s}: is exactly one of several classes"
    else if p == V.owl ++ "onDatatype" then
      -- a datatype restricted by facets lies inside its base datatype; the facets
      -- themselves (`owl:withRestrictions`) stay unread
      match t.o with
      | .iri b =>
        if !trivial b then
          let (g', bid) := idOf g b; g := g'
          rules := rules.push ⟨.sub sid bid, name⟩
      | _ => unread := unread.push s!"{localName s}: {localName p} {localName (nodeText t.o)}"
    else if p == V.owl ++ "withRestrictions" then
      unread := unread.push s!"{localName s}: datatype facets (only its base datatype was read)"
    else if p == V.differentFrom then
      pure ()
    else if p.startsWith V.owl && !owlAnnotations.contains p then
      -- an OWL axiom this reader has no rule for: listed, never dropped
      unread := unread.push s!"{localName s}: {localName p} {localName (nodeText t.o)}"
    else pure ()
  -- `domainIncludes`: one listed class is a plain domain, several mean "one of"
  for (s, cs) in domInc.toArray.qsort (fun a b => a.1 < b.1) do
    let (g1, sid) := idOf g s; g := g1
    let own := cs.filter isTerm
    if own.size == 1 then
      let (g', cid) := idOf g own[0]!; g := g'; rules := rules.push ⟨.dom sid cid, name⟩
    else if own.size > 1 && own.size == cs.size then
      let mut ids : List Nat := []
      for c in own.qsort (· < ·) do
        let (g', cid) := idOf g c; g := g'; ids := ids ++ [cid]
      rules := rules.push ⟨.domAny sid ids, name⟩
  for (s, cs) in rngInc.toArray.qsort (fun a b => a.1 < b.1) do
    let (g1, sid) := idOf g s; g := g1
    let own := cs.filter isTerm
    if own.size == 1 then
      let (g', cid) := idOf g own[0]!; g := g'; rules := rules.push ⟨.rng sid cid, name⟩
    else if own.size > 1 && own.size == cs.size then
      let mut ids : List Nat := []
      for c in own.qsort (· < ·) do
        let (g', cid) := idOf g c; g := g'; ids := ids ++ [cid]
      rules := rules.push ⟨.rngAny sid ids, name⟩
  -- AllDisjointProperties
  for t in triples do
    if t.p == V.type && t.o == .iri (V.owl ++ "AllDisjointProperties") then
      match idx.get1 t.s (V.owl ++ "members") with
      | some l =>
        let ms := idx.list l
        let mut ps : Array Nat := #[]
        let mut ok := true
        for m in ms do
          match propOf g m with
          | some (g', pid, _, _, aux) => g := g'; ps := ps.push pid; rules := rules ++ aux.map (⟨·, name⟩)
          | none => ok := false
        if ok then
          for i in [0:ps.size] do
            for j in [i+1:ps.size] do
              rules := rules.push ⟨.disjProp ps[i]! ps[j]!, name⟩
        else unread := unread.push "properties that pairwise do not overlap"
      | none => pure ()
  -- AllDisjointClasses
  for t in triples do
    if t.p == V.type && t.o == .iri (V.owl ++ "AllDisjointClasses") then
      match idx.get1 t.s (V.owl ++ "members") with
      | some l =>
        let ms := (idx.list l).filterMap nodeIri? |>.filter isTerm
        let msA := ms.toArray
        for i in [0:msA.size] do
          for j in [i+1:msA.size] do
            let (g', a) := idOf g msA[i]!; g := g'
            let (g'', b) := idOf g msA[j]!; g := g''
            rules := rules.push ⟨.disj a b, name⟩
      | none => pure ()
  -- AllDifferent
  for t in triples do
    if t.p == V.type && t.o == .iri (V.owl ++ "AllDifferent") then
      let listOpt := idx.get1 t.s (V.owl ++ "distinctMembers") <|> idx.get1 t.s (V.owl ++ "members")
      match listOpt with
      | some l =>
        let ms := (idx.list l).filterMap fun n => match n with
          | .iri x => some x
          | .blank b => some ("_:" ++ b)
          | _ => none
        let msA := ms.toArray
        for i in [0:msA.size] do
          for j in [i+1:msA.size] do
            let (g', a) := g.indId ("iri:" ++ iriKey msA[i]!); g := g'
            let (g'', b) := g.indId ("iri:" ++ iriKey msA[j]!); g := g''
            rules := rules.push ⟨.diffInd a b, name⟩
      | none => pure ()
  -- owl:differentFrom
  for t in triples do
    if t.p == V.differentFrom then
      let sk? := match t.s with | .iri x => some x | .blank b => some ("_:" ++ b) | _ => none
      let ok? := match t.o with | .iri x => some x | .blank b => some ("_:" ++ b) | _ => none
      match sk?, ok? with
      | some sk, some ok =>
        let (g', a) := g.indId ("iri:" ++ iriKey sk); g := g'
        let (g'', b) := g.indId ("iri:" ++ iriKey ok); g := g''
        rules := rules.push ⟨.diffInd a b, name⟩
      | _, _ => pure ()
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
      p == V.rdfs ++ "isDefinedBy" || p == V.differentFrom ||
      p == V.owl ++ "distinctMembers" || p == V.owl ++ "members" ||
      owlAnnotations.contains p || annotationProps.contains p
  let mut foreign : Std.HashMap String Nat := {}
  for t in triples do
    let some sk := subjKey t.s | continue
    if !valued.contains sk then continue
    if valueProp t.p then
      let (g1, ii) := g.indId ("iri:" ++ iriKey sk); g := g1
      let (g2, pid) := idOf g t.p; g := g2
      match t.o with
      | .lit v dt lang => rules := rules.push ⟨.attr pid ii (litKey v dt lang), name⟩
      | obj =>
        let ok := match obj with | .blank b => "_:" ++ b | other => nodeText other
        let (g3, jj) := g.indId ("iri:" ++ iriKey ok); g := g3
        rules := rules.push ⟨.edge pid ii jj, name⟩
    else if quiet t.p then pure ()
    else if t.p.startsWith V.owl || t.p.startsWith V.rdf || t.p.startsWith V.rdfs then
      -- `owl:sameAs` and other vocabulary statements about an individual: no rule
      foreign := foreign.insert t.p (foreign.getD t.p 0 + 1)
    else
      -- a value of an external property: a fact about the individual, nothing more
      let (g1, ii) := g.indId ("iri:" ++ iriKey sk); g := g1
      let (g2, pid) := idOf g t.p; g := g2
      match t.o with
      | .lit v dt lang => rules := rules.push ⟨.attr pid ii (litKey v dt lang), name⟩
      | obj =>
        let ok := match obj with | .blank b => "_:" ++ b | other => nodeText other
        let (g3, jj) := g.indId ("iri:" ++ iriKey ok); g := g3
        rules := rules.push ⟨.edge pid ii jj, name⟩
  for (p, n) in foreign.toArray.qsort (fun a b => a.1 < b.1) do
    unread := unread.push s!"values of {localName p} on individuals ({n}): no rule of this tool states it"
  -- dedup rules
  let mut seen : Std.HashSet Rule := {}
  let mut uniq : Array RuleRec := #[]
  for r in rules do
    if !seen.contains r.rule then
      seen := seen.insert r.rule
      uniq := uniq.push r
  -- Retain only assertions in the local vocabulary. In particular, preserve
  -- anonymous ends so the query command can reject an unkeyed observation.
  let observedRdf := triples.filter fun t =>
    if t.p == V.type then
      match t.o with | .iri c => classes.contains c | _ => false
    else valueProp t.p
  o := { o with observedRdf, rules := uniq, unread := unread, decls := decls, punned := punned.qsort (· < ·) }
  return (g, o)

end MetaOntology
