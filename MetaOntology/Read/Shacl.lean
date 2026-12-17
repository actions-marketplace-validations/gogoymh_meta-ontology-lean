import MetaOntology.Read.PropertyGraph

/-!
# SHACL shapes and Ontology Anything constraints, for the closed-world check

SHACL Core shapes are found by their content among the triples of an
ontology's RDF files (Turtle, RDF/XML, N-Triples, JSON-LD): the subjects of
`sh:targetClass`, `sh:targetNode`, `sh:targetSubjectsOf` and
`sh:targetObjectsOf`, the shapes that are also an `rdfs:Class` (implicit class
target), and every shape they reach through `sh:property`, `sh:node`,
`sh:not`, `sh:and` and `sh:or`. A shape nothing targets and nothing reaches
cannot judge any data and is left to the RDF reader as it is.

Read: `sh:path` (a property, a list as a sequence, `sh:inversePath`,
`sh:alternativePath`, `sh:zeroOrMorePath`, `sh:oneOrMorePath`,
`sh:zeroOrOnePath`, nested), `sh:minCount`, `sh:maxCount`, `sh:class`,
`sh:datatype`, `sh:in`, `sh:hasValue`, `sh:nodeKind`, `sh:node`, `sh:not`,
`sh:and`, `sh:or`, `sh:xone`, `sh:qualifiedValueShape` with
`sh:qualifiedMinCount`, `sh:qualifiedMaxCount` and
`sh:qualifiedValueShapesDisjoint` (sibling shapes: the qualified value shapes
of the other property shapes of every parent), `sh:minLength`,
`sh:maxLength`, `sh:pattern` with `sh:flags` (`MetaOntology.Logic.Regex`),
`sh:languageIn`, `sh:uniqueLang`, `sh:equals`, `sh:disjoint`, `sh:lessThan`,
`sh:lessThanOrEquals`, `sh:closed` with `sh:ignoredProperties`,
`sh:minInclusive`, `sh:maxInclusive`, `sh:minExclusive`, `sh:maxExclusive`
(on any value: SPARQL's order decides), and `sh:deactivated`. Messages,
names, severities and other annotations judge nothing. Anything else
(`sh:sparql`, a pattern whose syntax is not read, a path that is not a path,
...) goes to `unread` by name and count, never dropped: a property shape whose
path cannot be read is not checked, and says so.

The shapes' own triples are taken out of what the RDF reader sees, so a shape
never becomes an individual; the classes they target and the properties they
constrain are declared to it instead. For the mapping checks, `sh:minCount`
on a targeted class becomes a `minCard` rule marked as a constraint, as JSON
Schema `required` and SQL `NOT NULL` do: it says a value exists, which no
finite set of cases contradicts and which adds no class or value to a case.
`sh:maxCount` and the value constraints (`sh:class`, `sh:datatype`, `sh:in`,
...) become no rule at all: read as axioms, `sh:class D` would make every
value a `D` and a `maxCard` would turn a case with two values into a
contradiction of the whole ontology. Only the closed-world check judges them.
-/

namespace MetaOntology

open Lean

namespace SH
def ns := "http://www.w3.org/ns/shacl#"
def p (l : String) : String := ns ++ l
end SH

/-- An RDF term as the closed-world check sees it: a literal always carries
its datatype. -/
def cwVal : Node → CW.Val
  | .iri s => .iri s
  | .blank s => .blank s
  | .lit v dt lang =>
    .lit v (if lang != "" then CW.langString else if dt == "" then CW.xsdNs ++ "string" else dt) lang

/-- A node as the report shows it: an IRI, `_:label`, or a literal in quotes. -/
def cwText : CW.Val → String
  | .iri s => s
  | .blank s => "_:" ++ s
  | .lit v dt lang =>
    if lang != "" then s!"\"{v}\"@{lang}"
    else if dt == CW.xsdNs ++ "string" then s!"\"{v}\""
    else s!"\"{v}\"^^<{dt}>"

/-- A path in SPARQL's property path syntax. -/
def pathText : CW.Path → String
  | .fwd p => p
  | .inv (.fwd p) => "^" ++ p
  | .inv q => s!"^({pathText q})"
  | .seq a b => s!"{pathText a}/{pathText b}"
  | .alt a b => s!"({pathText a}|{pathText b})"
  | .zeroOrMore q => s!"({pathText q})*"
  | .oneOrMore q => s!"({pathText q})+"
  | .zeroOrOne q => s!"({pathText q})?"

def cwPathText : Option CW.Path → String
  | none => ""
  | some q => pathText q

/-- What the SHACL part of an ontology's triples gave. -/
structure ShaclRead where
  cw : Option CwInput := none
  /-- the triples left for the RDF reader: the shapes' own taken out, the
  classes and properties they name declared -/
  rest : Array Triple
  unread : Array String := #[]
  /-- `(class, property, minCount, maxCount)` of property shapes on a targeted
  class, for the mapping checks (`maxCount` is left to the closed-world check) -/
  cards : Array (String × String × Option Nat × Option Nat) := #[]

/-- The literal `true`: SHACL switches a parameter on with `true` only
(`"1"^^xsd:boolean` leaves it off, as the W3C tests say). -/
private def isTrue : Node → Bool
  | .lit v _ _ => v == "true"
  | _ => false

private def natOf : Node → Option Nat
  | .lit v _ _ => v.toNat?
  | _ => none

/-- Items of an RDF list and its cells. -/
private def listOf (out : Std.HashMap Node (Array (String × Node))) (n : Node) : List Node × List Node := Id.run do
  let mut items : Array Node := #[]
  let mut cells : Array Node := #[]
  let mut cur := n
  let mut fuel := 100000
  while fuel > 0 do
    fuel := fuel - 1
    if cur == .iri (V.rdf ++ "nil") then break
    let es := out.getD cur #[]
    match es.find? (·.1 == V.rdf ++ "first") with
    | none => break
    | some (_, f) =>
      items := items.push f
      cells := cells.push cur
      match es.find? (·.1 == V.rdf ++ "rest") with
      | some (_, r) => cur := r
      | none => break
  return (items.toList, cells.toList)

/-- Predicates of a shape that judge nothing, or that the reader takes in
with another one (`sh:flags` with `sh:pattern`, the qualified counts with
`sh:qualifiedValueShape`; without it they judge nothing). -/
private def shapeQuiet : List String :=
  ["targetClass", "targetNode", "targetSubjectsOf", "targetObjectsOf", "path", "property",
   "deactivated", "name", "description", "message", "severity", "order", "group", "defaultValue",
   "ignoredProperties", "flags", "qualifiedMinCount", "qualifiedMaxCount",
   "qualifiedValueShapesDisjoint"].map SH.p

/-- `[a, b, c]` joined as `mk a (mk b c)`. -/
private def foldPaths (mk : CW.Path → CW.Path → CW.Path) : List CW.Path → Option CW.Path
  | [] => none
  | [q] => some q
  | q :: qs => (foldPaths mk qs).map (mk q)

/-- The path a `sh:path` value stands for, and the blank nodes and list cells
that spell it. An IRI is a property; a list is a sequence (a list node is read
as a list whatever else it carries, as the W3C tests expect); a blank node
with exactly one of `sh:inversePath`, `sh:alternativePath`,
`sh:zeroOrMorePath`, `sh:oneOrMorePath`, `sh:zeroOrOnePath` is that path.
Anything else is not a path. -/
private def readPath (out : Std.HashMap Node (Array (String × Node))) : Nat → Node → Option (CW.Path × List Node)
  | 0, _ => none
  | _, .iri p => some (.fwd p, [])
  | _, .lit .. => none
  | n + 1, b@(.blank _) => do
    let es := out.getD b #[]
    if es.any (·.1 == V.rdf ++ "first") then
      let (items, cells) := listOf out b
      let parts ← items.mapM (readPath out n)
      let q ← foldPaths .seq (parts.map (·.1))
      pure (q, cells ++ parts.flatMap (·.2))
    else
      let kinds := ["inversePath", "alternativePath", "zeroOrMorePath", "oneOrMorePath", "zeroOrOnePath"].map SH.p
      match (es.filter fun e => kinds.contains e.1).toList with
      | [(k, o)] =>
        if k == SH.p "alternativePath" then
          let (items, cells) := listOf out o
          let parts ← items.mapM (readPath out n)
          let q ← foldPaths .alt (parts.map (·.1))
          pure (q, b :: cells ++ parts.flatMap (·.2))
        else
          let (q, sub) ← readPath out n o
          let q' : CW.Path :=
            if k == SH.p "inversePath" then .inv q
            else if k == SH.p "zeroOrMorePath" then .zeroOrMore q
            else if k == SH.p "oneOrMorePath" then .oneOrMore q
            else .zeroOrOne q
          pure (q', b :: sub)
      | _ => none

/-- Read the SHACL shapes in an ontology's triples. `fileOf` gives the file a
subject is stated in. -/
def readShacl (triples : Array Triple) (fileOf : Std.HashMap Node String) : ShaclRead := Id.run do
  let shType := [SH.p "NodeShape", SH.p "PropertyShape"]
  if !triples.any (fun t => t.p.startsWith SH.ns) then return { rest := triples }
  let mut out : Std.HashMap Node (Array (String × Node)) := {}
  for t in triples do
    out := out.insert t.s ((out.getD t.s #[]).push (t.p, t.o))
  let get (n : Node) (p : String) : List Node := ((out.getD n #[]).filter (·.1 == p)).toList.map (·.2)
  let hasType (n : Node) (c : String) : Bool := (get n V.type).contains (.iri c)
  -- roots: targeted shapes and implicit class targets
  let targetPs := ["targetClass", "targetNode", "targetSubjectsOf", "targetObjectsOf"].map SH.p
  let mut roots : Array Node := #[]
  let mut seenR : Std.HashSet Node := {}
  for t in triples do
    let implicit := t.p == V.type && t.o == .iri (V.rdfs ++ "Class") && shType.any (hasType t.s)
    let implicit2 := t.p == V.type && shType.any (fun c => t.o == .iri c) && hasType t.s (V.rdfs ++ "Class")
    if (targetPs.contains t.p || implicit || implicit2) && !seenR.contains t.s then
      seenR := seenR.insert t.s
      roots := roots.push t.s
  if roots.isEmpty then return { rest := triples }
  -- the shapes that hold each property shape (`sh:property`), for sibling qualified shapes
  let mut propParents : Std.HashMap Node (Array Node) := {}
  for t in triples do
    if t.p == SH.p "property" then propParents := propParents.insert t.o ((propParents.getD t.o #[]).push t.s)
  -- every shape the roots reach, with the shape that first reached it
  let mut order : Array Node := #[]
  let mut idx : Std.HashMap Node Nat := {}
  let mut parent : Std.HashMap Node Node := {}
  let mut cells : Std.HashSet Node := {}
  let mut queue := roots
  let mut k := 0
  while k < queue.size do
    let s := queue[k]!
    k := k + 1
    if idx.contains s then continue
    idx := idx.insert s order.size
    order := order.push s
    let mut next : Array Node := #[]
    for p in [SH.p "property", SH.p "node", SH.p "not", SH.p "qualifiedValueShape"] do
      next := next ++ (get s p).toArray
    for p in [SH.p "and", SH.p "or", SH.p "xone"] do
      for l in get s p do
        let (items, cs) := listOf out l
        next := next ++ items.toArray
        for c in cs do cells := cells.insert c
    for n in next do
      if !idx.contains n then
        if !parent.contains n then parent := parent.insert n s
        queue := queue.push n
  -- read each shape
  let mut shapes : Array CW.Shape := #[]
  let mut srcs : Array String := #[]
  let mut files : Array String := #[]
  let mut unread : Std.HashMap String Nat := {}
  let mut structure_ : Std.HashSet Node := {}
  let mut declCls : Std.HashSet String := {}
  let mut declProp : Std.HashMap String String := {}
  let note (m : Std.HashMap String Nat) (key : String) : Std.HashMap String Nat := m.insert key (m.getD key 0 + 1)
  let label (n : Node) : String := match n with
    | .iri s => s
    | other => nodeText other
  for s in order do
    let es := out.getD s #[]
    let mut sh : CW.Shape := {}
    let mut skip := false
    -- path
    match get s (SH.p "path") with
    | [] => pure ()
    | [pn] =>
      match readPath out 64 pn with
      | some (q, parts) =>
        sh := { sh with path := some q }
        for b in parts do structure_ := structure_.insert b
      | none =>
        unread := note unread "sh:path (not a path)"; skip := true
        if let .blank _ := pn then structure_ := structure_.insert pn
    | _ => unread := note unread "sh:path (more than one)"; skip := true
    for (p, o) in es do
      if !p.startsWith SH.ns then continue
      if shapeQuiet.contains p then continue
      let l := (p.drop SH.ns.length).toString
      let comp? : Option (List CW.Comp) := match l with
        | "minCount" => (natOf o).map fun n => [.minCount n]
        | "maxCount" => (natOf o).map fun n => [.maxCount n]
        | "class" => some [.each (.cls (cwVal o))]
        | "datatype" => match o with | .iri d => some [.each (.datatype d)] | _ => none
        | "hasValue" => some [.hasValue (cwVal o)]
        | "nodeKind" =>
          let k? : Option CW.NodeKind := match o with
            | .iri x =>
              if x == SH.p "IRI" then some .iri else if x == SH.p "BlankNode" then some .blank
              else if x == SH.p "Literal" then some .lit else if x == SH.p "BlankNodeOrIRI" then some .blankOrIri
              else if x == SH.p "BlankNodeOrLiteral" then some .blankOrLit
              else if x == SH.p "IRIOrLiteral" then some .iriOrLit else none
            | _ => none
          k?.map fun k => [.each (.nodeKind k)]
        | "node" => (idx.get? o).map fun j => [.node j]
        | "not" => (idx.get? o).map fun j => [.not_ j]
        | "and" | "or" | "xone" =>
          let items := (listOf out o).1
          let js := items.filterMap idx.get?
          if js.length != items.length then none
          else some [if l == "and" then .and_ js else if l == "or" then .or_ js else .xone js]
        | "in" => some [.each (.inList ((listOf out o).1.map cwVal))]
        | "languageIn" =>
          let items := (listOf out o).1
          let ls := items.filterMap fun x => match x with | .lit v _ _ => some v | _ => none
          if ls.length != items.length then none else some [.each (.languageIn ls)]
        | "minLength" => (natOf o).map fun n => [.each (.minLength n)]
        | "maxLength" => (natOf o).map fun n => [.each (.maxLength n)]
        | "uniqueLang" => some (if isTrue o then [.uniqueLang] else [])
        | "equals" => match o with | .iri q => some [.equals q] | _ => none
        | "disjoint" => match o with | .iri q => some [.disjoint q] | _ => none
        | "closed" =>
          if !isTrue o then some [] else
          let ignored := (get s (SH.p "ignoredProperties")).flatMap fun lst => (listOf out lst).1
          let ignoredIris := ignored.filterMap fun x => match x with | .iri i => some i | _ => none
          let own := (get s (SH.p "property")).filterMap fun ps =>
            match get ps (SH.p "path") with | [.iri q] => some q | _ => none
          some [.closed (ignoredIris ++ own)]
        | "minInclusive" | "maxInclusive" | "minExclusive" | "maxExclusive" =>
          let op : CW.CmpOp := match l with
            | "minInclusive" => .minIncl | "maxInclusive" => .maxIncl
            | "minExclusive" => .minExcl | _ => .maxExcl
          some [.each (.cmp op (cwVal o))]
        | "lessThan" | "lessThanOrEquals" =>
          match o with | .iri q => some [.lessThan q (l == "lessThanOrEquals")] | _ => none
        | "pattern" =>
          match o, get s (SH.p "flags") with
          | .lit pat _ _, fl =>
            let flags := match fl with | [.lit f _ _] => some f | [] => some "" | _ => none
            (flags.bind (RX.compile pat ·)).map fun re => [.each (.pattern re pat)]
          | _, _ => none
        | "qualifiedValueShape" =>
          match idx.get? o with
          | none => none
          | some j =>
            let disjoint := (get s (SH.p "qualifiedValueShapesDisjoint")).any isTrue
            -- sibling shapes: the qualified value shapes of the other property shapes of every parent
            let sibNodes := if !disjoint then [] else
              ((propParents.getD s #[]).toList.flatMap fun par =>
                (get par (SH.p "property")).flatMap fun ps => get ps (SH.p "qualifiedValueShape")).filter (· != o)
            let sibs := sibNodes.eraseDups.filterMap idx.get?
            if sibs.length != sibNodes.eraseDups.length then none else
            some ((get s (SH.p "qualifiedMinCount")).filterMap natOf |>.map (.qualMin j sibs) |>.append
              ((get s (SH.p "qualifiedMaxCount")).filterMap natOf |>.map (.qualMax j sibs)))
        | _ => none
      match comp? with
      | some cs => sh := { sh with comps := sh.comps ++ cs }
      | none =>
        let what := match l with
          | "pattern" => "sh:pattern (syntax not read)"
          | _ => s!"sh:{l}"
        unread := note unread what
      -- list cells of the parameters this shape owns
      if ["in", "and", "or", "xone", "languageIn"].contains l then
        for c in (listOf out o).2 do cells := cells.insert c
      if l == "closed" then
        for lst in get s (SH.p "ignoredProperties") do
          for c in (listOf out lst).2 do cells := cells.insert c
    -- targets
    let mut targets : Array CW.Target := #[]
    for o in get s (SH.p "targetClass") do targets := targets.push (.cls (cwVal o))
    for o in get s (SH.p "targetNode") do targets := targets.push (.node (cwVal o))
    for o in get s (SH.p "targetSubjectsOf") do
      if let .iri p := o then targets := targets.push (.subjectsOf p)
    for o in get s (SH.p "targetObjectsOf") do
      if let .iri p := o then targets := targets.push (.objectsOf p)
    if hasType s (V.rdfs ++ "Class") && shType.any (hasType s) then targets := targets.push (.cls (cwVal s))
    let props := (get s (SH.p "property")).filterMap idx.get?
    let deact := (get s (SH.p "deactivated")).any isTrue
    sh := { sh with targets := targets.toList, props := props, deactivated := deact || skip }
    shapes := shapes.push sh
    let src := match s, parent.get? s with
      | .blank _, some par =>
        if sh.path.isSome then s!"{label par} {cwPathText sh.path}" else label par
      | _, _ => label s
    srcs := srcs.push src
    let file := match fileOf.get? s with
      | some f => f
      | none => match parent.get? s with | some par => fileOf.getD par "" | none => ""
    files := files.push file
  -- the shapes' structure leaves the RDF reader's input
  for s in order do
    if let .blank _ := s then structure_ := structure_.insert s
  for c in cells.toList do structure_ := structure_.insert c
  let shapeSet : Std.HashSet Node := order.foldl (·.insert ·) {}
  let keep (t : Triple) : Bool :=
    if structure_.contains t.s then false
    else if shapeSet.contains t.s then
      !(t.p.startsWith SH.ns) && !(t.p == V.type && shType.any (fun c => t.o == .iri c))
    else true
  -- classes and properties the shapes name, declared for the RDF reader;
  -- minCount and maxCount on a targeted class as cardinality constraints
  let mut cards : Array (String × String × Option Nat × Option Nat) := #[]
  let shapesL := shapes.toList
  for i in [0:shapes.size] do
    let sh := shapes[i]!
    let classes := sh.targets.filterMap fun t => match t with | .cls (.iri c) => some c | _ => none
    for c in classes do declCls := declCls.insert c
    -- property shapes on these classes: the shape itself when it has a path, else its sh:property
    let onCls : List CW.Shape := if sh.path.isSome then [sh] else sh.props.filterMap (shapesL[·]?)
    for ps in onCls do
      let some (.fwd p) := ps.path | continue
      let kind := if ps.comps.any (fun c => match c with | .each (.datatype _) => true | _ => false) then
          V.owl ++ "DatatypeProperty"
        else if ps.comps.any (fun c => match c with | .each (.cls _) | .node _ => true | _ => false) then
          V.owl ++ "ObjectProperty"
        else V.rdf ++ "Property"
      if !declProp.contains p || kind != V.rdf ++ "Property" then declProp := declProp.insert p kind
      if ps.deactivated then continue
      let mn := ps.comps.findSome? fun c => match c with | .minCount n => (if n > 0 then some n else none) | _ => none
      if mn.isSome then
        for c in classes do cards := cards.push (c, p, mn, none)
  let skipC (c : String) : Bool := c.startsWith V.rdf || c.startsWith V.rdfs || c.startsWith V.owl || c.startsWith V.xsd
  let mut rest := triples.filter keep
  for c in declCls.toArray.qsort (· < ·) do
    if !skipC c then rest := rest.push { s := .iri c, p := V.type, o := .iri (V.rdfs ++ "Class") }
  for (p, kd) in declProp.toArray.qsort (fun a b => a.1 < b.1) do
    rest := rest.push { s := .iri p, p := V.type, o := .iri kd }
  -- the facts: every triple of the files (SHACL's data graph and shapes graph together)
  let graph := triples.map fun t => ({ s := cwVal t.s, p := t.p, o := cwVal t.o } : CW.Fact)
  let mut nodeFile : Std.HashMap CW.Val String := {}
  for (n, f) in fileOf.toList do nodeFile := nodeFile.insert (cwVal n) f
  let cw : CwInput := { label := "SHACL shapes", graph := graph, shapes := shapes, shapeSrc := srcs,
                        shapeFile := files, nodeFile := nodeFile }
  let un := (unread.toArray.qsort (fun a b => a.1 < b.1)).map fun (w, n) =>
    s!"shacl: {w} ({n}): not checked"
  return { cw := some cw, rest := rest, unread := un, cards := cards }

/-- The closed-world part of an Ontology Anything `property_graph`: its
entities, their properties and relations as facts, and its `required`
properties and constraints, single-valued relations (`cardinality`) and
`relation_count` constraints as shapes. -/
def oaClosedWorld (j : Json) (file : String) : Option CwInput := Id.run do
  let schema := j.getObjValD "schema"
  let ty (tn : String) : CW.Val := .iri s!"type:{tn}"
  let ent (id : String) : CW.Val := .iri s!"entity:{id}"
  let mut shapes : Array CW.Shape := #[]
  let mut srcs : Array String := #[]
  let mut graph : Array CW.Fact := #[]
  let mut names : Std.HashMap CW.Val String := {}
  let mut nodeFile : Std.HashMap CW.Val String := {}
  let mut typeNames : Std.HashSet String := {}
  for t in jArr schema "entity_types" do
    let tn := (jStr t "name").getD ""
    if tn == "" then continue
    typeNames := typeNames.insert tn
    if let some p := nonEmptyStr (jStr t "subclass_of") then
      graph := graph.push { s := ty tn, p := CW.subClassOf, o := ty p }
    for (pn, pv) in entityTypeProps t do
      if jBool pv "required" == some true then
        shapes := shapes.push { targets := [.cls (ty tn)], path := some (.fwd pn), comps := [.minCount 1] }
        srcs := srcs.push s!"schema: {tn}.{pn} required"
  -- single-valued relations: their own cardinality, or a `cardinality` constraint
  let mut single : Std.HashMap String (String × String) := {}
  let relNames : Std.HashSet String := (jArr schema "relation_types").foldl
    (fun acc r => match jStr r "name" with | some n => if n == "" then acc else acc.insert n | none => acc) {}
  for r in jArr schema "relation_types" do
    let rn := (jStr r "name").getD ""
    -- `disjoint_with` (contract 1.3): no pair is in both relations
    for d in jStrs r "disjoint_with" do
      let d := trimWs d
      if rn != "" && relNames.contains d then
        shapes := shapes.push { targets := [.subjectsOf rn], path := some (.fwd rn), comps := [.disjoint d] }
        srcs := srcs.push s!"schema: {rn} disjoint_with {d}"
    let src := (jStr r "source").getD ""
    if rn == "" || src == "" then continue
    let card := (nonEmptyStr (jStr r "cardinality")).map normCard |>.getD ""
    if jBool r "functional" == some true || isSingleValuedCard card then
      single := single.insert rn (src, s!"schema: {rn} {if card == "" then "functional" else card}")
  for c in jArr schema "constraints" do
    let kind := (jStr c "kind").getD ""
    let target := trimWs ((jStr c "target").getD "")
    let ps := c.getObjValD "params"
    match kind with
    | "required" =>
      let (tn, pn?) := match target.splitOn "." with
        | [t, p] => (trimWs t, nonEmptyStr (jStr ps "property") <|> nonEmptyStr (some p))
        | _ => (target, nonEmptyStr (jStr ps "property"))
      if let some pn := pn? then
        if typeNames.contains tn then
          shapes := shapes.push { targets := [.cls (ty tn)], path := some (.fwd pn), comps := [.minCount 1] }
          srcs := srcs.push s!"constraint: {tn}.{pn} required"
    | "cardinality" =>
      if let some nc := (nonEmptyStr (jStr ps "cardinality")).bind oaCardinality then
        if isSingleValuedCard nc then
          for r in jArr schema "relation_types" do
            if (jStr r "name").getD "" == target then
              if let some src := jStr r "source" then
                single := single.insert target (src, s!"constraint: {target} cardinality {nc}")
    | "relation_count" =>
      let rn := (jStr ps "relation").getD ""
      let dir := (jStr ps "direction").getD "out"
      let mn := (ps.getObjValAs? Nat "min").toOption
      let mx := (ps.getObjValAs? Nat "max").toOption
      if dir == "out" && (jStr ps "class").isNone && typeNames.contains target && rn != "" then
        let comps := (match mn with | some n => if n > 0 then [CW.Comp.minCount n] else [] | none => []) ++
          (match mx with | some n => [CW.Comp.maxCount n] | none => [])
        if !comps.isEmpty then
          shapes := shapes.push { targets := [.cls (ty target)], path := some (.fwd rn), comps := comps }
          srcs := srcs.push s!"constraint: {target} relation_count {rn}"
    | k =>
      -- `asymmetric` (contract 1.3): nothing points back along the relation to a thing it
      -- points to, i.e. the inverse values of a subject share none with its values
      if oaKindNorm k == "asymmetric" && relNames.contains target then
        shapes := shapes.push { targets := [.subjectsOf target], path := some (.inv (.fwd target)), comps := [.disjoint target] }
        srcs := srcs.push s!"constraint: {target} asymmetric"
  for (rn, (src, why)) in single.toArray.qsort (fun a b => a.1 < b.1) do
    shapes := shapes.push { targets := [.cls (ty src)], path := some (.fwd rn), comps := [.maxCount 1] }
    srcs := srcs.push why
  if shapes.isEmpty then return none
  -- contract 1.3: superseded or retracted facts are not current, nor relations ending at one
  let mut retiredEnts : Std.HashSet String := {}
  for e in jArr j "entities" do
    let id := (jStr e "id").getD ""
    let tn := (jStr e "type").getD ""
    if id == "" then continue
    if factRetired e then retiredEnts := retiredEnts.insert id; continue
    let n := ent id
    graph := graph.push { s := n, p := CW.rdfType, o := ty tn }
    let props := match e.getObjValD "properties" with
      | .obj _ => e.getObjValD "properties"
      | _ => e.getObjValD "attributes"
    let shown := (nonEmptyStr (jStr props "name" <|> jStr props "title" <|> jStr e "name")).getD id
    names := names.insert n s!"{tn} {shown}"
    nodeFile := nodeFile.insert n file
    if let .obj kvs := props then
      for (pn, pv) in kvs.toArray.qsort (fun a b => a.1 < b.1) do
        let vs : Array Json := match pv with | .arr xs => xs | x => #[x]
        for v in vs do
          match v with
          | .null => pure ()
          | .obj _ | .arr _ => graph := graph.push { s := n, p := pn, o := .lit v.compress (CW.xsdNs ++ "string") "" }
          | other =>
            let t := trimWs (jsonText other)
            if !t.isEmpty then graph := graph.push { s := n, p := pn, o := .lit t (CW.xsdNs ++ "string") "" }
  for r in jArr j "relations" do
    let s := (jStr r "source_id" <|> jStr r "source").getD ""
    let t := (jStr r "target_id" <|> jStr r "target").getD ""
    let rn := (jStr r "type" <|> jStr r "relation").getD ""
    if factRetired r || retiredEnts.contains s || retiredEnts.contains t then continue
    if s != "" && t != "" && rn != "" then graph := graph.push { s := ent s, p := rn, o := ent t }
  return some { label := file, graph := graph, shapes := shapes, shapeSrc := srcs,
                shapeFile := shapes.map fun _ => file, nodeFile := nodeFile, nodeName := names }

/-- One break of a constraint, as the report states it, with the witness of
where it sits. -/
structure ConstraintViolation where
  ontology : String
  kind : String
  focus : String
  path : String
  value : Option String
  ruleSource : String
  file : String
  /-- where the break sits: shape, focus node, position in the list, fact -/
  loc : CW.Loc := default
  /-- the facts and shapes it was found in (`CwSource.name`) -/
  source : String := ""
  /-- the theorem of `Proofs.lean` that locates it -/
  theorem_ : String := ""
  deriving Inhabited, Repr

/-- One closed-world source of one ontology (its RDF files, or one Ontology
Anything output): the facts and shapes the check ran on, and every break it
found with its witness. -/
structure CwSource where
  ontology : String
  /-- what was read, for messages -/
  label : String
  /-- Lean name of the source in `Proofs.lean` -/
  name : String
  graph : List CW.Fact
  shapes : List CW.Shape
  located : List (CW.Viol × CW.Loc)
  input : CwInput
  deriving Inhabited

/-- Lean can take the source: the facts times the shapes stay under a work
budget, and at most 100 breaks get a located theorem each. The shop fixture of
`Tests/data/closed-world` (41 facts, 6 shapes, 5 breaks) costs Lean about 2 s
of CPU; a larger source stays at the execution check level. -/
def CwSource.kernelOk (s : CwSource) : Bool :=
  s.graph.length ≤ 300 && s.graph.length * (s.shapes.length + 1) ≤ 2500 && s.located.length ≤ 100

/-- A part of a Lean name: ASCII letters and digits, `_` for anything else. -/
def leanNamePart (s : String) : String :=
  let t := String.ofList (s.toList.map fun ch => if ch.isAlphanum && ch.toNat < 128 then ch else '_')
  if t.isEmpty then "x" else t

/-- Every closed-world source of every ontology, checked. -/
def closedWorldSources (ontos : Array Onto) : Array CwSource := Id.run do
  let mut out : Array CwSource := #[]
  for oi in [0:ontos.size] do
    let o := ontos[oi]!
    for k in [0:o.closedWorld.size] do
      let cw := o.closedWorld[k]!
      let g := cw.graph.toList
      let shapes := cw.shapes.toList
      out := out.push { ontology := o.name, label := cw.label, name := s!"cw_{leanNamePart o.name}_{oi}_{k}",
                        graph := g, shapes := shapes, located := CW.locate g shapes, input := cw }
  return out

/-- The report's name for a constraint. -/
def compKind : CW.Comp → String
  | .minCount _ => "min_count" | .maxCount _ => "max_count"
  | .each (.cls _) => "class" | .each (.datatype _) => "datatype" | .each (.inList _) => "in"
  | .each (.nodeKind _) => "node_kind" | .each (.minLength _) => "min_length"
  | .each (.maxLength _) => "max_length" | .each (.languageIn _) => "language_in"
  | .each (.cmp .minIncl _) => "min_inclusive" | .each (.cmp .maxIncl _) => "max_inclusive"
  | .each (.cmp .minExcl _) => "min_exclusive" | .each (.cmp .maxExcl _) => "max_exclusive"
  | .hasValue _ => "has_value" | .node _ => "node" | .not_ _ => "not" | .and_ _ => "and" | .or_ _ => "or"
  | .uniqueLang => "unique_lang" | .equals _ => "equals" | .disjoint _ => "disjoint" | .closed _ => "closed"
  | .each (.pattern _ _) => "pattern"
  | .qualMin .. => "qualified_min_count" | .qualMax .. => "qualified_max_count" | .xone _ => "xone"
  | .lessThan _ false => "less_than" | .lessThan _ true => "less_than_or_equals"

/-- What a constraint asks, in a few words of English, for the report. -/
def compAsk : CW.Comp → String
  | .minCount n => s!"at least {n} value{if n == 1 then "" else "s"}"
  | .maxCount n => s!"at most {n} value{if n == 1 then "" else "s"}"
  | .each (.cls c) => s!"values in class {cwText c}"
  | .each (.datatype d) => s!"values of datatype {d}"
  | .each (.inList vs) => s!"values among {", ".intercalate (vs.map cwText)}"
  | .each (.nodeKind _) => "values of another node kind"
  | .each (.minLength n) => s!"values at least {n} characters long"
  | .each (.maxLength n) => s!"values at most {n} characters long"
  | .each (.languageIn ls) => s!"values in language {", ".intercalate ls}"
  | .each (.cmp _ b) => s!"values within the bound {cwText b}"
  | .hasValue v => s!"the value {cwText v}"
  | .node _ => "values that keep another shape"
  | .not_ _ => "values that do not keep another shape"
  | .and_ _ => "values that keep every listed shape"
  | .or_ _ => "values that keep one of the listed shapes"
  | .uniqueLang => "one value per language"
  | .equals p => s!"the same values as {p}"
  | .disjoint p => s!"no value shared with {p}"
  | .closed _ => "no property outside the listed ones"
  | .each (.pattern _ src) => s!"values matching {src}"
  | .qualMin _ _ n => s!"at least {n} value{if n == 1 then "" else "s"} of the qualified shape"
  | .qualMax _ _ n => s!"at most {n} value{if n == 1 then "" else "s"} of the qualified shape"
  | .xone _ => "values that keep exactly one of the listed shapes"
  | .lessThan p false => s!"values below every value of {p}"
  | .lessThan p true => s!"values at most every value of {p}"

/-- The breaks of the closed-world sources, as the report states them. -/
def sourceViolations (srcs : Array CwSource) : Array ConstraintViolation := Id.run do
  let mut out : Array ConstraintViolation := #[]
  for src in srcs do
    let cw := src.input
    let disp (v : CW.Val) : String := (cw.nodeName.get? v).getD (cwText v)
    let mut n := 0
    for (x, w) in src.located do
      out := out.push {
        ontology := src.ontology, kind := compKind x.comp, focus := disp x.focus,
        path := cwPathText x.path, value := x.value.map disp,
        ruleSource := cw.shapeSrc.getD x.shape "",
        file := (cw.nodeFile.get? x.focus).getD (cw.shapeFile.getD x.shape ""),
        loc := w, source := src.name, theorem_ := s!"{src.name}_b{n}" }
      n := n + 1
  return out

/-- Run the closed-world check on every source of every ontology. -/
def checkConstraints (ontos : Array Onto) : Array ConstraintViolation :=
  sourceViolations (closedWorldSources ontos)

end MetaOntology
