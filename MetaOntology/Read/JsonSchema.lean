import MetaOntology.Read.Types

/-!
# JSON Schema reader

Reads JSON Schema documents (draft-04 / draft-07 / 2019-09 / 2020-12) directly
in core Lean:
- root schema and `$defs` / `definitions` -> classes (`kind := .cls`)
- `properties` -> properties (`<Class>.<prop>`, `dom`)
- `required` -> `Rule.minCard 1`
- `enum` / `const` (inline or via `$ref` to a `$defs` enum) -> `Rule.enum`
- `allOf` / `$ref` on a class -> `Rule.sub` (and `Rule.rng` when `$ref` is on a property)

Unsupported logical/validation keywords (`oneOf`, `anyOf`, `not`, `if`/`then`/`else`,
`pattern`, numeric bounds, etc.) are recorded in `Onto.unread` rather than dropped silently.
-/

namespace MetaOntology

open Lean

namespace JsonSchema

/-- Content-based check: does JSON value `j` look like a JSON Schema?
Assumes JSON-LD, `property_graph`, and `cases` have already been ruled out. -/
def isJsonSchema (j : Json) : Bool :=
  match j with
  | .obj _ =>
    (j.getObjVal? "$schema").toBool ||
    (j.getObjVal? "properties").toBool ||
    (j.getObjVal? "$defs").toBool ||
    (j.getObjVal? "definitions").toBool
  | _ => false

/-- Extract a local definition name from a JSON Pointer `$ref` such as
`"#/$defs/Person"` or `"#/definitions/Person"`. -/
def localRefName? (ref : String) : Option String :=
  if ref.startsWith "#/$defs/" then
    let rest := (ref.drop 8).toString
    if rest.isEmpty || rest.contains '/' then none else some rest
  else if ref.startsWith "#/definitions/" then
    let rest := (ref.drop 14).toString
    if rest.isEmpty || rest.contains '/' then none else some rest
  else none

/-- Convert a JSON value in an `enum` or `const` array to its string representation. -/
def enumValStr : Json → Option String
  | .str s => some s
  | .num n => some (toString n)
  | .bool b => some (if b then "true" else "false")
  | _ => none

/-- Extract `enum` or `const` values from a schema node. -/
def extractEnum (j : Json) : Option (List String) :=
  match j.getObjValD "enum" with
  | .arr a =>
    let vs := a.toList.filterMap enumValStr
    if vs.isEmpty then none else some vs
  | _ =>
    match j.getObjVal? "const" with
    | .ok v => (enumValStr v).map fun s => [s]
    | .error _ => none

/-- Check whether a schema node is purely an enum definition (no `properties`, `allOf`, `$ref`). -/
def isPureEnumDef (j : Json) : Bool :=
  (extractEnum j).isSome &&
  !(j.getObjVal? "properties").toBool &&
  !(j.getObjVal? "allOf").toBool &&
  !(j.getObjVal? "$ref").toBool

/-- Derive a class name for the root schema from `title`, `$id`, or fallback `ontoName`. -/
def rootClassName (j : Json) (ontoName : String) : String :=
  match jStr j "title" with
  | some t =>
    let t := t.trimAscii.toString
    if !t.isEmpty then t else ontoName
  | none =>
    match jStr j "$id" <|> jStr j "id" with
    | some idStr =>
      let loc := localName idStr
      let loc := if loc.endsWith ".schema.json" then (loc.dropEnd 12).toString
        else if loc.endsWith ".json" then (loc.dropEnd 5).toString
        else loc
      if loc.isEmpty then ontoName else loc
    | none => ontoName

def rootHasClassContent (j : Json) : Bool :=
  (j.getObjVal? "properties").toBool ||
  (j.getObjVal? "allOf").toBool ||
  (j.getObjVal? "$ref").toBool ||
  (j.getObjVal? "required").toBool

/-- Unsupported logical/validation keywords that should be surfaced in `unread`. -/
def unsupportedKeywords : List String :=
  ["oneOf", "anyOf", "not", "if", "dependentRequired", "dependentSchemas",
   "pattern", "patternProperties", "minimum", "maximum", "exclusiveMinimum", "exclusiveMaximum",
   "minLength", "maxLength", "multipleOf"]

def collectUnsupported (ctx : String) (j : Json) : Array String := Id.run do
  let mut out : Array String := #[]
  for kw in unsupportedKeywords do
    if (j.getObjVal? kw).toBool then
      out := out.push s!"{ctx}: unsupported JSON Schema keyword '{kw}'"
  return out

end JsonSchema

def isJsonSchema (j : Json) : Bool := JsonSchema.isJsonSchema j

/-- Read a JSON Schema document directly into `Sig × Onto`. -/
def readJsonSchema (g0 : Sig) (name : String) (j : Json) (_file : String := "") : Sig × Onto := Id.run do
  let mut g := g0
  let base := s!"urn:meta-ontology:{name}/"
  let mut o : Onto := { name := name, style := "json-schema" }
  let mut rules : Array RuleRec := #[]
  let mut unread : Array String := #[]
  let mut decls : Array Decl := #[]

  -- Collect definitions from `$defs` and `definitions`
  let mut rawDefs : Array (String × Json) := #[]
  for key in ["$defs", "definitions"] do
    match j.getObjValD key with
    | .obj kvs =>
      for (dn, dv) in kvs.toArray.qsort (fun a b => a.1 < b.1) do
        rawDefs := rawDefs.push (dn, dv)
    | _ => pure ()

  -- Separate pure enum definitions from class definitions
  let mut enumDefs : Std.HashMap String (List String) := {}
  let mut classDefs : Array (String × Json) := #[]
  for (dn, dv) in rawDefs do
    if JsonSchema.isPureEnumDef dv then
      if let some vs := JsonSchema.extractEnum dv then
        enumDefs := enumDefs.insert dn vs
    else
      classDefs := classDefs.push (dn, dv)

  -- Include root schema as a class if it has class content or if there are no `$defs`
  if JsonSchema.rootHasClassContent j || rawDefs.isEmpty then
    let rName := JsonSchema.rootClassName j name
    if !(classDefs.any (·.1 == rName)) then
      classDefs := #[(rName, j)] ++ classDefs

  -- Pass 1: register all classes
  let mut clsIds : Std.HashMap String Nat := {}
  for (cn, cv) in classDefs do
    let (g', cid) := g.termId (base ++ cn) name cn
    g := g'
    let desc := (jStr cv "description").getD ""
    g := g.setTerm cid fun t => { t with onto := name, kind := .cls, text := takeS desc 400 }
    o := { o with terms := o.terms.push cid }
    clsIds := clsIds.insert cn cid

  let mut propIds : Std.HashMap (String × String) Nat := {}

  -- Pass 2: process each class body (including inline `allOf` branches)
  let rec processClassBody (g : Sig) (o : Onto) (propIds : Std.HashMap (String × String) Nat)
      (rules : Array RuleRec) (unread : Array String) (decls : Array Decl)
      (cn : String) (cid : Nat) (node : Json) (fuel : Nat) :
      Sig × Onto × Std.HashMap (String × String) Nat × Array RuleRec × Array String × Array Decl :=
    match fuel with
    | 0 => (g, o, propIds, rules, unread.push s!"{cn}: deeply nested schema", decls)
    | fuel + 1 => Id.run do
      let mut g := g
      let mut o := o
      let mut propIds := propIds
      let mut rules := rules
      let mut unread := unread ++ JsonSchema.collectUnsupported cn node
      let mut decls := decls

      -- Direct `$ref` on class -> `sub`
      if let some ref := jStr node "$ref" then
        match JsonSchema.localRefName? ref with
        | some target =>
          match clsIds.get? target with
          | some tid => rules := rules.push ⟨.sub cid tid, name⟩
          | none => unread := unread.push s!"{cn}: $ref to unknown definition {target}"
        | none =>
          if ref.startsWith "http://" || ref.startsWith "https://" || ref.startsWith "urn:" then
            decls := decls.push { src := cid, dstIri := ref, rel := .narrower, declBy := name }
          else
            unread := unread.push s!"{cn}: unsupported $ref '{ref}'"

      -- `allOf` -> `$ref` becomes `sub`, inline subschemas merge into `cn`
      for branch in jArr node "allOf" do
        let (g', o', p', r', u', d') := processClassBody g o propIds rules unread decls cn cid branch fuel
        g := g'; o := o'; propIds := p'; rules := r'; unread := u'; decls := d'

      -- `properties`
      match node.getObjValD "properties" with
      | .obj kvs =>
        for (pn, pv) in kvs.toArray.qsort (fun a b => a.1 < b.1) do
          let fullProp := s!"{cn}.{pn}"
          let (g', pid) := match propIds.get? (cn, pn) with
            | some existing => (g, existing)
            | none =>
              let (g1, id) := g.termId (base ++ fullProp) name fullProp
              let desc := (jStr pv "description").getD ""
              let g2 := g1.setTerm id fun t => { t with onto := name, kind := .data, text := takeS desc 400 }
              (g2, id)
          g := g'
          if !propIds.contains (cn, pn) then
            o := { o with terms := o.terms.push pid }
            propIds := propIds.insert (cn, pn) pid
          rules := rules.push ⟨.dom pid cid, name⟩
          unread := unread ++ JsonSchema.collectUnsupported fullProp pv

          -- Inline `enum` / `const`
          if let some vals := JsonSchema.extractEnum pv then
            rules := rules.push ⟨.enum pid vals, name⟩

          -- Property `$ref` or array `items.$ref`
          let refOpt := jStr pv "$ref" <|> jStr (pv.getObjValD "items") "$ref"
          if let some ref := refOpt then
            match JsonSchema.localRefName? ref with
            | some target =>
              if let some vals := enumDefs.get? target then
                rules := rules.push ⟨.enum pid vals, name⟩
              else if let some tid := clsIds.get? target then
                g := g.setTerm pid fun t => { t with kind := .prop }
                rules := rules.push ⟨.rng pid tid, name⟩
              else
                unread := unread.push s!"{fullProp}: $ref to unknown definition {target}"
            | none =>
              unread := unread.push s!"{fullProp}: external $ref '{ref}'"

          -- Array item inline enum
          if let some itemVals := JsonSchema.extractEnum (pv.getObjValD "items") then
            rules := rules.push ⟨.enum pid itemVals, name⟩

          -- Array cardinality (`minItems`, `maxItems`)
          if let some n := jNum pv "minItems" then
            let k := n.toUInt64.toNat
            if k > 0 then rules := rules.push ⟨.minCard cid pid k, name⟩
          if let some n := jNum pv "maxItems" then
            let k := n.toUInt64.toNat
            rules := rules.push ⟨.maxCard cid pid k, name⟩
      | _ => pure ()

      -- `required` -> `minCard cid pid 1`
      for req in jStrs node "required" do
        let fullProp := s!"{cn}.{req}"
        let (g', pid) := match propIds.get? (cn, req) with
          | some existing => (g, existing)
          | none =>
            let (g1, id) := g.termId (base ++ fullProp) name fullProp
            let g2 := g1.setTerm id fun t => { t with onto := name, kind := .data }
            (g2, id)
        g := g'
        if !propIds.contains (cn, req) then
          o := { o with terms := o.terms.push pid }
          propIds := propIds.insert (cn, req) pid
          rules := rules.push ⟨.dom pid cid, name⟩
        rules := rules.push ⟨.minCard cid pid 1, name⟩

      return (g, o, propIds, rules, unread, decls)

  for (cn, cv) in classDefs do
    let some cid := clsIds.get? cn | continue
    let (g', o', p', r', u', d') := processClassBody g o propIds rules unread decls cn cid cv 8
    g := g'; o := o'; propIds := p'; rules := r'; unread := u'; decls := d'

  -- Dedup rules
  let mut seen : Std.HashSet Rule := {}
  let mut uniq : Array RuleRec := #[]
  for r in rules do
    if !seen.contains r.rule then
      seen := seen.insert r.rule
      uniq := uniq.push r
  o := { o with rules := uniq, unread := unread, decls := decls }
  return (g, o)

end MetaOntology
