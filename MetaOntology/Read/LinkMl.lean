import MetaOntology.Read.Relation
import MetaOntology.Read.Yaml

/-!
# LinkML schema reader

Reads a [LinkML](https://linkml.io) schema (YAML, through `Yaml.lean`) directly
into the rule model, the way LinkML's own OWL generator states it, with no
intermediate language:

| LinkML | Rule |
|---|---|
| class `C` (`class_uri`, else `default_prefix:C`) | class term |
| `is_a: P`, `mixins: [M]` | `sub C P`, `sub C M` |
| `disjoint_with: [D]` | `disj C D` |
| `union_of: [A, B]` | `union C [A, B]`, `sub A C`, `sub B C` |
| `children_are_mutually_disjoint: true` | `disj` between each two `is_a` children |
| slot `s` (`slot_uri`, else `default_prefix:s`) | property term (`.data` when its range is a type or an enum) |
| slot `is_a`, `mixins` | `subProp` |
| slot `domain: D` / `range: R` (a class) | `dom s D` / `rng s R` |
| slot `range: E` (an enum), or a class attribute with that range | `enum s [permissible values]` |
| slot `any_of: [{range: A}, {range: B}]` (classes) | `rngAny s [A, B]` |
| slot `inverse`, `symmetric`, `transitive`, `irreflexive`, `asymmetric`, `disjoint_with` | `inv`, `symm`, `trans`, `irrefl`, internal inverse with `disjProp`, `disjProp` |
| slot `unit` (`ucum_code`, `symbol`) | `unit` |
| `C` uses `s` (`slots`, `attributes`, `slot_usage`), with the range made narrower there | `allVal C s R` |
| … `required: true` | `minCard C s 1` |
| … single-valued (`multivalued` is false by default) | `maxCard C s 1` |
| … `minimum_cardinality`, `maximum_cardinality`, `exact_cardinality` | `minCard`, `maxCard` |
| … `identifier: true` or `key: true`; `unique_keys` of one slot | `key C s` (plus `minCard 1` for an identifier) |
| `represents_relationship: true` with `relational_role` slots | the reified relation of `Relation.lean`: the class is the relationship, each role slot a role property |
| `exact_mappings`, `narrow_mappings`, `broad_mappings` | declarations `same`, `broader`, `narrower` |

Datatype ranges (`string`, `integer`, a schema `types:` entry) give no rule, as
`xsd:` ranges give none in the RDF reader. Cardinalities are constraints
(`markCardConstraints`). Documentation fields (`description`, `title`,
`see_also`, `annotations`, …) are not rules. Every other field — `pattern`,
`minimum_value`, `any_of`, `rules`, `abstract`, a range the schema does not
define, a per-class enum, a dynamic enum, an import — is listed in `unread`
with where it is, never dropped silently.
-/

namespace MetaOntology

namespace LinkMl

open Lean

/-- Fields that document an element and state no rule. -/
def docKeys : List String :=
  ["description", "title", "comments", "notes", "see_also", "aliases", "annotations",
   "examples", "in_subset", "todos", "deprecated", "deprecated_element_has_exact_replacement",
   "deprecated_element_has_possible_replacement", "status", "rank", "from_schema", "source",
   "imported_from", "local_names", "alt_descriptions", "structured_aliases", "keywords",
   "contributors", "created_by", "created_on", "last_updated_on", "modified_by", "categories",
   "close_mappings", "related_mappings", "id_prefixes", "id_prefixes_are_closed",
   "definition_uri", "conforms_to", "implements", "instantiates", "extensions", "tree_root",
   "string_serialization", "inlined", "inlined_as_list", "list_elements_ordered",
   "list_elements_unique", "shared", "singular_name", "slot_group", "is_grouping_slot",
   "is_usage_slot", "usage_slot_name", "owner", "domain_of", "readonly", "ifabsent",
   "designates_type", "alias", "mappings", "name", "mixin", "recommended", "publisher",
   "license", "version", "generation_date", "source_file", "source_file_date",
   "source_file_size", "metamodel_version", "emit_prefixes", "default_curi_maps",
   "subsets", "settings", "id", "prefixes", "default_prefix", "default_range", "imports",
   "classes", "slots", "enums", "types", "enum_uri", "type_uri", "repr", "base", "typeof",
   "uri", "meaning", "text", "is_a", "class_uri", "slot_uri", "rank", "keywords",
   "exact_mappings", "narrow_mappings", "broad_mappings", "permissible_values", "attributes",
   "slot_usage", "union_of", "disjoint_with", "domain", "range", "required", "multivalued",
   "identifier", "key", "minimum_cardinality", "maximum_cardinality", "exact_cardinality",
   "inverse", "symmetric", "transitive", "irreflexive", "asymmetric", "unit", "mixins",
   "represents_relationship", "relational_role", "unique_keys", "children_are_mutually_disjoint",
   "abstract", "default_language", "in_language", "funding_source", "dependencies"]

/-- Fields read into rules or kept as documentation; everything else is unread. -/
def known (k : String) : Bool := docKeys.contains k

/-- LinkML's built-in types (`linkml:types`): ranges that give no rule. -/
def builtinTypes : List String :=
  ["string", "integer", "boolean", "float", "double", "decimal", "time", "date", "datetime",
   "date_or_datetime", "uriorcurie", "curie", "uri", "ncname", "objectidentifier",
   "nodeidentifier", "jsonpointer", "jsonpath", "sparqlpath", "str", "int", "bool"]

def defaultPrefixes : List (String × String) :=
  [("linkml", "https://w3id.org/linkml/"), ("xsd", "http://www.w3.org/2001/XMLSchema#"),
   ("rdf", "http://www.w3.org/1999/02/22-rdf-syntax-ns#"), ("rdfs", "http://www.w3.org/2000/01/rdf-schema#"),
   ("owl", "http://www.w3.org/2002/07/owl#"), ("skos", "http://www.w3.org/2004/02/skos/core#"),
   ("schema", "http://schema.org/")]

/-- The members of a JSON object, in key order. -/
def members (j : Json) : Array (String × Json) :=
  match j with
  | .obj kvs => kvs.toArray.qsort (fun a b => a.1 < b.1)
  | _ => #[]

/-- A string or a list of strings. -/
def strList (j : Json) : Array String :=
  match j with
  | .str s => #[s]
  | .arr xs => xs.filterMap fun x => match x with | .str s => some s | _ => none
  | _ => #[]

def natOf (j : Json) (k : String) : Option Nat := (j.getObjValAs? Nat k).toOption

/-- A LinkML schema: an object with `classes`, `slots` or `enums`, and `id` or `name`. -/
def isLinkMl (j : Json) : Bool :=
  match j with
  | .obj _ =>
    ((j.getObjVal? "classes").toBool || (j.getObjVal? "slots").toBool || (j.getObjVal? "enums").toBool) &&
    ((j.getObjVal? "id").toBool || (j.getObjVal? "name").toBool) &&
    !(j.getObjVal? "nodes").toBool && !(j.getObjVal? "entities").toBool
  | _ => false

structure Ctx where
  prefixes : List (String × String)
  defaultNs : String
  classes : Std.HashSet String
  enums : Std.HashMap String (List String)
  types : Std.HashSet String

/-- Expand a CURIE or keep an IRI. -/
def Ctx.expand (c : Ctx) (s : String) : String :=
  if s.contains "://" || s.startsWith "urn:" then s
  else match s.splitOn ":" with
    | p :: rest@(_ :: _) =>
      match c.prefixes.lookup p with
      | some ns => ns ++ ":".intercalate rest
      | none => s
    | _ => c.defaultNs ++ s

/-- What a range names. -/
inductive Range where
  | cls (name : String)
  | enum (name : String) (vals : List String)
  | type
  | any
  | unknown (name : String)

def Ctx.range (c : Ctx) (r : String) : Range :=
  if r == "Any" || r == "linkml:Any" then .any
  else if c.classes.contains r then .cls r
  else match c.enums.get? r with
    | some vs => .enum r vs
    | none =>
      if c.types.contains r || builtinTypes.contains r || r.startsWith "xsd:" || r.startsWith "linkml:" then .type
      else .unknown r

/-- Merge slot definitions: fields of `over` replace those of `base`. -/
def overlay (base over : Json) : Json :=
  match base, over with
  | .obj _, .obj _ => (members over).foldl (fun acc (k, v) => acc.setObjVal! k v) base
  | _, .obj _ => over
  | b, _ => b

/-- Characteristics a slot definition gives its slot `s` everywhere: `inverse`,
`symmetric`, `transitive`, `irreflexive`, `asymmetric`, `disjoint_with`, `unit`. -/
def slotCharRules (g0 : Sig) (onto file sn : String) (s : Nat) (sv : Json)
    (slotId : Std.HashMap String Nat) : Sig × Array Rule × Array String := Id.run do
  let mut g := g0
  let mut rules : Array Rule := #[]
  let mut unread : Array String := #[]
  if let some q := jStr sv "inverse" then
    match slotId.get? q with
    | some qi => rules := rules.push (.inv s qi)
    | none => unread := unread.push s!"{file}: slot {sn}: inverse {q}, which is not a slot of the schema"
  if jBool sv "symmetric" == some true then rules := rules.push (.symm s)
  if jBool sv "transitive" == some true then rules := rules.push (.trans s)
  if jBool sv "irreflexive" == some true then rules := rules.push (.irrefl s)
  if jBool sv "asymmetric" == some true then
    let (g1, q) := g.termId ("_aux:inv:" ++ iriKey (g.term s).iri) onto ("inverse of " ++ sn)
    g := g1
    rules := rules.push (.irrefl s) |>.push (.inv q s) |>.push (.disjProp s q)
  for d in strList (sv.getObjValD "disjoint_with") do
    match slotId.get? d with
    | some di => rules := rules.push (.disjProp s di)
    | none => unread := unread.push s!"{file}: slot {sn}: disjoint with {d}, which is not a slot of the schema"
  match sv.getObjValD "unit" with
  | .null => pure ()
  | u =>
    match jStr u "ucum_code" <|> jStr u "symbol" <|> jStr u "iec61360code" with
    | some code => rules := rules.push (.unit s code)
    | none => unread := unread.push s!"{file}: slot {sn}: unit without a code"
  return (g, rules, unread)

/-- Read a LinkML schema value. `notes` are the YAML constructs outside the subset. -/
def readLinkMl (g0 : Sig) (onto : String) (j : Json) (file : String := "") (notes : Array String := #[]) :
    Sig × Onto := Id.run do
  let mut g := g0
  let mut terms : Array Nat := #[]
  let mut rules : Array Rule := #[]
  let mut unread : Array String := notes.map (s!"{file}: YAML " ++ ·)
  let mut decls : Array Decl := #[]
  let mut imports : Array String := #[]
  -- prefixes and the default namespace
  let mut pfx : List (String × String) := defaultPrefixes
  for (k, v) in members (j.getObjValD "prefixes") do
    let ns := match v with
      | .str s => s
      | other => (jStr other "prefix_reference").getD ""
    if !ns.isEmpty then pfx := (k, ns) :: pfx.filter (·.1 != k)
  let sid := (jStr j "id").getD ""
  let sname := (jStr j "name").getD onto
  let dp := (jStr j "default_prefix").getD sname
  let defaultNs :=
    match pfx.lookup dp with
    | some ns => ns
    | none =>
      if dp.contains "://" then dp
      else if sid.isEmpty then s!"urn:linkml:{sname}/"
      else if sid.endsWith "/" || sid.endsWith "#" then sid else sid ++ "/"
  let classesJ := members (j.getObjValD "classes")
  let slotsJ := members (j.getObjValD "slots")
  let enumsJ := members (j.getObjValD "enums")
  let typesJ := members (j.getObjValD "types")
  let mut enums : Std.HashMap String (List String) := {}
  for (en, ev) in enumsJ do
    let pvs := match ev.getObjValD "permissible_values" with
      | .obj _ => (members (ev.getObjValD "permissible_values")).toList.map (·.1)
      | .arr xs => xs.toList.filterMap fun x => match x with
          | .str s => some s
          | o => jStr o "text"
      | _ => []
    enums := enums.insert en pvs
    for (k, _) in members ev do
      if !known k then unread := unread.push s!"{file}: enum {en}: {k} not read"
  let mut types : Std.HashSet String := {}
  for (tn, tv) in typesJ do
    types := types.insert tn
    for (k, _) in members tv do
      if !known k then unread := unread.push s!"{file}: type {tn}: {k} not read"
  let ctx : Ctx := { prefixes := pfx, defaultNs := defaultNs,
                     classes := classesJ.foldl (fun s (n, _) => s.insert n) {},
                     enums := enums, types := types }
  -- every import other than LinkML's own types is never fetched
  for i in strList (j.getObjValD "imports") do
    if !(i.startsWith "linkml:") then imports := imports.push (ctx.expand i)
  for (k, _) in members j do
    if !known k then unread := unread.push s!"{file}: schema field {k} not read"
  -- class terms
  let mut clsId : Std.HashMap String Nat := {}
  for (cn, cv) in classesJ do
    let iri := match jStr cv "class_uri" with
      | some u => ctx.expand u
      | none => defaultNs ++ cn
    let (g1, i) := g.termId iri onto cn
    g := g1.setTerm i fun x => { x with onto := onto, kind := .cls, text := (jStr cv "description").getD x.text }
    clsId := clsId.insert cn i
    terms := terms.push i
  -- slot terms: global slots and class attributes (one term per name)
  let mut slotDef : Std.HashMap String Json := {}
  for (sn, sv) in slotsJ do slotDef := slotDef.insert sn sv
  let globalSlot := slotDef
  for (_, cv) in classesJ do
    for (an, av) in members (cv.getObjValD "attributes") do
      if !slotDef.contains an then slotDef := slotDef.insert an av
  let defRange := jStr j "default_range"
  let mut slotId : Std.HashMap String Nat := {}
  let slotNames := (slotDef.toArray.map (·.1)).qsort (· < ·)
  for sn in slotNames do
    let sv := slotDef.getD sn .null
    let iri := match jStr sv "slot_uri" with
      | some u => ctx.expand u
      | none => defaultNs ++ sn
    let r := (jStr sv "range" <|> defRange).map ctx.range
    let kind : Kind := match r with
      | some (.type) | some (.enum ..) => .data
      | _ => .prop
    let (g1, i) := g.termId iri onto sn
    g := g1.setTerm i fun x => { x with onto := onto, kind := kind, text := (jStr sv "description").getD x.text }
    slotId := slotId.insert sn i
    terms := terms.push i
  let clsOf (n : String) : Option Nat := clsId.get? n
  -- global slot rules
  for (sn, sv) in slotsJ do
    let some s := slotId.get? sn | continue
    for p in strList (sv.getObjValD "is_a") ++ strList (sv.getObjValD "mixins") do
      match slotId.get? p with
      | some q => rules := rules.push (.subProp s q)
      | none => unread := unread.push s!"{file}: slot {sn}: is_a {p}, which is not a slot of the schema"
    if let some d := jStr sv "domain" then
      match clsOf d with
      | some c => rules := rules.push (.dom s c)
      | none => if d != "Any" && d != "linkml:Any" then unread := unread.push s!"{file}: slot {sn}: domain {d}, which is not a class of the schema"
    if let some rn := jStr sv "range" then
      match ctx.range rn with
      | .cls c => if let some ci := clsOf c then rules := rules.push (.rng s ci)
      | .enum _ vs => if !vs.isEmpty then rules := rules.push (.enum s vs)
      | .unknown x => unread := unread.push s!"{file}: slot {sn}: range {x}, which is not a class, type or enum of the schema"
      | _ => pure ()
    let (g1, rs, us) := slotCharRules g onto file sn s sv slotId
    g := g1; rules := rules ++ rs; unread := unread ++ us
    -- `any_of` of class ranges: the value is in one of them
    match sv.getObjValD "any_of" with
    | .arr alts =>
      let cls := alts.filterMap fun a =>
        if (members a).all (·.1 == "range") then (jStr a "range").bind fun r =>
          match ctx.range r with | .cls c => clsOf c | _ => none
        else none
      if !alts.isEmpty && cls.size == alts.size then rules := rules.push (.rngAny s cls.toList)
      else if alts.all (fun a => (members a).all (·.1 == "range") && match (jStr a "range").map ctx.range with
          | some .type | some (.enum ..) | some .any => true | _ => false) then pure ()
      else unread := unread.push s!"{file}: slot {sn}: any_of not read"
    | .null => pure ()
    | _ => unread := unread.push s!"{file}: slot {sn}: any_of not read"
    for (k, _) in members sv do
      if !known k && k != "any_of" then unread := unread.push s!"{file}: slot {sn}: {k} not read"
  -- classes: hierarchy, disjointness, unions, induced slots
  let mut children : Std.HashMap String (Array Nat) := {}
  for (cn, cv) in classesJ do
    let some c := clsOf cn | continue
    for p in strList (cv.getObjValD "is_a") ++ strList (cv.getObjValD "mixins") do
      match clsOf p with
      | some pi =>
        rules := rules.push (.sub c pi)
        if strList (cv.getObjValD "is_a") |>.contains p then
          children := children.insert p ((children.getD p #[]).push c)
      | none => if p != "Any" then unread := unread.push s!"{file}: class {cn}: is_a {p}, which is not a class of the schema"
    for d in strList (cv.getObjValD "disjoint_with") do
      match clsOf d with
      | some di => rules := rules.push (.disj c di)
      | none => unread := unread.push s!"{file}: class {cn}: disjoint with {d}, which is not a class of the schema"
    let us := (strList (cv.getObjValD "union_of")).filterMap clsOf
    if !us.isEmpty then
      if us.size == (strList (cv.getObjValD "union_of")).size then
        rules := rules.push (.union c us.toList)
        for u in us do rules := rules.push (.sub u c)
      else unread := unread.push s!"{file}: class {cn}: union_of names a class the schema does not define"
    if jBool cv "abstract" == some true then
      unread := unread.push s!"{file}: class {cn}: abstract (no direct instances) not read"
    for m in strList (cv.getObjValD "exact_mappings") do
      decls := decls.push { src := c, dstIri := ctx.expand m, rel := .same, declBy := onto }
    for m in strList (cv.getObjValD "narrow_mappings") do
      decls := decls.push { src := c, dstIri := ctx.expand m, rel := .broader, declBy := onto }
    for m in strList (cv.getObjValD "broad_mappings") do
      decls := decls.push { src := c, dstIri := ctx.expand m, rel := .narrower, declBy := onto }
    for (k, _) in members cv do
      if !known k then unread := unread.push s!"{file}: class {cn}: {k} not read"
    -- unique keys of one slot are keys; of several, not read
    for (kn, kv) in members (cv.getObjValD "unique_keys") do
      let ks := strList (kv.getObjValD "unique_key_slots")
      match ks.toList with
      | [k] => match slotId.get? k with
        | some s => rules := rules.push (.key c s)
        | none => unread := unread.push s!"{file}: class {cn}: unique key {kn} on {k}, which is not a slot"
      | _ => unread := unread.push s!"{file}: class {cn}: unique key {kn} of {ks.size} slots not read"
    -- the slots this class uses, with their definition here
    -- (slot, its definition here, the fields this class sets)
    let mut used : Array (String × Json × Json) := #[]
    for sn in strList (cv.getObjValD "slots") do
      used := used.push (sn, globalSlot.getD sn (Json.mkObj []), Json.mkObj [])
    for (an, av) in members (cv.getObjValD "attributes") do
      used := used.push (an, overlay (globalSlot.getD an (Json.mkObj [])) av, av)
      if let some s := slotId.get? an then
        let (g1, rs, us) := slotCharRules g onto file an s av slotId
        g := g1; rules := rules ++ rs; unread := unread ++ us
    for (un, uv) in members (cv.getObjValD "slot_usage") do
      match used.findIdx? (·.1 == un) with
      | some k => used := used.set! k (un, overlay used[k]!.2.1 uv, overlay used[k]!.2.2 uv)
      | none => used := used.push (un, overlay (globalSlot.getD un (Json.mkObj [])) uv, uv)
    for (sn, eff, here) in used do
      let some s := slotId.get? sn
        | unread := unread.push s!"{file}: class {cn}: slot {sn}, which is not a slot of the schema"; continue
      let globalRange := (globalSlot.get? sn).bind (jStr · "range")
      match jStr eff "range" <|> (if globalRange.isNone then defRange else none) with
      | some rn =>
        if some rn != globalRange then
          match ctx.range rn with
          | .cls d => if let some di := clsOf d then rules := rules.push (.allVal c s di)
          | .enum e vs =>
            -- an attribute is its slot's own definition: its enum is the slot's
            if !globalSlot.contains sn && jStr (slotDef.getD sn .null) "range" == some rn then
              if !vs.isEmpty then rules := rules.push (.enum s vs)
            else unread := unread.push s!"{file}: class {cn}: slot {sn} takes values of enum {e} here only (per-class enum not read)"
          | .unknown x => unread := unread.push s!"{file}: class {cn}: slot {sn}: range {x}, which is not a class, type or enum of the schema"
          | _ => pure ()
      | none => pure ()
      let ident := jBool eff "identifier" == some true || jBool eff "key" == some true
      if ident then
        rules := rules.push (.key c s)
      if jBool eff "required" == some true || jBool eff "identifier" == some true then
        rules := rules.push (.minCard c s 1)
      if jBool eff "multivalued" != some true || ident then
        rules := rules.push (.maxCard c s 1)
      if let some n := natOf eff "minimum_cardinality" then rules := rules.push (.minCard c s n)
      if let some n := natOf eff "maximum_cardinality" then rules := rules.push (.maxCard c s n)
      if let some n := natOf eff "exact_cardinality" then
        rules := rules.push (.minCard c s n) |>.push (.maxCard c s n)
      for (k, _) in members here do
        if !known k then unread := unread.push s!"{file}: class {cn}: slot {sn}: {k} not read"
    -- a relationship class: its role slots are the roles of the reified relation
    if jBool cv "represents_relationship" == some true then
      let roles := used.filter fun (_, eff, _) => (jStr eff "relational_role").isSome
      if roles.isEmpty then unread := unread.push s!"{file}: class {cn}: a relationship class without role slots"
  for (p, cs) in children.toArray.qsort (fun a b => a.1 < b.1) do
    let pj := (classesJ.find? (·.1 == p)).map (·.2) |>.getD .null
    if jBool pj "children_are_mutually_disjoint" == some true then
      for a in [0:cs.size] do
        for b in [a + 1:cs.size] do
          rules := rules.push (.disj cs[a]! cs[b]!)
  -- dedup, keep the first
  let mut seen : Std.HashSet Rule := {}
  let mut out : Array RuleRec := #[]
  for r in rules do
    if !seen.contains r then
      seen := seen.insert r
      out := out.push ⟨r, onto⟩
  let o : Onto := { name := onto, style := "linkml", files := #[file], terms := terms, rules := out,
                    unread := unread, decls := decls, imports := imports }
  return (g, o.markCardConstraints)

end LinkMl

def isLinkMl := LinkMl.isLinkMl
def readLinkMl := LinkMl.readLinkMl

end MetaOntology
