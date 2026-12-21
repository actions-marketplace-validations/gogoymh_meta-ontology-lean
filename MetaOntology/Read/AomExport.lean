import MetaOntology.Read.PropertyGraph

/-!
# auto-ontology-mcp export reader (`format: auto-ontology-mcp/v1`)

Reads the document `export_ontology` of an auto-ontology-mcp store writes
(`contracts/auto-ontology-mcp/export_ontology.v1.schema.json`), so the
ontology several agents built in the store is checked again here:

- `terms[]` -> classes (`kind` `concept` or an entity with a table); `synonyms`
  are names of the class (label keys)
- `terms[].ontology`: `subclass_of` -> `sub`, `disjoint_with` -> `disj`,
  `same_as` -> `sub` both ways (an IRI: a declaration), `key` -> `key`,
  `iri` -> a declaration
- `spec.columns[]` (and their `ontology`): `key` -> `key`, `enum` /
  `enum_values` -> `enum`, `cardinality` -> `minCard` / `maxCard`
  (constraints), `required` -> `minCard 1`, `unit` -> `unit`, `subclass_of` ->
  `subProp`, `disjoint_with` -> `disjProp`, `same_as` -> `subProp` both ways
- `term_relations[]`: `is_a` -> `sub`, `same_as` -> `sub` both ways; other
  relation names link two terms by a verb, which is no class rule: unread
  with the reason
- `relationships[]` (accepted): the source column is a property of the source
  table's term with `dom` and `rng`; `many_to_one` / `one_to_one` give at most
  one value (`maxCard 1`), `one_to_many` / `one_to_one` an internal inverse with
  at most one value per target
- `known_entities[]` -> cases (`isA`), less the `retired_entities[]`

Keys the schema allows but this reader has no use for (`tables`, `glossary`,
`example_queries`, `records`, `sql_attributes`, unknown keys) are not rules and
are passed over. Every ontology item that is not read is one `unread` line
with its reason.
-/

namespace MetaOntology

open Lean

namespace AomExport

def format : String := "auto-ontology-mcp/v1"

def isAomExport (j : Json) : Bool := jStr j "format" == some format

/-- A string or an array of strings (the schema allows both). -/
def strs (j : Json) (k : String) : Array String :=
  match j.getObjValD k with
  | .str s => if (trimWs s).isEmpty then #[] else #[trimWs s]
  | .arr _ => (jStrs j k).map trimWs |>.filter (!·.isEmpty)
  | _ => #[]

def isIriLike (s : String) : Bool :=
  s.startsWith "http://" || s.startsWith "https://" || s.startsWith "urn:"

/-- Text of an `enum` value. -/
def enumText : Json → Option String
  | .str s => some s
  | .num n => some (toString n)
  | .bool b => some (if b then "true" else "false")
  | _ => none

def natOf (j : Json) (k : String) : Option Nat :=
  match j.getObjValD k with
  | .num n => if n.mantissa < 0 then none else some (n.toFloat.toUInt64.toNat)
  | _ => none

end AomExport

/-- What the reader made of one document, besides the ontology: one line per
term relation read as a rule (`<source> <relation> <target> as <rules>`). -/
structure AomRead where
  relLines : Array String := #[]
  deriving Inhabited

/-- Read an `auto-ontology-mcp/v1` export document. -/
def readAomExport (g0 : Sig) (name : String) (j : Json) (_file : String := "") :
    Sig × Onto × AomRead := Id.run do
  let mut g := g0
  let base := s!"urn:meta-ontology:{name}/"
  let mut o : Onto := { name := name, style := "auto-ontology-mcp" }
  let mut rules : Array RuleRec := #[]
  let mut cons : Array Rule := #[]
  let mut unread : Array String := #[]
  let mut decls : Array Decl := #[]
  let mut relLines : Array String := #[]
  let terms := jArr j "terms"
  -- pass 1: classes
  let mut byName : Std.HashMap String Nat := {}
  let mut byKey : Std.HashMap String Nat := {}
  let mut byTable : Std.HashMap String (String × Nat) := {}
  for t in terms do
    let tn := trimWs ((jStr t "name").getD "")
    if tn.isEmpty then
      unread := unread.push "a term without a name"
      continue
    if byName.contains tn then continue
    let (g1, cid) := g.termId (base ++ tn) name tn
    g := g1
    let tx := (jStr t "description").getD ""
    g := g.setTerm cid fun x => { x with onto := name, kind := .cls, text := takeS tx 400,
                                         store := (jStr t "table").getD "" }
    let own := nameKey tn
    let ks := (AomExport.strs t "synonyms").foldl (fun (acc : Array String) s =>
      let k := nameKey s
      if k.isEmpty || k == own || acc.contains k then acc else acc.push k) #[]
    if !ks.isEmpty then g := { g with labelKeys := g.labelKeys.insert cid ks }
    o := { o with terms := o.terms.push cid }
    byName := byName.insert tn cid
    if !byKey.contains own then byKey := byKey.insert own cid
    if let some tb := nonEmptyStr (jStr t "table") then
      if !byTable.contains tb then byTable := byTable.insert tb (tn, cid)
  let cls (s : String) : Option Nat := byName.get? (trimWs s) <|> byKey.get? (nameKey s)
  let propIri (tn pn : String) : String := base ++ tn ++ "." ++ pn
  let mut colIds : Std.HashMap (String × String) Nat := {}
  -- pass 2: rules of each term and its columns
  for t in terms do
    let tn := trimWs ((jStr t "name").getD "")
    let some cid := byName.get? tn | continue
    let on := t.getObjValD "ontology"
    for p in AomExport.strs on "subclass_of" do
      match cls p with
      | some pid => rules := rules.push ⟨.sub cid pid, name⟩
      | none =>
        if AomExport.isIriLike p then decls := decls.push { src := cid, dstIri := p, rel := .narrower, declBy := name }
        else unread := unread.push s!"{tn}: subclass of {p}, which is not a term of the export"
    for d in AomExport.strs on "disjoint_with" do
      match cls d with
      | some did => rules := rules.push ⟨.disj cid did, name⟩
      | none => unread := unread.push s!"{tn}: disjoint with {d}, which is not a term of the export"
    for s in AomExport.strs on "same_as" do
      match cls s with
      | some sid => rules := rules ++ #[⟨.sub cid sid, name⟩, ⟨.sub sid cid, name⟩]
      | none =>
        if AomExport.isIriLike s then decls := decls.push { src := cid, dstIri := s, rel := .same, declBy := name }
        else unread := unread.push s!"{tn}: same as {s}, which is not a term of the export"
    if let some iri := nonEmptyStr (jStr on "iri") then
      decls := decls.push { src := cid, dstIri := iri, rel := .same, declBy := name, viaIri := true }
    if (on.getObjVal? "cardinality").isOk then
      unread := unread.push s!"{tn}: cardinality on a term (no property to bound)"
    if (on.getObjVal? "enum").isOk then
      unread := unread.push s!"{tn}: enum on a term (no property to bound)"
    if (on.getObjVal? "unit").isOk then
      unread := unread.push s!"{tn}: unit on a term (no property to measure)"
    match on.getObjValD "constraints" with
    | .null => pure ()
    | .arr a => if !a.isEmpty then unread := unread.push s!"{tn}: {a.size} free-form constraints"
    | .obj kv => if !kv.isEmpty then unread := unread.push s!"{tn}: free-form constraints"
    | .str s => if !(trimWs s).isEmpty then unread := unread.push s!"{tn}: free-form constraints"
    | _ => unread := unread.push s!"{tn}: free-form constraints"
    let spec := t.getObjValD "spec"
    let mut keyCols : Array String := AomExport.strs spec "keys"
    -- a term-level key names the key columns
    match on.getObjValD "key" with
    | .bool _ => unread := unread.push s!"{tn}: key true on a term (no column named)"
    | _ => keyCols := keyCols ++ (AomExport.strs on "key").filter (!keyCols.contains ·)
    let colProp (g : Sig) (cn : String) : Sig × Nat :=
      let (g1, pid) := g.termId (propIri tn cn) name (tn ++ "." ++ cn)
      (g1.setTerm pid fun x => { x with onto := name, kind := if x.kind == .prop then .prop else .data }, pid)
    for c in jArr spec "columns" do
      let cn := trimWs ((jStr c "name").getD "")
      if cn.isEmpty then
        unread := unread.push s!"{tn}: a column without a name"
        continue
      let (g1, pid) := colProp g cn
      g := g1
      if !colIds.contains (tn, cn) then
        colIds := colIds.insert (tn, cn) pid
        o := { o with terms := o.terms.push pid }
        rules := rules.push ⟨.dom pid cid, name⟩
      -- the column's rules sit beside its other keys, or under `ontology`
      let co := c.getObjValD "ontology"
      let get (k : String) : Json := match c.getObjVal? k with
        | .ok v => v
        | .error _ => co.getObjValD k
      if jBool c "required" == some true then
        rules := rules.push ⟨.minCard cid pid 1, name⟩
        cons := cons.push (.minCard cid pid 1)
      let isKey := match get "key" with
        | .bool b => b
        | .null => false
        | _ => true
      if isKey && !keyCols.contains cn then keyCols := keyCols.push cn
      let ev := ((jArr c "enum_values") ++ (match get "enum" with | .arr a => a | _ => #[])).filterMap AomExport.enumText
      let ev := ev.foldl (fun (acc : Array String) v => if acc.contains v then acc else acc.push v) #[]
      if !ev.isEmpty then rules := rules.push ⟨.enum pid ev.toList, name⟩
      let card := get "cardinality"
      if let some n := AomExport.natOf card "min" then
        if n > 0 then
          rules := rules.push ⟨.minCard cid pid n, name⟩
          cons := cons.push (.minCard cid pid n)
      if let some n := AomExport.natOf card "max" then
        rules := rules.push ⟨.maxCard cid pid n, name⟩
        cons := cons.push (.maxCard cid pid n)
      if let some u := nonEmptyStr (get "unit").getStr?.toOption then
        rules := rules.push ⟨.unit pid u, name⟩
      let colRef (s : String) : Option String :=
        -- `Term.column`, or a column of the same term
        match s.splitOn "." with
        | [a, b] => if (cls a).isSome then some s!"{(g.term ((cls a).get!)).name}.{trimWs b}" else none
        | [b] => some s!"{tn}.{trimWs b}"
        | _ => none
      let colOf (g : Sig) (s : String) : Option Nat := (colRef s).bind fun r => g.lookup (base ++ r)
      let w := Json.mkObj [("x", get "subclass_of")]
      for p in AomExport.strs w "x" do
        match colOf g p with
        | some q => rules := rules.push ⟨.subProp pid q, name⟩
        | none => unread := unread.push s!"{tn}.{cn}: subproperty of {p}, which is not a column of the export"
      let w := Json.mkObj [("x", get "disjoint_with")]
      for p in AomExport.strs w "x" do
        match colOf g p with
        | some q => rules := rules.push ⟨.disjProp pid q, name⟩
        | none => unread := unread.push s!"{tn}.{cn}: disjoint with {p}, which is not a column of the export"
      let w := Json.mkObj [("x", get "same_as")]
      for p in AomExport.strs w "x" do
        match colOf g p with
        | some q => rules := rules ++ #[⟨.subProp pid q, name⟩, ⟨.subProp q pid, name⟩]
        | none => unread := unread.push s!"{tn}.{cn}: same as {p}, which is not a column of the export"
    for k in keyCols do
      let (g1, pid) := colProp g k
      g := g1
      if !colIds.contains (tn, k) then
        colIds := colIds.insert (tn, k) pid
        o := { o with terms := o.terms.push pid }
        rules := rules.push ⟨.dom pid cid, name⟩
      rules := rules.push ⟨.key cid pid, name⟩
  -- term relations
  for r in jArr j "term_relations" do
    let s := trimWs ((jStr r "source").getD "")
    let rel := trimWs ((jStr r "relation").getD "")
    let tg := trimWs ((jStr r "target").getD "")
    match cls s, cls tg with
    | some a, some b =>
      match rel.toLower with
      | "is_a" | "subclass_of" =>
        rules := rules.push ⟨.sub a b, name⟩
        relLines := relLines.push s!"{s} {rel} {tg} as sub"
      | "same_as" =>
        rules := rules ++ #[⟨.sub a b, name⟩, ⟨.sub b a, name⟩]
        relLines := relLines.push s!"{s} {rel} {tg} as sub both ways"
      | "disjoint_with" =>
        rules := rules.push ⟨.disj a b, name⟩
        relLines := relLines.push s!"{s} {rel} {tg} as disj"
      | _ => unread := unread.push s!"term relation {s} {rel} {tg}: a verb between two terms, not a class rule"
    | _, _ =>
      let miss := if (cls s).isNone then s else tg
      unread := unread.push s!"term relation {s} {rel} {tg}: {miss} is not a term of the export"
  -- relationships: joins between columns of two tables
  let colOfRef (ref : String) : Option (String × String) :=
    match ref.splitOn "." with
    | [tb, c] => some (trimWs tb, trimWs c)
    | _ => none
  for r in jArr j "relationships" do
    let st := ((jStr r "status").getD "accepted").toLower
    let src := (jStr r "source").getD ""
    let tgt := (jStr r "target").getD ""
    if st == "rejected" then continue
    if st != "accepted" then
      unread := unread.push s!"relationship {src} -> {tgt}: status {st}, not accepted"
      continue
    match colOfRef src, colOfRef tgt with
    | some (stb, sc), some (ttb, _) =>
      match byTable.get? stb, byTable.get? ttb with
      | some (stn, sid), some (_, tid) =>
        let (g1, pid) := g.termId (propIri stn sc) name (stn ++ "." ++ sc)
        g := g1.setTerm pid fun x => { x with onto := name, kind := .prop }
        if !colIds.contains (stn, sc) then
          colIds := colIds.insert (stn, sc) pid
          o := { o with terms := o.terms.push pid }
        let rr : Array Rule := #[.dom pid sid, .rng pid tid]
        let card := normCard ((jStr r "cardinality").getD "")
        let mut rr := rr
        if card == "many_to_one" || card == "one_to_one" then rr := rr.push (.maxCard sid pid 1)
        if card == "one_to_many" || card == "one_to_one" then
          let (g2, qid) := g.termId ("_aux:inv:" ++ iriKey (propIri stn sc)) name ("inverse of " ++ stn ++ "." ++ sc)
          g := g2
          rr := rr ++ #[.inv pid qid, .maxCard tid qid 1]
        else if !(card == "many_to_one" || card == "many_to_many" || card.isEmpty) then
          unread := unread.push s!"relationship {src} -> {tgt}: cardinality {card}"
        for x in rr do
          if !rules.any (·.rule == x) then rules := rules.push ⟨x, name⟩
          match x with
          | .maxCard .. => cons := cons.push x
          | _ => pure ()
      | _, _ =>
        let miss := if (byTable.get? stb).isNone then stb else ttb
        unread := unread.push s!"relationship {src} -> {tgt}: table {miss} has no term"
    | _, _ => unread := unread.push s!"relationship {src} -> {tgt}: not <table>.<column>"
  -- known entities are cases, less the retired ones
  let mut retiredKeys : Std.HashSet (String × String) := {}
  for e in jArr j "retired_entities" do
    retiredKeys := retiredKeys.insert (nameKey ((jStr e "type").getD ""), trimWs ((jStr e "name").getD ""))
  let mut nRetired := 0
  let mut seen : Std.HashSet (Nat × String) := {}
  for e in jArr j "known_entities" do
    let ty := (jStr e "type").getD ""
    let nm := trimWs ((jStr e "name").getD "")
    if nm.isEmpty then
      unread := unread.push s!"known entity of type {ty} without a name"
      continue
    if retiredKeys.contains (nameKey ty, nm) then
      nRetired := nRetired + 1
      continue
    match cls ty with
    | some cid =>
      if seen.contains (cid, nm) then continue
      seen := seen.insert (cid, nm)
      let (g1, ii) := g.indId s!"key:{nm}"
      g := g1
      rules := rules.push ⟨.isA ii cid, name⟩
      o := { o with cases := o.cases.push { key := nm, cls := cid, onto := name } }
    | none => unread := unread.push s!"known entity {nm}: type {ty} is not a term of the export"
  let consU := cons.foldl (fun (acc : Array Rule) r => if acc.contains r then acc else acc.push r) #[]
  o := { o with rules := rules, unread := unread, decls := decls, constraintRules := consU,
                retired := (nRetired, 0, 0) }
  return (g, o, { relLines := relLines })

end MetaOntology
