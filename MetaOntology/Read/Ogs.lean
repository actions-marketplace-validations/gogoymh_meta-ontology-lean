import MetaOntology.Read.Relation
import MetaOntology.Read.LinkMl

/-!
# Neo4j Ontology Graph Specification (OGS) reader

Reads a Neo4j ontology model (`https://neo4j.com/docs/ontology-graph-spec/`,
version 1.1.0; YAML through `Yaml.lean`, or JSON) directly into the rule model:

| OGS | Rule |
|---|---|
| node with identifier label `L` (`reference`, else `urn:ogs:<id>:L`) | class term |
| `labels.implied: [I]` | `sub L I` (every node labelled `L` also carries `I`) |
| property `p` (`reference`, else `urn:ogs:<id>:p`) | data property term, shared by the nodes that have it |
| `type` not a `LIST<…>` | `maxCard L p 1` |
| `must_exist`, an `EXISTS` constraint | `minCard L p 1` |
| `key`, a `KEY` constraint of one property | `key L p`, `minCard L p 1`, `maxCard L p 1` |
| `unique`, a `UNIQUE` constraint of one property | `key L p` |
| `one_of` (the same values wherever `p` is) | `enum p vals` |
| relationship type `R` (`reference`, else `urn:ogs:<id>:R`) | object property term |
| its `from` / `to` ends (`node` or `label`) | `dom R F` / `rng R T`; `domAny`/`rngAny` over the entries of one type |
| `from` counts (`count`, `min_count`, `max_count`) | `minCard F R n`, `maxCard F R n` |
| `to` counts | the same on an internal inverse of `R` |
| relationship `properties` | the reified relation of `Relation.lean` |

Cardinalities are constraints. A property type gives no rule (datatypes give
none in any reader). `optional` labels, `pattern`, vector `dimension`, `KEY` or
`UNIQUE` constraints of several properties, counts on one of several entries of
a relationship type, ends that name an unknown node, and every `extensions`
block (`custom`, `indexes`, `display`, `data_source_*`) are listed in `unread`.
-/

namespace MetaOntology

namespace Ogs

open Lean
open LinkMl (members strList natOf)

/-- An OGS model: an object with `nodes` and `relationships` or the OGS schema URL. -/
def isOgs (j : Json) : Bool :=
  match j with
  | .obj _ =>
    let schemaUrl := (jStr j "schema").getD ""
    (j.getObjVal? "nodes").toBool && !(j.getObjVal? "entities").toBool &&
      ((schemaUrl.splitOn "ontology-graph-spec").length > 1 || (j.getObjVal? "relationships").toBool)
  | _ => false

/-- `LIST<T>` → true. -/
def isList (t : String) : Bool := t.startsWith "LIST<" || t.startsWith "LIST OF"

/-- Read an OGS model value. `notes` are the YAML constructs outside the subset. -/
def readOgs (g0 : Sig) (onto : String) (j : Json) (file : String := "") (notes : Array String := #[]) :
    Sig × Onto := Id.run do
  let mut g := g0
  let mut terms : Array Nat := #[]
  let mut rules : Array Rule := #[]
  let mut unread : Array String := notes.map (s!"{file}: YAML " ++ ·)
  let mid := (jStr j "id").getD onto
  let base := s!"urn:ogs:{mid}:"
  let docKeys := ["schema", "version", "id", "name", "description", "nodes", "relationships",
                  "aliases", "label", "labels", "properties", "constraints", "reference", "type",
                  "from", "to", "must_exist", "unique", "key", "one_of", "node", "count",
                  "min_count", "max_count", "identifier", "implied", "properties"]
  for (k, v) in members j do
    if k == "extensions" then
      for (ek, _) in members v do unread := unread.push s!"{file}: model extension {ek} not read"
    else if !docKeys.contains k then unread := unread.push s!"{file}: model field {k} not read"
  let nodes := members (j.getObjValD "nodes")
  -- class terms: identifier labels first, then labels used only as implied or as ends
  let mut clsOf : Std.HashMap String Nat := {}
  let mut labelOfNode : Std.HashMap String String := {}
  for (nid, nv) in nodes do
    let lab := (jStr (nv.getObjValD "labels") "identifier" <|> jStr nv "label").getD nid
    labelOfNode := labelOfNode.insert nid lab
    let iri := (jStr nv "reference").getD (base ++ lab)
    let (g1, c) := g.termId iri onto lab
    g := g1.setTerm c fun x => { x with onto := onto, kind := .cls, text := (jStr nv "description").getD x.text }
    clsOf := clsOf.insert lab c
    terms := terms.push c
  let labelCls (g : Sig) (lab : String) : Sig × Nat :=
    match clsOf.get? lab with
    | some c => (g, c)
    | none =>
      let (g1, c) := g.termId (base ++ lab) onto lab
      (g1.setTerm c fun x => { x with onto := onto, kind := .cls }, c)
  -- property terms (one per property name or reference) and their uses
  let mut propOf : Std.HashMap String Nat := {}
  let mut enumUses : Std.HashMap Nat (Array (List String)) := {}
  for (nid, nv) in nodes do
    let lab := labelOfNode.getD nid nid
    let some c := clsOf.get? lab | continue
    let nodeLabels := nv.getObjValD "labels"
    for i in strList (nodeLabels.getObjValD "implied") do
      let (g1, ic) := labelCls g i
      if !clsOf.contains i then
        clsOf := clsOf.insert i ic
        terms := terms.push ic
      g := g1
      rules := rules.push (.sub c ic)
    for o in strList (nodeLabels.getObjValD "optional") do
      unread := unread.push s!"{file}: node {nid}: optional label {o} not read"
    for (k, v) in members nv do
      if k == "extensions" then
        for (ek, _) in members v do unread := unread.push s!"{file}: node {nid}: extension {ek} not read"
      else if !docKeys.contains k then unread := unread.push s!"{file}: node {nid}: {k} not read"
    for (k, _) in members nodeLabels do
      if k != "identifier" && k != "implied" && k != "optional" then
        unread := unread.push s!"{file}: node {nid}: labels.{k} not read"
    for (pn, pv) in members (nv.getObjValD "properties") do
      let iri := (jStr pv "reference").getD (base ++ pn)
      let (g1, p) := g.termId iri onto pn
      g := g1.setTerm p fun x => { x with onto := onto, kind := .data, text := (jStr pv "description").getD x.text }
      if !propOf.contains iri then
        propOf := propOf.insert iri p
        terms := terms.push p
      let ty := (jStr pv "type").getD "ANY"
      let isKey := jBool pv "key" == some true
      if !isList ty then rules := rules.push (.maxCard c p 1)
      if jBool pv "must_exist" == some true || isKey then rules := rules.push (.minCard c p 1)
      if isKey then
        rules := rules.push (.key c p) |>.push (.maxCard c p 1)
      if jBool pv "unique" == some true then rules := rules.push (.key c p)
      let ov := strList (pv.getObjValD "one_of")
      if !ov.isEmpty then enumUses := enumUses.insert p ((enumUses.getD p #[]).push ov.toList)
      if (jStr pv "pattern").isSome then unread := unread.push s!"{file}: node {nid}: property {pn}: pattern not read"
      if (pv.getObjVal? "dimension").toBool then unread := unread.push s!"{file}: node {nid}: property {pn}: vector dimension not read"
      for (k, v) in members pv do
        if k == "extensions" then
          for (ek, _) in members v do unread := unread.push s!"{file}: node {nid}: property {pn}: extension {ek} not read"
        else if !docKeys.contains k && k != "dimension" && k != "pattern" then
          unread := unread.push s!"{file}: node {nid}: property {pn}: {k} not read"
    -- node constraints
    let pid (pn : String) : Option Nat :=
      let pv := (nv.getObjValD "properties").getObjValD pn
      propOf.get? ((jStr pv "reference").getD (base ++ pn))
    for (cn, cv) in members (nv.getObjValD "constraints") do
      let ps := strList (cv.getObjValD "properties")
      let ids := ps.filterMap pid
      match (jStr cv "type").getD "" with
      | "EXISTS" => for p in ids do rules := rules.push (.minCard c p 1)
      | "UNIQUE" =>
        if ids.size == 1 && ps.size == 1 then rules := rules.push (.key c ids[0]!)
        else unread := unread.push s!"{file}: node {nid}: constraint {cn} (UNIQUE over {ps.size} properties) not read"
      | "KEY" =>
        if ids.size == 1 && ps.size == 1 then
          rules := rules.push (.key c ids[0]!) |>.push (.minCard c ids[0]! 1) |>.push (.maxCard c ids[0]! 1)
        else unread := unread.push s!"{file}: node {nid}: constraint {cn} (KEY over {ps.size} properties) not read"
      | "PROPERTY_TYPE" => pure ()
      | t => unread := unread.push s!"{file}: node {nid}: constraint {cn} of type {t} not read"
      if ids.size != ps.size then unread := unread.push s!"{file}: node {nid}: constraint {cn} names a property the node does not have"
  for (p, uses) in enumUses.toArray.qsort (fun a b => a.1 < b.1) do
    if uses.all (· == uses[0]!) then rules := rules.push (.enum p uses[0]!)
    else unread := unread.push s!"{file}: property {(g.term p).name}: one_of differs between nodes (per-node values not read)"
  -- relationships: one property per type, its ends, counts, and properties
  let rels := members (j.getObjValD "relationships")
  let mut relOf : Std.HashMap String Nat := {}
  let mut entriesOf : Std.HashMap String (Array String) := {}
  for (rid, rv) in rels do
    let ty := (jStr rv "type").getD rid
    entriesOf := entriesOf.insert ty ((entriesOf.getD ty #[]).push rid)
  let endCls (g : Sig) (rid side : String) (e : Json) : Sig × Option Nat × Option String :=
    match jStr e "node" with
    | some n =>
      match labelOfNode.get? n with
      | some lab => match clsOf.get? lab with
        | some c => (g, some c, none)
        | none => (g, none, some s!"{file}: relationship {rid}: {side} node {n} has no class")
      | none => (g, none, some s!"{file}: relationship {rid}: {side} node {n} is not a node of the model")
    | none =>
      match jStr e "label" with
      | some lab => let (g1, c) := labelCls g lab; (g1, some c, none)
      | none => (g, none, none)
  -- (type, from classes, to classes, any end on that side)
  let mut froms : Std.HashMap String (Array Nat × Bool) := {}
  let mut tos : Std.HashMap String (Array Nat × Bool) := {}
  for (rid, rv) in rels do
    let ty := (jStr rv "type").getD rid
    let iri := (jStr rv "reference").getD (base ++ ty)
    let (g1, r) := g.termId iri onto ty
    g := g1.setTerm r fun x => { x with onto := onto, kind := .prop, text := (jStr rv "description").getD x.text }
    if !relOf.contains ty then
      relOf := relOf.insert ty r
      terms := terms.push r
    let r := relOf.getD ty r
    let single := (entriesOf.getD ty #[]).size == 1
    let fromJ := rv.getObjValD "from"
    let toJ := rv.getObjValD "to"
    let (g2, fc, fw) := endCls g rid "from" fromJ
    let (g3, tc, tw) := endCls g2 rid "to" toJ
    g := g3
    for w in fw.toArray ++ tw.toArray do unread := unread.push w
    let (fs, fAny) := froms.getD ty (#[], false)
    froms := froms.insert ty (match fc with | some c => (if fs.contains c then fs else fs.push c, fAny) | none => (fs, true))
    let (ts, tAny) := tos.getD ty (#[], false)
    tos := tos.insert ty (match tc with | some c => (if ts.contains c then ts else ts.push c, tAny) | none => (ts, true))
    -- counts
    let cnt (e : Json) : Option Nat × Option Nat :=
      let c := natOf e "count"
      (c <|> natOf e "min_count", c <|> natOf e "max_count")
    let (fmin, fmax) := cnt fromJ
    let (tmin, tmax) := cnt toJ
    if (fmin.isSome || fmax.isSome) then
      match single, fc with
      | true, some c =>
        if let some n := fmin then if n > 0 then rules := rules.push (.minCard c r n)
        if let some n := fmax then rules := rules.push (.maxCard c r n)
      | _, _ => unread := unread.push s!"{file}: relationship {rid}: from counts on one of several entries of {ty} (or an end with no node) not read"
    if (tmin.isSome || tmax.isSome) then
      match single, tc with
      | true, some c =>
        let (g4, q) := g.termId ("_aux:inv:" ++ iriKey iri) onto s!"inverse of {ty}"
        g := g4
        rules := rules.push (.inv q r)
        if let some n := tmin then if n > 0 then rules := rules.push (.minCard c q n)
        if let some n := tmax then rules := rules.push (.maxCard c q n)
      | _, _ => unread := unread.push s!"{file}: relationship {rid}: to counts on one of several entries of {ty} (or an end with no node) not read"
    -- relationship properties: reified
    let rprops := members (rv.getObjValD "properties")
    if !rprops.isEmpty then
      let required : Std.HashSet String := (members (rv.getObjValD "constraints")).foldl (fun acc (_, cv) =>
        if jStr cv "type" == some "EXISTS" || jStr cv "type" == some "KEY" then
          (strList (cv.getObjValD "properties")).foldl (·.insert ·) acc else acc) {}
      let specs : Array RelPropSpec := rprops.map fun (pn, pv) =>
        { name := pn, required := jBool pv "must_exist" == some true || jBool pv "key" == some true || required.contains pn,
          single := !isList ((jStr pv "type").getD "ANY"), enum := (strList (pv.getObjValD "one_of")).toList,
          text := (jStr pv "description").getD "" }
      let clsName := if single then s!"{ty} relationship" else s!"{ty} relationship ({rid})"
      let (g5, re) := reifyRelation g onto s!"{base}rel/{rid}" clsName (some r)
        #[{ name := "source", type? := fc }, { name := "target", type? := tc }] specs ((jStr rv "description").getD "")
      g := g5
      rules := rules ++ re.rules
      terms := terms ++ re.terms
      for (cn, cv) in members (rv.getObjValD "constraints") do
        let t := (jStr cv "type").getD ""
        if t != "EXISTS" && t != "PROPERTY_TYPE" && !(t == "KEY" && (strList (cv.getObjValD "properties")).size == 1) then
          unread := unread.push s!"{file}: relationship {rid}: constraint {cn} of type {t} not read"
    else if !(members (rv.getObjValD "constraints")).isEmpty then
      unread := unread.push s!"{file}: relationship {rid}: constraints without properties not read"
    for (k, v) in members rv do
      if k == "extensions" then
        for (ek, _) in members v do unread := unread.push s!"{file}: relationship {rid}: extension {ek} not read"
      else if !docKeys.contains k then unread := unread.push s!"{file}: relationship {rid}: {k} not read"
  for (ty, r) in relOf.toArray.qsort (fun a b => a.1 < b.1) do
    let (fs, fAny) := froms.getD ty (#[], true)
    let (ts, tAny) := tos.getD ty (#[], true)
    if !fAny then
      match fs.toList with
      | [c] => rules := rules.push (.dom r c)
      | [] => pure ()
      | cs => rules := rules.push (.domAny r cs)
    if !tAny then
      match ts.toList with
      | [c] => rules := rules.push (.rng r c)
      | [] => pure ()
      | cs => rules := rules.push (.rngAny r cs)
  let mut seen : Std.HashSet Rule := {}
  let mut out : Array RuleRec := #[]
  for r in rules do
    if !seen.contains r then
      seen := seen.insert r
      out := out.push ⟨r, onto⟩
  let o : Onto := { name := onto, style := "neo4j_ogs", files := #[file], terms := terms, rules := out, unread := unread }
  return (g, o.markCardConstraints)

end Ogs

def isOgs := Ogs.isOgs
def readOgs := Ogs.readOgs

end MetaOntology
