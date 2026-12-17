import MetaOntology.Engine.Conversion

/-!
# Checking Ontology Anything's `loss_report` (MOL-122)

Ontology Anything writes one `loss_report` per output format: per feature, how
many items the format kept of how many the run had. `meta-ontology oa-loss
<run>` checks those claims. A run folder holds one run's outputs of the same IR:

| File | Read as |
|---|---|
| `property_graph.json` | the reference (Ontology Anything's own contract) |
| `turtle.ttl`, `json_ld.jsonld` | RDF, by our Turtle and JSON-LD readers |
| `neo4j_csv/schema.ogs.json` | the Neo4j OGS model, by our OGS reader (the CSV files are not read) |
| `loss_report/<format>.json` | the report Ontology Anything printed for that format |

Each output is read beside the reference into one rule model and aligned with
`Conversion.prepare` (terms by IRI, else by name key). Internal terms (the
inverse an asymmetric relation needs, the links of a long chain) are matched by
the reference rules they stand in, and individuals by their key values (the
property_graph reader names a thing by its type's keys; RDF by its IRI).

| Feature | Items (from the reference) | Kept when |
|---|---|---|
| `inheritance` | `subclass_of` of entity and relation types: `sub`, `subProp` | the rule follows from the output's rules (judge, kernel-checked) |
| `disjoint_with` | entity types with `disjoint_with`: `disj` per pair | the same |
| `property_disjoint_with` | relation types with `disjoint_with`: `disjProp` | the same rule |
| `symmetric`, `transitive`, `inverse_of` | constraints: `symm`, `trans`, `inv` | property closure |
| `asymmetric` | `irrefl p`, `inv q p`, `disjProp p q` (q internal) | all three |
| `property_chain` | `subProp` (one link), `chain` (two), internal links (more) | all of them |
| `facts` | current entities and relations: `isA`, `edge`, key `attr` | class and property closure over the output's facts |
| `fact_status` | superseded and retracted facts | the output does not read the fact as current |
| `temporal_intervals` | facts with `valid_from`, `valid_until`, `as_of` or `at` | the fact's node or `rdf:Statement` carries every value under its key |
| `provenance_evidence` | distinct quotes of each fact | the fact's node or statement carries the quote, directly or one blank node away |
| `held_facts` | `held[]` | a node carries the held relation's type and both end names |

A status is read the way RDF reads it: a node that carries Ontology Anything's
`factStatus` / `fact_status` is retired with its facts (an OA-aware reader can
tell), but a triple asserted on its own is current whatever a reified
`rdf:Statement` about it says: RDF has no way to take an asserted triple back.

The claim for a feature is the report's own `kept`/`total` where it has one,
else `total` of `total` for a feature in `preserved_features`, `total - count`
for one in `losses`, and none otherwise; `facts` is claimed kept only by
`lossless: true`. For `neo4j_csv`, the `ogs` section's `native` counts (the
items in Neo4j's own fields) are compared too. A verdict is `agree`, `claimed
kept, found lost`, `claimed lost, found kept`, `total differs`, `not claimed` or
`not compared` (a feature this reader cannot see, such as source locators,
whose text is Ontology Anything's own).
-/

namespace MetaOntology

namespace OaLoss

open Lean

/-- The outputs read beside the reference: `loss_report` format and file. -/
def outputs : Array (String × String) :=
  #[("turtle", "turtle.ttl"), ("json_ld", "json_ld.jsonld"), ("neo4j_csv", "neo4j_csv/schema.ogs.json")]

def temporalKeys : List String := ["valid_from", "valid_until", "as_of", "at"]

/-- The text of a literal key (`litKey`), without its language or datatype. -/
def litPlain (v : String) : String :=
  let sep := String.singleton (Char.ofNat 31)
  let body := if v.startsWith sep then
      match v.splitOn (sep ++ "1") with
      | _ :: rest@(_ :: _) => (sep ++ "1").intercalate rest
      | _ => v
    else v
  trimWs (body.replace (sep ++ "0") sep)

/-- Apply `f` to every individual of a rule. -/
def mapInds (f : Nat → Nat) : Rule → Rule
  | .isA i a => .isA (f i) a | .notA i a => .notA (f i) a
  | .edge p i j => .edge p (f i) (f j) | .attr p i v => .attr p (f i) v
  | .hasVal a p i => .hasVal a p (f i) | .hasValRev a p i => .hasValRev a p (f i)
  | .oneOf a is => .oneOf a (is.map f) | .diffInd i j => .diffInd (f i) (f j)
  | r => r

def isFact : Rule → Bool
  | .isA .. | .notA .. | .edge .. | .attr .. => true
  | _ => false

def factInds : Rule → List Nat
  | .isA i _ | .notA i _ | .attr _ i _ => [i]
  | .edge _ i j => [i, j]
  | _ => []

/-- Internal terms of the output matched to the reference's: an internal term
whose rule, with a reference internal term in its place, is a rule of the
reference (the inverse `inv q p` of an asymmetric `p`, a link of a long chain).
Only one-to-one matches are kept. -/
def alignAux (aux : Nat → Bool) (oAll cAll : Array Rule) : Std.HashMap Nat Nat := Id.run do
  let oAux := oAll.filter (·.terms.any aux)
  let refAux : Std.HashSet Nat := oAux.foldl (fun s r => r.terms.foldl (fun s t => if aux t then s.insert t else s) s) {}
  let oSet : Std.HashSet Rule := oAux.foldl (·.insert ·) {}
  let mut m : Std.HashMap Nat Nat := {}
  let mut taken : Std.HashSet Nat := {}
  for _ in [0:4] do
    for r in cAll do
      if !r.terms.any aux then continue
      let r' := Conversion.mapTerms (fun t => m.getD t t) r
      let un := (r'.terms.filter fun t => aux t && !refAux.contains t).eraseDups
      let [a] := un | continue
      let cands := refAux.toArray.filter fun b =>
        !taken.contains b && oSet.contains (Conversion.mapTerms (fun t => if t == a then b else t) r')
      if cands.size == 1 then
        m := m.insert a cands[0]!
        taken := taken.insert cands[0]!
  return m

/-- Every class above `a` by `sub` rules, `a` included. -/
def supers (up : Std.HashMap Nat (Array Nat)) (a : Nat) : Array Nat := Id.run do
  let mut seen : Std.HashSet Nat := ({} : Std.HashSet Nat).insert a
  let mut todo := #[a]
  let mut out := #[a]
  while !todo.isEmpty do
    let x := todo.back!
    todo := todo.pop
    for y in up.getD x #[] do
      if !seen.contains y then
        seen := seen.insert y; out := out.push y; todo := todo.push y
  return out

/-- The last segment of a property name: `Person.name` → `name`. -/
def propLeaf (n : String) : String := nameKey ((n.splitOn ".").getLast!)

/-- The output's current facts, indexed for the fact checks. -/
structure FactIndex where
  isAs : Std.HashMap Nat (Array Nat) := {}
  edgesFrom : Std.HashMap Nat (Array (Nat × Nat)) := {}
  attrs : Std.HashMap Nat (Array (Nat × String)) := {}
  up : Std.HashMap Nat (Array Nat) := {}
  schema : List Rule := []

def FactIndex.build (rules : Array Rule) (schema : Array Rule) : FactIndex := Id.run do
  let mut fi : FactIndex := { schema := schema.toList }
  for r in schema do
    if let .sub a b := r then fi := { fi with up := fi.up.insert a ((fi.up.getD a #[]).push b) }
  for r in rules do
    match r with
    | .isA i a => fi := { fi with isAs := fi.isAs.insert i ((fi.isAs.getD i #[]).push a) }
    | .edge p i j => fi := { fi with edgesFrom := fi.edgesFrom.insert i ((fi.edgesFrom.getD i #[]).push (p, j)) }
    | .attr p i v => fi := { fi with attrs := fi.attrs.insert i ((fi.attrs.getD i #[]).push (p, litPlain v)) }
    | _ => pure ()
  return fi

/-- A reference fact the output's facts give, by class and property closure. -/
def FactIndex.holds (fi : FactIndex) (g : Sig) : Rule → Bool
  | .isA i a => (fi.isAs.getD i #[]).any fun b => (supers fi.up b).contains a
  | .edge p i j =>
    (fi.edgesFrom.getD i #[]).any (fun (q, j') => j' == j && (propUp fi.schema q).contains p) ||
    (fi.edgesFrom.getD j #[]).any (fun (q, i') => i' == i && (propInv fi.schema q).contains p)
  | .attr p i v =>
    (fi.attrs.getD i #[]).any fun (q, w) => w == litPlain v && propLeaf (g.term q).name == propLeaf (g.term p).name
  | _ => false

/-- One item of a feature and what we found. -/
structure Item where
  text : String
  /-- kept, lost, undecided, not compared -/
  status : String
  deriving Inhabited

/-- One feature of one format: the items we checked and the report's claim. -/
structure Feature where
  name : String
  items : Array Item := #[]
  method : String := ""
  /-- false: this reader cannot see the feature -/
  compared : Bool := true
  note : String := ""
  /-- the report's claim: kept, total, where it says so -/
  claim : Option (Nat × Nat × String) := none
  deriving Inhabited

def Feature.found (f : Feature) : Nat × Nat :=
  let cs := f.items.filter (·.status != "not compared")
  ((cs.filter (·.status == "kept")).size, cs.size)

def Feature.verdict (f : Feature) : String :=
  if !f.compared then "not compared" else
  let (fk, ft) := f.found
  match f.claim with
  | none => if ft == 0 then "nothing to keep" else "not claimed"
  | some (ck, ct, _) =>
    if ck == fk && ct == ft then "agree"
    else if ck > fk then "claimed kept, found lost"
    else if ck < fk then "claimed lost, found kept"
    else "total differs"

def isMismatch (v : String) : Bool :=
  v == "claimed kept, found lost" || v == "claimed lost, found kept" || v == "total differs"

/-- The report's claim on `feature`, given our count of its items. -/
def claimOf (rep : Json) (feature : String) (total : Nat) : Option (Nat × Nat × String) :=
  let keptKey := match feature with
    | "temporal_intervals" => some "temporal" | "inheritance" => some "inheritance"
    | "fact_status" => some "fact_status" | "provenance_evidence" => some "provenance_evidence"
    | "provenance_locators" => some "provenance_locators" | _ => none
  let kept? := keptKey.bind fun k =>
    match (rep.getObjValD k).getObjValAs? Nat "kept", (rep.getObjValD k).getObjValAs? Nat "total" with
    | .ok a, .ok b => some (a, b, s!"{k}: {a} of {b}")
    | _, _ => none
  if feature == "facts" then
    if jBool rep "lossless" == some true then some (total, total, "lossless: true") else none
  else match kept? with
  | some c => some c
  | none =>
    if (jStrs rep "preserved_features").contains feature then some (total, total, "preserved_features")
    else match (jArr rep "losses").find? (jStr · "feature" == some feature) with
      | some l =>
        let n := (l.getObjValAs? Nat "count").toOption.getD 0
        some (total - min n total, total, s!"losses: {n} ({(jStr l "severity").getD ""})")
      | none => none

/-! ## Reading the reference -/

/-- Key value of an entity as the property_graph reader names it (`key:<v>`):
its type's keys (inherited ones included), joined by ` | `. -/
def entityKey (schema : Json) (e : Json) : Option String := Id.run do
  let types := jArr schema "entity_types"
  let find (n : String) := types.find? (jStr · "name" == some n)
  let mut tn := (jStr e "type").getD ""
  let mut ks : Array String := #[]
  for _ in [0:16] do
    let some t := find tn | break
    ks := jStrs t "keys"
    if !ks.isEmpty then break
    let some p := jStr t "subclass_of" | break
    tn := p
  if ks.isEmpty then return none
  let props := e.getObjValD "properties"
  let v := " | ".intercalate (ks.toList.map fun k => jsonText (props.getObjValD k))
  if v.all (· == ' ') || v.isEmpty then none else some v

/-- Distinct quotes of a fact the evidence verifier did not reject. -/
def quotes (f : Json) : Array String :=
  (jArr f "provenance").foldl (fun acc p =>
    match nonEmptyStr (jStr p "evidence") with
    | some q => if jBool p "verified" == some false || acc.contains q then acc else acc.push q
    | none => acc) #[]

/-! ## Reading the output's triples -/

def nodeKey : Node → String
  | .iri s => "i:" ++ s
  | .blank b => "b:" ++ b
  | .lit .. => ""

/-- The output's triples by subject. -/
structure Graph where
  bySubj : Std.HashMap String (Array (String × Node)) := {}
  subjects : Array String := #[]

def Graph.build (ts : Array Triple) : Graph := Id.run do
  let mut g : Graph := {}
  for t in ts do
    let k := nodeKey t.s
    if k.isEmpty then continue
    if !g.bySubj.contains k then g := { g with subjects := g.subjects.push k }
    g := { g with bySubj := g.bySubj.insert k ((g.bySubj.getD k #[]).push (t.p, t.o)) }
  return g

/-- What a node says, directly or one blank node away: (predicate name key, literal text). -/
def Graph.values (g : Graph) (k : String) : Array (String × String) := Id.run do
  let mut out := #[]
  for (p, o) in g.bySubj.getD k #[] do
    match o with
    | .lit v _ _ => out := out.push (nameKey (localName p), trimWs v)
    | .blank b =>
      for (p2, o2) in g.bySubj.getD ("b:" ++ b) #[] do
        if let .lit v _ _ := o2 then out := out.push (nameKey (localName p2), trimWs v)
    | _ => pure ()
  return out

def rdfNs := "http://www.w3.org/1999/02/22-rdf-syntax-ns#"

def Graph.obj (g : Graph) (k p : String) : Option String :=
  (g.bySubj.getD k #[]).findSome? fun (q, o) => if q == p then (match o with | .iri s => some s | _ => none) else none

/-! ## The check of one output -/

structure FormatResult where
  format : String
  file : String
  form : String := ""
  sha256 : String := ""
  report : Json := .null
  features : Array Feature := #[]
  kernelNote : String := ""
  kernelProved : Nat := 0
  unread : Array String := #[]
  /-- why the format was not checked -/
  skipped : String := ""
  deriving Inhabited

/-- Compare one output with the reference. -/
def checkOutput (refF outF : System.FilePath) (format : String) (rep : Json) (refJ : Json)
    (kernelDir : Option System.FilePath) : IO FormatResult := do
  let pr ← Conversion.prepare refF outF
  let aux := pr.sig.isAux
  let auxMap := alignAux aux pr.oAll pr.cAll
  let cAll1 := pr.cAll.map (Conversion.mapTerms fun t => auxMap.getD t t)
  let mut g := pr.sig
  let schema := refJ.getObjValD "schema"
  -- reference terms by name
  let mut clsOf : Std.HashMap String Nat := {}
  let mut propOf : Std.HashMap String Nat := {}
  for t in pr.o.terms do
    let ti := g.term t
    if ti.kind.isClass then clsOf := clsOf.insert ti.name t
    else if ti.kind.isProp then propOf := propOf.insert ti.name t
  -- reference individuals: of the reference's facts, and of its retired facts
  let mut keyOfId : Std.HashMap String Nat := {}
  for e in jArr refJ "entities" do
    if let (some id, some k) := (jStr e "id", entityKey schema e) then
      let (g1, i) := g.indId s!"key:{k}"
      g := g1
      keyOfId := keyOfId.insert id i
  let mut refInds : Std.HashSet Nat := keyOfId.fold (fun s _ i => s.insert i) {}
  for r in pr.oAll do for i in factInds r do refInds := refInds.insert i
  -- output individuals matched to reference ones by their key values
  let mut vals : Std.HashMap Nat (Std.HashSet String) := {}
  for r in cAll1 do
    if let .attr _ i v := r then
      if !refInds.contains i then vals := vals.insert i ((vals.getD i {}).insert (litPlain v))
  let parts (j : Nat) : List String :=
    let n := g.indNames.getD j ""
    if n.startsWith "key:" then ((n.drop 4).toString.splitOn " | ").map trimWs else []
  let refArr := refInds.toArray.qsort (· < ·)
  let mut indMap : Std.HashMap Nat Nat := {}
  for (i, vs) in vals.toArray do
    let cands := refArr.filter fun j => let ps := parts j; !ps.isEmpty && ps.all vs.contains
    if cands.size == 1 then indMap := indMap.insert i cands[0]!
  let cAll2 := cAll1.map (mapInds fun i => indMap.getD i i)
  -- individuals the output marks superseded or retracted (Ontology Anything's vocabulary)
  let mut retiredC : Std.HashSet Nat := {}
  for r in cAll2 do
    if let .attr p i v := r then
      if nameKey (g.term p).name == "factstatus" && ["superseded", "retracted"].contains (litPlain v).toLower then
        retiredC := retiredC.insert i
  let cSchema := cAll2.filter (!isFact ·)
  -- the output's triples: type statements and the annotations of facts
  let (src, _, _) ← readSource outF "oa." {}
  let ts := match src with | .triples _ ts _ => ts | _ => #[]
  let gr := Graph.build ts
  -- `x a C` with `C` a class the file names only in an equivalence or a
  -- superclass (`schema:Person`): the RDF reader keeps types of the file's own
  -- classes, so these facts are read here
  let mut typeFacts : Array Rule := #[]
  for t in ts do
    if t.p != rdfNs ++ "type" then continue
    match t.s, t.o with
    | .iri s, .iri c =>
      match g.inds.get? ("iri:" ++ iriKey s), g.lookup c with
      | some ci, some cid =>
        let r := Rule.isA (indMap.getD ci ci) (pr.alignMap.getD cid cid)
        if !typeFacts.contains r then typeFacts := typeFacts.push r
      | _, _ => pure ()
    | _, _ => pure ()
  let cCur := (cAll2 ++ typeFacts).filter fun r => isFact r && !(factInds r).any retiredC.contains
  let fi := FactIndex.build cCur cSchema
  logLine s!"oa-loss {format}: {pr.oAll.size} reference rules, {cAll2.size} output rules; {auxMap.size} internal terms and {indMap.size} individuals matched, {retiredC.size} individuals marked retired"
  -- the rule features
  let oSet : Std.HashSet Rule := pr.oAll.foldl (·.insert ·) {}
  let has (r : Rule) := oSet.contains r
  let mut expected : Array Rule := #[]
  let mut ruleItems : Array (String × String × Array Rule) := #[]  -- feature, text, rules
  let addItem (fs : Array (String × String × Array Rule)) (f t : String) (rs : Array Rule) := fs.push (f, t, rs)
  for e in jArr schema "entity_types" do
    let n := (jStr e "name").getD ""
    if let some p := jStr e "subclass_of" then
      let rs := match clsOf.get? n, clsOf.get? p with
        | some a, some b => #[Rule.sub a b] | _, _ => #[]
      ruleItems := addItem ruleItems "inheritance" s!"{n} subclass_of {p}" rs
    let ds := jStrs e "disjoint_with"
    if !ds.isEmpty then
      let rs := ds.filterMap fun d => match clsOf.get? n, clsOf.get? d with
        | some a, some b => if has (.disj a b) then some (Rule.disj a b) else some (.disj b a)
        | _, _ => none
      ruleItems := addItem ruleItems "disjoint_with" s!"{n} disjoint_with {ds.toList}" (if rs.size == ds.size then rs else #[])
      for d in ds do
        let rs1 := rs.filter fun r => match r, clsOf.get? d with
          | .disj a b, some x => a == x || b == x | _, _ => false
        ruleItems := addItem ruleItems "ogs:disjoint_with" s!"{n} disjoint_with {d}" rs1
  for r in jArr schema "relation_types" do
    let n := (jStr r "name").getD ""
    if let some p := jStr r "subclass_of" then
      let rs := match propOf.get? n, propOf.get? p with
        | some a, some b => #[Rule.subProp a b] | _, _ => #[]
      ruleItems := addItem ruleItems "inheritance" s!"{n} subclass_of {p}" rs
    let ds := jStrs r "disjoint_with"
    if !ds.isEmpty then
      let rs := ds.filterMap fun d => match propOf.get? n, propOf.get? d with
        | some a, some b => if has (.disjProp a b) then some (Rule.disjProp a b) else some (.disjProp b a)
        | _, _ => none
      ruleItems := addItem ruleItems "property_disjoint_with" s!"{n} disjoint_with {ds.toList}" (if rs.size == ds.size then rs else #[])
      for d in ds do
        let rs1 := rs.filter fun x => match x, propOf.get? d with
          | .disjProp a b, some y => a == y || b == y | _, _ => false
        ruleItems := addItem ruleItems "ogs:disjoint_with" s!"{n} disjoint_with {d}" rs1
    if !(jArr r "key_columns").isEmpty then
      ruleItems := addItem ruleItems "composite_keys" s!"{n} key_columns" #[]
  for c in jArr schema "constraints" do
    let kn := oaKindNorm ((jStr c "kind").getD "")
    let tn := (jStr c "target").getD ""
    let ps := c.getObjValD "params"
    let some p := propOf.get? tn | continue
    let feat := if kn == "symmetric" || kn == "transitive" || kn == "asymmetric" then kn
      else if ["inverse_of", "inverse", "inverseof", "inverse_relation"].contains kn then "inverse_of"
      else if kn == "property_chain" || kn == "chain" then "property_chain" else ""
    if feat.isEmpty then continue
    let rs : Array Rule := match feat with
      | "symmetric" => #[.symm p]
      | "transitive" => #[.trans p]
      | "inverse_of" =>
        let other := nonEmptyStr (jStr ps "relation") <|> (match ps with | .str x => nonEmptyStr (some x) | _ => none)
        match other.bind propOf.get? with
        | some q => if has (.inv p q) then #[.inv p q] else #[.inv q p]
        | none => #[]
      | "asymmetric" =>
        match pr.oAll.findSome? (fun r => match r with
            | .inv q p' => if p' == p && aux q && has (.disjProp p q) then some q else none
            | _ => none) with
        | some q => #[.irrefl p, .inv q p, .disjProp p q]
        | none => #[]
      | _ =>
        -- the chain rules whose result is `p`, through the internal links of a long chain
        Id.run do
          let mut want : Std.HashSet Nat := ({} : Std.HashSet Nat).insert p
          let mut out : Array Rule := #[]
          for _ in [0:8] do
            for r in pr.oAll do
              match r with
              | .chain a b t =>
                if want.contains t && !out.contains r then
                  out := out.push r
                  if aux a then want := want.insert a
                  if aux b then want := want.insert b
              | .subProp a t =>
                if t == p && (jArr ps "chain").size == 1 && !out.contains r && !aux a then out := out.push r
              | _ => pure ()
          return out
    ruleItems := addItem ruleItems feat s!"{tn} {feat}{if ps.isNull then "" else " " ++ ps.compress}" rs
    ruleItems := addItem ruleItems "ogs:constraints" s!"{tn} {feat}" rs
  for (_, _, rs) in ruleItems do
    for r in rs do if has r && !expected.contains r then expected := expected.push r
  let (g2, rows) := Conversion.compareSide g "original" expected pr.oAll cSchema aux 0
  g := g2
  let mut kernelNote := ""
  let mut kernelProved := 0
  let mut rows := rows
  if let some dir := kernelDir then
    let res0 : Conversion.Result := { (default : Conversion.Result) with rows := rows }
    let res ← Conversion.runKernel res0 (dir / format) pr.oAll cSchema
    rows := res.rows
    kernelNote := res.kernelNote
    kernelProved := res.kernelProved + res.kernelRefuted
  let statusOf (r : Rule) : String :=
    match rows.find? (·.rule == r) with
    | some row => if row.status == "preserved" then "kept" else if row.status == "lost" then "lost" else "undecided"
    | none =>
      -- the tie of an internal term (`inv q p` of an asymmetric `p`) is no row of its own
      if expected.contains r then (if Conversion.followsByRule cSchema.toList r then "kept" else "lost")
      else "not compared"
  let methodOf (rs : Array Rule) : String :=
    let ls := rs.filterMap fun r => (rows.find? (·.rule == r)).map Conversion.level
    if ls.isEmpty then "" else ", ".intercalate ls.toList.eraseDups
  let mut feats : Array Feature := #[]
  let featNames := #["inheritance", "disjoint_with", "property_disjoint_with", "symmetric", "transitive",
    "inverse_of", "asymmetric", "property_chain", "composite_keys"]
  for fname in featNames do
    let its := ruleItems.filter (·.1 == fname)
    if its.isEmpty then continue
    let mut items : Array Item := #[]
    let mut methods : Array String := #[]
    for (_, t, rs) in its do
      let st := if rs.isEmpty || !rs.all has then "not compared"
        else if rs.all (statusOf · == "kept") then "kept"
        else if rs.any (statusOf · == "lost") then "lost" else "undecided"
      items := items.push { text := t, status := st }
      let m := methodOf rs
      if !m.isEmpty && !methods.contains m then methods := methods.push m
    let compared := fname != "composite_keys"
    let how := ", ".intercalate methods.toList
    let why := if compared then "" else "no rule in our model carries the column pairs of a foreign key"
    feats := feats.push { name := fname, items := items, method := how, compared := compared, note := why }
  -- facts
  let isOgs := format == "neo4j_csv"
  let noFacts := "the CSV files are not read; schema.ogs.json carries no facts"
  let defs := pr.oAll ++ cAll2
  let say (r : Rule) := Conversion.ruleSentence g defs aux r
  let fItems := (pr.oAll.filter isFact).map fun r =>
    { text := say r, status := if fi.holds g r then "kept" else "lost" : Item }
  feats := feats.push { name := "facts", items := fItems, method := "class and property closure", compared := !isOgs, note := if isOgs then noFacts else "" }
  -- fact status: a retired fact of the reference must not read as current
  let mut stItems : Array Item := #[]
  for e in jArr refJ "entities" do
    if (jStr e "status").isNone then continue
    let tn := (jStr e "type").getD ""
    match (jStr e "id").bind keyOfId.get?, clsOf.get? tn with
    | some i, some a =>
      let r := Rule.isA i a
      stItems := stItems.push { text := s!"{say r} ({(jStr e "status").getD ""})", status := if fi.holds g r then "lost" else "kept" }
    | _, _ => stItems := stItems.push { text := s!"entity {(jStr e "id").getD ""} ({(jStr e "status").getD ""})", status := "not compared" }
  for rel in jArr refJ "relations" do
    if (jStr rel "status").isNone then continue
    let tn := (jStr rel "type").getD ""
    match (jStr rel "source_id").bind keyOfId.get?, (jStr rel "target_id").bind keyOfId.get?, propOf.get? tn with
    | some i, some j, some p =>
      let r := Rule.edge p i j
      stItems := stItems.push { text := s!"{say r} ({(jStr rel "status").getD ""})", status := if fi.holds g r then "lost" else "kept" }
    | _, _, _ => stItems := stItems.push { text := s!"relation {(jStr rel "id").getD ""} ({(jStr rel "status").getD ""})", status := "not compared" }
  let stNote := "RDF reads a triple asserted on its own as current; a status on a reified rdf:Statement about it does not take it back. A node that carries factStatus is read as retired with its facts."
  feats := feats.push { name := "fact_status", items := stItems, method := "class and property closure over current facts", compared := !isOgs, note := if isOgs then noFacts else stNote }
  -- annotations: temporal qualifiers, quotes and held facts, on the output's triples
  -- output nodes by the reference individual they stand for
  let mut nodesOf : Std.HashMap Nat (Array String) := {}
  for k in gr.subjects do
    if !k.startsWith "i:" then continue
    match g.inds.get? ("iri:" ++ iriKey (k.drop 2).toString) with
    | some ci => let j := indMap.getD ci ci; nodesOf := nodesOf.insert j ((nodesOf.getD j #[]).push k)
    | none => pure ()
  -- reified statements: (source, target, property, node)
  let mut stmts : Array (Nat × Nat × Nat × String) := #[]
  for k in gr.subjects do
    match gr.obj k (rdfNs ++ "subject"), gr.obj k (rdfNs ++ "predicate"), gr.obj k (rdfNs ++ "object") with
    | some s, some p, some o =>
      match g.inds.get? ("iri:" ++ iriKey s), g.inds.get? ("iri:" ++ iriKey o), g.lookup p with
      | some si, some oi, some pid =>
        let pid := pr.alignMap.getD pid pid
        stmts := stmts.push (indMap.getD si si, indMap.getD oi oi, pid, k)
      | _, _, _ => pure ()
    | _, _, _ => pure ()
  let factNodes (f : Json) (isRel : Bool) : Option (Array String) :=
    if !isRel then (jStr f "id").bind keyOfId.get? |>.map (nodesOf.getD · #[])
    else match (jStr f "source_id").bind keyOfId.get?, (jStr f "target_id").bind keyOfId.get?, propOf.get? ((jStr f "type").getD "") with
      | some i, some j, some p =>
        some (stmts.filterMap fun (s, o, q, k) => if s == i && o == j && (q == p || (propUp fi.schema q).contains p) then some k else none)
      | _, _, _ => none
  let mut tItems : Array Item := #[]
  let mut qItems : Array Item := #[]
  for (arr, isRel) in [(jArr refJ "entities", false), (jArr refJ "relations", true)] do
    for f in arr do
      let name := s!"{if isRel then "relation" else "entity"} {(jStr f "id").getD ""}"
      let nodes? := factNodes f isRel
      let vs : Array (String × String) := match nodes? with
        | some ns => ns.foldl (fun acc k => acc ++ gr.values k) #[]
        | none => #[]
      let props := f.getObjValD "properties"
      let tks := temporalKeys.filter fun k => match props.getObjValD k with | .null => false | _ => true
      if !tks.isEmpty then
        let ok := tks.all fun k => vs.contains (nameKey k, trimWs (jsonText (props.getObjValD k)))
        tItems := tItems.push { text := s!"{name}: {tks}", status := if nodes?.isNone then "not compared" else if ok then "kept" else "lost" }
      for q in quotes f do
        qItems := qItems.push { text := s!"{name}: \"{q}\"", status := if nodes?.isNone then "not compared" else if vs.any (·.2 == q) then "kept" else "lost" }
  let triplesNote := "schema.ogs.json carries no facts"
  feats := feats.push { name := "temporal_intervals", items := tItems, method := "values on the fact's node or rdf:Statement", compared := !isOgs, note := if isOgs then triplesNote else "" }
  feats := feats.push { name := "provenance_evidence", items := qItems, method := "quotes on the fact's node or rdf:Statement, or one blank node away", compared := !isOgs, note := if isOgs then triplesNote else "" }
  feats := feats.push { name := "provenance_locators", compared := false, note := "a locator's text (`chunk 0`, `line 3`) is Ontology Anything's own; JSON formats write its fields instead" }
  let mut hItems : Array Item := #[]
  for h in jArr refJ "held" do
    let want := [(jStr h "type").getD "", (jStr h "source_name").getD "", (jStr h "target_name").getD ""]
    let ok := gr.subjects.any fun k => let vs := (gr.values k).map (·.2); want.all vs.contains
    hItems := hItems.push { text := s!"held {(jStr h "type").getD ""}: {(jStr h "name").getD ""}", status := if ok then "kept" else "lost" }
  feats := feats.push { name := "held_facts", items := hItems, method := "a node with the relation type and both end names", compared := !isOgs, note := if isOgs then triplesNote else "" }
  if isOgs then
    let ogsNote := "our OGS reader reads Neo4j's own fields and lists every `extensions` block as unread, since Neo4j does not read `extensions.custom`."
    feats := feats.map fun f => if f.compared && f.note.isEmpty then { f with note := ogsNote } else f
  -- claims
  feats := feats.map fun f =>
    let (_, t) := f.found
    if f.name.startsWith "ogs:" then f else { f with claim := claimOf rep f.name t }
  -- the `ogs` section of `neo4j_csv`: Neo4j's own fields against our reading of them
  if isOgs then
    let ogsFeats := jArr (rep.getObjValD "ogs") "features"
    let native (n : String) : Option (Nat × Nat × String) :=
      (ogsFeats.find? (jStr · "feature" == some n)).bind fun x =>
        match x.getObjValAs? Nat "native", x.getObjValAs? Nat "total" with
        | .ok a, .ok b => some (a, b, s!"ogs.features {n}: native {a} of {b}")
        | _, _ => none
    let mk (fs : Array Feature) (f : String) (its : Array Item) : Array Feature :=
      fs.push { name := s!"ogs_native:{f}", items := its, method := "Neo4j's own fields, read by our OGS reader", claim := native f }
    let inh := (feats.find? (·.name == "inheritance")).map (·.items) |>.getD #[]
    let entInh := inh.filter fun it => (jArr schema "entity_types").any fun e =>
      (jStr e "subclass_of").isSome && it.text.startsWith ((jStr e "name").getD "" ++ " subclass_of")
    let relInh := inh.filter fun it => !entInh.any (·.text == it.text)
    let one (fname : String) := ruleItems.filter (·.1 == fname) |>.map fun (_, t, rs) =>
      ({ text := t, status := if rs.isEmpty || !rs.all has then "not compared"
          else if rs.all (statusOf · == "kept") then "kept" else if rs.any (statusOf · == "lost") then "lost" else "undecided" } : Item)
    if (native "inheritance").isSome then feats := mk feats "inheritance" entInh
    if (native "relation_inheritance").isSome then feats := mk feats "relation_inheritance" relInh
    if (native "disjoint_with").isSome then feats := mk feats "disjoint_with" (one "ogs:disjoint_with")
    if (native "constraints").isSome then feats := mk feats "constraints" (one "ogs:constraints")
  let src := pr.ws.sources.find? (fun s => s.file.endsWith (outF.fileName.getD "")) |>.getD default
  return { format, file := outF.toString, form := src.form, sha256 := src.sha256, report := rep, features := feats, kernelNote, kernelProved, unread := pr.c.unread }

/-! ## The run -/

def itemsJson (its : Array Item) (st : String) : Json :=
  Json.arr ((its.filter (·.status == st)).map (Json.str ·.text))

def Feature.toJson (f : Feature) : Json :=
  let (k, t) := f.found
  Json.mkObj ([("feature", Json.str f.name), ("verdict", Json.str f.verdict),
    ("claimed", match f.claim with
      | some (a, b, src) => Json.mkObj [("kept", Lean.toJson a), ("total", Lean.toJson b), ("from", Json.str src)]
      | none => Json.null),
    ("found", if f.compared then Json.mkObj [("kept", Lean.toJson k), ("total", Lean.toJson t)] else Json.null),
    ("method", Json.str f.method)] ++
    (if f.note.isEmpty then [] else [("note", Json.str f.note)]) ++
    (if f.compared then [("lost", itemsJson f.items "lost"), ("kept", itemsJson f.items "kept"),
      ("undecided", itemsJson f.items "undecided"), ("not_compared", itemsJson f.items "not compared")] else []))

def reproName (format feature : String) : String :=
  s!"{format}-{feature.replace ":" "-"}"

/-- Check every output of a run folder. Returns the report and the number of mismatches. -/
def run (dir : System.FilePath) (kernelDir : Option System.FilePath) : IO (Json × Nat) := do
  let refF := dir / "property_graph.json"
  let refJ ← match ← readJsonFile refF with
    | .ok j => pure j
    | .error e => throw (IO.userError s!"{refF}: {e}")
  let mut results : Array FormatResult := #[]
  for (fmt, file) in outputs do
    let f := dir / file
    let repF := dir / "loss_report" / s!"{fmt}.json"
    if !(← f.pathExists) then
      results := results.push { format := fmt, file := f.toString, skipped := "no output in the run folder" }
      continue
    let rep ← match ← (readJsonFile repF).toBaseIO with
      | .ok (.ok j) => pure (match j.getObjVal? "loss_report" with | .ok r => r | _ => j)
      | _ => pure Json.null
    if rep.isNull then
      results := results.push { format := fmt, file := f.toString, skipped := s!"no loss report at {repF}" }
      continue
    let t0 ← IO.monoMsNow
    let r ← checkOutput refF f fmt rep refJ kernelDir
    logLine s!"oa-loss {fmt}: {(r.features.filter (isMismatch ·.verdict)).size} mismatches in {(← IO.monoMsNow) - t0} ms"
    results := results.push r
  let mut mismatches : Array Json := #[]
  for r in results do
    for f in r.features do
      if isMismatch f.verdict then
        let (k, t) := f.found
        mismatches := mismatches.push (Json.mkObj [
          ("format", Json.str r.format), ("feature", Json.str f.name), ("kind", Json.str f.verdict),
          ("claimed", match f.claim with
            | some (a, b, src) => Json.mkObj [("kept", Lean.toJson a), ("total", Lean.toJson b), ("from", Json.str src)]
            | none => Json.null),
          ("found", Json.mkObj [("kept", Lean.toJson k), ("total", Lean.toJson t)]),
          ("note", Json.str f.note),
          ("lost", itemsJson f.items "lost"), ("kept", itemsJson f.items "kept"),
          ("repro", Json.str (reproName r.format f.name))])
  let count (v : String) := results.foldl (fun n r => n + (r.features.filter (·.verdict == v)).size) 0
  let fmtJ (r : FormatResult) : Json :=
    if !r.skipped.isEmpty then Json.mkObj [("format", Json.str r.format), ("file", Json.str r.file), ("skipped", Json.str r.skipped)]
    else Json.mkObj [
      ("format", Json.str r.format), ("file", Json.str r.file), ("notation", Json.str r.form),
      ("sha256", Json.str r.sha256), ("lossless_claimed", r.report.getObjValD "lossless"),
      ("unread", Json.arr (r.unread.map Json.str)),
      ("kernel", Json.mkObj [("checked", toJson r.kernelProved), ("note", Json.str r.kernelNote)]),
      ("features", Json.arr (r.features.map Feature.toJson))]
  let j := Json.mkObj [
    ("run", Json.str dir.toString),
    ("reference", Json.mkObj [("file", Json.str refF.toString),
      ("contract_version", (refJ.getObjValD "meta").getObjValD "contract_version"),
      ("entities", toJson (jArr refJ "entities").size), ("relations", toJson (jArr refJ "relations").size),
      ("held", toJson (jArr refJ "held").size)]),
    ("agree", toJson (count "agree")),
    ("mismatch_count", toJson mismatches.size),
    ("not_compared", toJson (count "not compared")),
    ("not_claimed", toJson (count "not claimed")),
    ("mismatches", Json.arr mismatches),
    ("formats", Json.arr (results.map fmtJ))]
  return (j, mismatches.size)

end OaLoss

end MetaOntology
