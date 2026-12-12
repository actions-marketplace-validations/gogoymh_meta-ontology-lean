import Tests.Fixtures
import Tests.Compile

/-!
# `lake test`

Each test has a fixed name; `scripts/accept.sh` cites these names as evidence.
Compile-time checks (the axioms of the eight theorems, kernel proofs of sample
claims) live in `Tests/Compile.lean` and run when this executable is built.
-/

open MetaOntology Tests
open Lean (Json)

abbrev TestM := ExceptT String IO

def ensure (b : Bool) (msg : String) : TestM Unit := if b then pure () else throw msg

structure TestCase where
  name : String
  run : TestM String

/-! ## Readers (criterion 3) -/

def ruleKey (g : Sig) (r : Rule) : Option String :=
  let n (i : Nat) := (g.term i).name
  match r with
  | .sub a b => some s!"sub {n a} {n b}"
  | .dom p a => some s!"dom {n p} {n a}"
  | .rng p a => some s!"rng {n p} {n a}"
  | .domAny p as => some s!"domAny {n p} {as.map n}"
  | .rngAny p as => some s!"rngAny {n p} {as.map n}"
  | .disj a b => some s!"disj {n a} {n b}"
  | _ => none

def ruleKeys (ws : Workspace) (o : String) : Array String :=
  match ws.ontos.find? (·.name == o) with
  | some on => (on.rules.filterMap (ruleKey ws.sig ·.rule)).qsort (· < ·)
  | none => #[]

def pgJson (types : List (String × Option String)) (rels : List (String × String × String)) : String :=
  (Json.mkObj [
    ("schema", Json.mkObj [
      ("entity_types", Json.arr (types.toArray.map fun (t, sup) =>
        Json.mkObj ([("name", Json.str t), ("keys", Json.arr #[]), ("properties", Json.mkObj [])] ++
          (match sup with | some s => [("subclass_of", Json.str s)] | none => [])))),
      ("relation_types", Json.arr (rels.toArray.map fun (n, s, t) =>
        Json.mkObj [("name", Json.str n), ("source", Json.str s), ("target", Json.str t)])),
      ("constraints", Json.arr #[])]),
    ("entities", Json.arr #[]), ("relations", Json.arr #[])]).compress

def testThreeNotations : TestM String := do
  let S (x : String) := iri s!"https://example.org/s/{x}"
  let owl := ntFile [owlClass (A "Agent"), owlClass (A "Person"), owlClass (A "Org"),
    subOf (A "Person") (A "Agent"), subOf (A "Org") (A "Agent"),
    objProp (A "worksFor"), domOf (A "worksFor") (A "Person"), rngOf (A "worksFor") (A "Org")]
  let sdo := ntFile [typeOf (S "Agent") (iri (rdfsNs ++ "Class")), typeOf (S "Person") (iri (rdfsNs ++ "Class")),
    typeOf (S "Org") (iri (rdfsNs ++ "Class")),
    subOf (S "Person") (S "Agent"), subOf (S "Org") (S "Agent"),
    typeOf (S "worksFor") (iri (rdfNs ++ "Property")),
    tr (S "worksFor") (iri (schemaNs ++ "domainIncludes")) (S "Person"),
    tr (S "worksFor") (iri (schemaNs ++ "rangeIncludes")) (S "Org")]
  let pg := pgJson [("Agent", none), ("Person", some "Agent"), ("Org", some "Agent")] [("worksFor", "Person", "Org")]
  let dir ← mkWs "readers-three" [("ontologies/owl/o.nt", owl), ("ontologies/sdo/o.nt", sdo), ("ontologies/pg/o.json", pg)]
  let ws ← loadWorkspace dir
  let ko := ruleKeys ws "owl"
  let ks := ruleKeys ws "sdo"
  let kp := ruleKeys ws "pg"
  ensure (ko.size == 4) s!"OWL reading has {ko.size} rules: {ko}"
  ensure (ko == ks) s!"OWL {ko} differs from schema.org style {ks}"
  ensure (ko == kp) s!"OWL {ko} differs from property_graph {kp}"
  return s!"the same {ko.size} rules from all three notations: {ko}"

def testAllVsOneOf : TestM String := do
  let S (x : String) := iri s!"https://example.org/s/{x}"
  let owl := ntFile [owlClass (A "Book"), owlClass (A "Film"), objProp (A "title"),
    domOf (A "title") (A "Book"), domOf (A "title") (A "Film")]
  let sdo := ntFile [typeOf (S "Book") (iri (rdfsNs ++ "Class")), typeOf (S "Film") (iri (rdfsNs ++ "Class")),
    typeOf (S "title") (iri (rdfNs ++ "Property")),
    tr (S "title") (iri (schemaNs ++ "domainIncludes")) (S "Book"),
    tr (S "title") (iri (schemaNs ++ "domainIncludes")) (S "Film")]
  let dir ← mkWs "readers-domains" [("ontologies/owl/o.nt", owl), ("ontologies/sdo/o.nt", sdo)]
  let ws ← loadWorkspace dir
  let ko := ruleKeys ws "owl"
  let ks := ruleKeys ws "sdo"
  ensure (ko == #["dom title Book", "dom title Film"]) s!"rdfs:domain twice should read as 'all': {ko}"
  ensure (ks == #["domAny title [Book, Film]"]) s!"domainIncludes twice should read as 'one of': {ks}"
  return s!"'all' reads as {ko}, 'one of' reads as {ks}"

def testContractPropertyGraph : TestM String := do
  let dir ← mkWs "contract-pg" []
  IO.FS.createDirAll (dir / "ontologies" / "example")
  IO.FS.writeFile (dir / "ontologies" / "example" / "pg.json") (← IO.FS.readFile (("contracts" : System.FilePath) / "ontology-anything" / "property_graph.example.json"))
  let ws ← loadWorkspace dir
  let some o := ws.ontos[0]? | throw "the contract copy was not read"
  ensure (o.style == "property_graph") s!"style {o.style}"
  ensure (o.terms.size > 0 && o.rules.size > 0) "no terms or rules read"
  ensure (!(o.unread.any (·.startsWith "unreadable"))) s!"unreadable parts: {o.unread}"
  return s!"contract copy read: {o.terms.size} terms, {o.rules.size} rules, {o.cases.size} cases"

/-! ## Demo (criteria 4, 5, 25) -/

def demoOut : System.FilePath := workRoot / "demo-out"

def runDemoCheck : IO (UInt32 × Json) := do
  if ← demoOut.pathExists then IO.FS.removeDirAll demoOut
  let o ← IO.Process.output { cmd := ((".lake" : System.FilePath) / "build" / "bin" / "meta-ontology").toString,
                              args := #["check", "demo", "--out", demoOut.toString, "--lang", "en"] }
  let j ← match ← readJsonFile (demoOut / "report.json") with
    | .ok j => pure j
    | .error e => throw (IO.userError s!"no report: {e} {o.stderr}")
  return (o.exitCode, j)

def testDemoExpected : TestM String := do
  let (_, j) ← runDemoCheck
  let exp ← readJsonFile (("demo" : System.FilePath) / "expected" / "report.json")
  ensure (j == exp) "the demo report differs from demo/expected/report.json"
  let sums ← IO.FS.readFile (("demo" : System.FilePath) / "vendor" / "SHA256SUMS")
  let readme ← IO.FS.readFile (("demo" : System.FilePath) / "vendor" / "README.md")
  for (f, ver, lic) in [("schemaorg-current-https.nt", "30.1", "CC BY-SA 3.0"), ("index.rdf", "0.99", "CC BY 1.0"),
                        ("dublin_core_terms.nt", "2020-01-20", "CC BY 4.0")] do
    ensure ((sums.splitOn f).length > 1) s!"{f} has no checksum"
    ensure ((readme.splitOn f).length > 1 && (readme.splitOn ver).length > 1 && (readme.splitOn lic).length > 1)
      s!"{f}: version or license missing in demo/vendor/README.md"
  return "check demo/ equals demo/expected/report.json; schema.org, FOAF and DCMI have version, checksum and license"

def testDemoShows : TestM String := do
  let (_, j) ← runDemoCheck
  let sp := jArr j "iri_spellings"
  ensure (sp.any fun s => (jStr s "written").any (·.startsWith "http://schema.org/") &&
    (jStr s "read_as").any (·.startsWith "https://schema.org/")) "no http/https merge reported"
  let d := j.getObjValD "declarations"
  let both := (d.getObjValAs? Nat "both_sides").toOption.getD 0
  let one := (d.getObjValAs? Nat "one_side").toOption.getD 0
  ensure (both > 0 && one > 0) s!"declarations both {both}, one {one}"
  let s := j.getObjValD "summary"
  ensure ((jStr (s.getObjValD "connection") "rate").isSome) "no connection rate"
  ensure ((jStr (s.getObjValD "residual") "rate").isSome) "no residual rate"
  let md ← IO.FS.readFile (demoOut / "report.md")
  for w in ["**Connection**", "**Residual**", "Addresses read as one", "made by both sides"] do
    ensure ((md.splitOn w).length > 1) s!"report.md lacks {w}"
  return s!"http/https merged {sp.size}, declarations both sides {both}, one side {one}, connection {(jStr (s.getObjValD "connection") "rate").getD ""}, residual {(jStr (s.getObjValD "residual") "rate").getD ""}"

def testReadmeCommands : TestM String := do
  let readme ← IO.FS.readFile "README.md"
  for c in ["lake build", "lake exe meta-ontology check demo", "sh scripts/demo.sh"] do
    ensure ((readme.splitOn c).length > 1) s!"README lacks `{c}`"
  let (_, j) ← runDemoCheck
  let exp ← readJsonFile (("demo" : System.FilePath) / "expected" / "report.json")
  ensure (j == exp) "the README's demo command does not give the expected report"
  return "README lists lake build, lake exe meta-ontology check demo and sh scripts/demo.sh; the check gives the expected report"

/-! ## Trilogy (criteria 18, 21) and export (19) -/

def matchesOf (o : Out) : Array String :=
  ((jArr o.json "mappings").filter (jStr · "status" == some "match")).map fun r =>
    s!"{(jStr r "source").getD ""}={(jStr r "target").getD ""}"

def trilogyExpected : Array String :=
  #["group-a:Organization=group-b:Team", "group-a:Person=group-b:Employee", "group-a:Project=group-b:Product"]

def testTrilogy : TestM String := do
  let o ← check (("experiments" : System.FilePath) / "2026-12-12-trilogy" / "outputs")
  let m := (matchesOf o).qsort (· < ·)
  ensure (m == trilogyExpected) s!"matches {m}"
  return s!"only {m}"

def testRerun : TestM String := do
  let o ← check (("experiments" : System.FilePath) / "2026-12-12-trilogy" / "rerun-fd83951f")
  let m := (matchesOf o).qsort (· < ·)
  ensure (m == trilogyExpected) s!"matches {m}"
  return s!"only {m}"

/-- A small JSON Schema check: type, anyOf, enum, required, properties,
additionalProperties false, items. Enough for the contract copies. -/
partial def validate (schema v : Json) (path : String) : Array String := Id.run do
  let mut errs : Array String := #[]
  match schema.getObjVal? "anyOf" with
  | .ok (.arr alts) =>
    if alts.all fun s => !(validate s v path).isEmpty then errs := errs.push s!"{path}: matches no alternative"
    return errs
  | _ => pure ()
  match jStr schema "type" with
  | some "string" => if !(v matches .str _) then errs := errs.push s!"{path}: not a string"
  | some "integer" => if !(v matches .num _) then errs := errs.push s!"{path}: not an integer"
  | some "boolean" => if !(v matches .bool _) then errs := errs.push s!"{path}: not a boolean"
  | some "null" => if !(v matches .null) then errs := errs.push s!"{path}: not null"
  | some "array" =>
    match v with
    | .arr xs =>
      let it := schema.getObjValD "items"
      for x in xs do errs := errs ++ validate it x s!"{path}[]"
    | _ => errs := errs.push s!"{path}: not an array"
  | some "object" =>
    match v with
    | .obj kvs =>
      let props := schema.getObjValD "properties"
      for r in jStrs schema "required" do
        if (v.getObjVal? r).toOption.isNone then errs := errs.push s!"{path}: missing {r}"
      for (k, x) in kvs.toArray do
        match props.getObjVal? k with
        | .ok ps => errs := errs ++ validate ps x s!"{path}.{k}"
        | .error _ =>
          if schema.getObjValD "additionalProperties" == .bool false then errs := errs.push s!"{path}: unexpected {k}"
    | _ => errs := errs.push s!"{path}: not an object"
  | _ => pure ()
  match schema.getObjVal? "enum" with
  | .ok (.arr vals) => if !vals.contains v then errs := errs.push s!"{path}: {v.compress} not in enum"
  | _ => pure ()
  return errs

def testExportContract : TestM String := do
  let o ← check (("experiments" : System.FilePath) / "2026-12-12-trilogy" / "outputs")
  let e := exportAom o.json
  let schemas ← readJsonFile (("contracts" : System.FilePath) / "auto-ontology-mcp" / "tool_schemas.json")
  let sc := jArr e "save_concept"
  let sr := jArr e "set_relationship"
  ensure (sc.size ≥ 3) s!"only {sc.size} save_concept arguments"
  ensure (sr.size == 3) s!"{sr.size} joins; expected one per match"
  for x in sc do
    let errs := validate (schemas.getObjValD "save_concept") x "save_concept"
    ensure errs.isEmpty s!"{errs}"
  for x in sr do
    let errs := validate (schemas.getObjValD "set_relationship") x "set_relationship"
    ensure errs.isEmpty s!"{errs}"
  ensure (sc.all fun x => (jArr x "relations").all fun r =>
    ["same_as", "is_a", "overlaps", "disjoint_with"].contains ((jStr r "relation").getD "")) "unknown relation name"
  -- the validator rejects a broken argument
  ensure (!(validate (schemas.getObjValD "set_relationship") (Json.mkObj [("action", "merge")]) "x").isEmpty) "validator accepted a bad action"
  return s!"{sc.size} save_concept and {sr.size} set_relationship arguments pass the contract schemas"

/-! ## Public terms and `iri` (criteria 20, 22) -/

def testPublicTermRule : TestM String := do
  let dir ← mkWs "public-term" []
  IO.FS.createDirAll (dir / "ontologies" / "schema.org")
  IO.FS.writeFile (dir / "ontologies" / "schema.org" / "ontology.json")
    s!"\{\"title\": \"Schema.org\", \"files\": [\"{(← IO.FS.realPath (("demo" : System.FilePath) / "vendor" / "schema.org" / "schemaorg-current-https.nt"))}\"]}"
  IO.FS.createDirAll (dir / "ontologies" / "group-b")
  IO.FS.writeFile (dir / "ontologies" / "group-b" / "pg.json")
    (← IO.FS.readFile (("experiments" : System.FilePath) / "2026-12-12-trilogy" / "outputs" / "group-b.property_graph.json"))
  let o ← check dir
  let hit := (jArr o.json "items").find? fun it =>
    ((jStr it "title").getD "").startsWith "schema.org's Person gets a new rule"
  let some it := hit | throw "no item says schema.org's Person gets a new rule"
  ensure (statusOf o "group-b:Employee" "schema.org:Person" != "match") "Employee = schema.org Person was accepted as a match"
  return (jStr it "title").getD ""

def pgWithIri (src : Option String) : String :=
  let iriFields (i : String) : List (String × Json) :=
    [("iri", Json.str i)] ++ (match src with | some s => [("iri_source", Json.str s)] | none => [])
  (Json.mkObj [
    ("schema", Json.mkObj [
      ("entity_types", Json.arr #[
        Json.mkObj (([("name", Json.str "Staff"), ("keys", Json.arr #[]), ("properties", Json.mkObj [])] : List (String × Json)) ++ iriFields "https://pub.example/Organization"),
        Json.mkObj (([("name", Json.str "Member"), ("keys", Json.arr #[]), ("properties", Json.mkObj []), ("subclass_of", Json.str "Staff")] : List (String × Json)) ++ iriFields "https://pub.example/Person")]),
      ("relation_types", Json.arr #[]), ("constraints", Json.arr #[])]),
    ("entities", Json.arr #[]), ("relations", Json.arr #[])]).compress

def pubOnto : String :=
  let P (x : String) := iri s!"https://pub.example/{x}"
  ntFile [owlClass (P "Person"), owlClass (P "Organization"), disjWith (P "Person") (P "Organization")]

def testUnmarkedIri : TestM String := do
  let d1 ← mkWs "iri-unmarked" [("ontologies/pub/pub.nt", pubOnto), ("ontologies/group/pg.json", pgWithIri none)]
  let o1 ← check d1
  let d2 ← mkWs "iri-user" [("ontologies/pub/pub.nt", pubOnto), ("ontologies/group/pg.json", pgWithIri (some "user"))]
  let o2 ← check d2
  let s1 := statusOf o1 "group:Staff" "pub:Organization"
  let s2 := statusOf o2 "group:Staff" "pub:Organization"
  ensure (s1 == "discarded") s!"unmarked iri: {s1}"
  ensure (s2 == "conflict") s!"iri written by the user: {s2}"
  ensure ((o1.json.getObjValD "summary" |>.getObjValD "status" |>.getObjValAs? Nat "conflict").toOption == some 0) "conflict counted"
  return s!"unmarked iri refuted: {s1}; the same iri marked as the user's: {s2}"

/-! ## Power and trust (criterion 9) -/

def testPowerAndTrust : TestM String := do
  let o ← runBase "power" {}
  for r in jArr o.json "mappings" do
    let st := (jStr r "status").getD ""
    if st == "match" || st == "difference" then
      ensure (!(r.getObjValD "power" == .null)) s!"{(jStr r "source").getD ""}: no power"
    if st == "match" then
      ensure ((r.getObjValD "power" |>.getObjValAs? Nat "caught").toOption.getD 0 > 0) "a match with power 0"
  -- no trusted mapping: no data, no declarations, no decisions; AI proposals only
  let ai := mappingsJson [("a:Person", "same", "b:Human"), ("a:Company", "same", "b:Firm"),
                          ("a:Agent", "same", "b:Actor"), ("a:Order", "same", "b:Purchase")]
  let x : Base := { ca := [], cb := [], decisions := [], extra := [("mappings/ai.json", ai)] }
  let o2 ← runBase "no-trust" x
  let m := matchesOf o2
  ensure m.isEmpty s!"matches without any trusted mapping: {m}"
  let powers := (jArr o2.json "mappings").filterMap fun r => (r.getObjValD "power" |>.getObjValAs? Nat "caught").toOption
  return s!"every passed mapping shows its power; without trust: 0 matches, powers {powers}"

/-! ## Symmetry (criterion 10) -/

def testBuyerSeller : TestM String := do
  let sym := ntFile [owlClass (A "Buyer"), owlClass (A "Seller"), owlClass (A "Party"),
    subOf (A "Buyer") (A "Party"), subOf (A "Seller") (A "Party"), disjWith (A "Buyer") (A "Seller")]
  let other := ntFile [owlClass (B "SideOne"), owlClass (B "SideTwo"), owlClass (B "Participant"),
    subOf (B "SideOne") (B "Participant"), subOf (B "SideTwo") (B "Participant"), disjWith (B "SideOne") (B "SideTwo")]
  let props := mappingsJson [("a:Buyer", "same", "b:SideOne"), ("a:Buyer", "same", "b:SideTwo")]
  let files := [("ontologies/a/a.nt", sym), ("ontologies/b/b.nt", other), ("mappings/ai.json", props)]
  let o ← check (← mkWs "symmetry" files)
  let r1 := row? o "a:Buyer" "b:SideOne"
  let r2 := row? o "a:Buyer" "b:SideTwo"
  let resid (r : Option Json) := (r.bind (jBool · "residual")).getD false
  ensure (resid r1 && resid r2) s!"not both residual: {r1.map (·.compress)} {r2.map (·.compress)}"
  -- one case decides them
  let dec := "{\"cases\": [{\"id\": \"deal-1-buyer\", \"in\": [\"a:Buyer\", \"b:SideTwo\"]}]}"
  let o2 ← check (← mkWs "symmetry-decided" (files ++ [("decisions/case.json", dec)]))
  let s1 := statusOf o2 "a:Buyer" "b:SideOne"
  let s2 := statusOf o2 "a:Buyer" "b:SideTwo"
  ensure (s2 == "match" && s1 != "match") s!"after one case: SideOne {s1}, SideTwo {s2}"
  ensure ((jArr o2.json "mappings").all fun r => !((jBool r "residual").getD false)) "still residual"
  return s!"two residual candidates; with one case: Buyer/SideTwo {s2}, Buyer/SideOne {s1}"

/-! ## Faults (criterion 11) -/

def newItems (clean bad : Out) : Array Json :=
  let ids := itemIds clean
  (jArr bad.json "items").filter fun it => !ids.contains ((jStr it "id").getD "")

def mentions (it : Json) (label : String) : Bool := (jStrs it "concepts").contains label
def inOnto (it : Json) (o : String) : Bool := (jStrs it "ontologies").contains o

def caughtItem (clean bad : Out) (label onto : String) : Option Json :=
  (newItems clean bad).find? fun it => mentions it label && inOnto it onto

def faultFlip (clean : Out) : TestM String := do
  let bad ← runBase "fault-flip" { decisions := [("a:Person", "same", "b:Human"), ("a:Person", "broader", "b:Actor"), ("a:placedBy", "same", "b:buyer")] }
  ensure (statusOf bad "a:Person" "b:Actor" == "conflict") s!"flipped decision: {statusOf bad "a:Person" "b:Actor"}"
  let some it := caughtItem clean bad "b:Actor" "b" | throw "no item about b:Actor"
  return s!"conflict on a:Person / b:Actor: {(jStr it "title").getD ""}"

def faultCaseFlip (clean : Out) : TestM String := do
  let bad ← runBase "fault-case" { cb := [("Firm", "alice"), ("Human", "bob"), ("Firm", "acme"), ("Purchase", "o1"), ("Purchase", "o2")] }
  ensure (statusOf bad "a:Person" "b:Human" == "conflict") s!"case flip: {statusOf bad "a:Person" "b:Human"}"
  let some it := (newItems clean bad).find? fun it => mentions it "b:Human" && inOnto it "b" && jStr it "status" == some "conflict"
    | throw "no conflict item about b:Human"
  ensure (jStr (it.getObjValD "case") "kind" == some "real") "the case is not marked as real data"
  return s!"conflict on a:Person / b:Human with a real case {(jStr (it.getObjValD "case") "id").getD ""}"

def faultCardinality (clean : Out) : TestM String := do
  let a' := baseA ++ cardRestr (A "Order") (A "placedBy") "minCardinality" 2 "r1"
  let b' := baseB ++ cardRestr (B "Purchase") (B "buyer") "maxCardinality" 1 "r2"
  let bad ← runBase "fault-card" { a := a', b := b' }
  let some it := caughtItem clean bad "a:Order" "a" | throw "no item about a:Order"
  ensure (jStr it "status" == some "conflict") s!"status {(jStr it "status").getD ""}"
  return s!"{(jStr it "status").getD ""}: {(jStr it "title").getD ""}"

def faultDisjoint (clean : Out) : TestM String := do
  let bad ← runBase "fault-disj" { cb := casesB ++ [("Human", "carol"), ("Firm", "carol")] }
  let some it := (newItems clean bad).find? fun it => mentions it "b:Human" && mentions it "b:Firm" && inOnto it "b" &&
      ((jStr it "kind") == some "contradiction" || (jStr it "kind") == some "ontology_contradicts_itself") | throw "no contradiction item naming b:Human and b:Firm"
  return s!"{(jStr it "title").getD ""} ({jStrs it "concepts"})"

def faultContradictoryRule (clean : Out) : TestM String := do
  let bad ← runBase "fault-rule" { a := baseA ++ [subOf (A "Person") (A "Company")] }
  let some it := (newItems clean bad).find? fun it => jStr it "kind" == some "ontology_contradicts_itself" && inOnto it "a"
    | throw "no self-contradiction item for a"
  let rs := (jArr it "rules").map fun r => (jStr r "sentence").getD ""
  ensure (rs.any fun s => (s.splitOn "Person (a)").length > 1) s!"rules do not name Person: {rs}"
  return s!"{(jStr it "title").getD ""} {rs.size} rules"

def pgUnit (unitA unitB : String) : List (String × String) :=
  let mk (t p u : String) : String := (Json.mkObj [
    ("schema", Json.mkObj [
      ("entity_types", Json.arr #[Json.mkObj [("name", Json.str t), ("keys", Json.arr #["sku"]),
        ("properties", Json.mkObj [("sku", Json.mkObj [("type", "string"), ("required", Json.bool true)]),
                                   (p, Json.mkObj [("type", "number"), ("unit", Json.str u)])])]]),
      ("relation_types", Json.arr #[]), ("constraints", Json.arr #[])]),
    ("entities", Json.arr #[]), ("relations", Json.arr #[])]).compress
  [("ontologies/shop/pg.json", mk "Product" "price" unitA), ("ontologies/store/pg.json", mk "Item" "cost" unitB),
   ("decisions/d.json", mappingsJson [("shop:Product.price", "same", "store:Item.cost")])]

def faultUnit : TestM String := do
  let clean ← check (← mkWs "fault-unit-clean" (pgUnit "EUR" "EUR"))
  let bad ← check (← mkWs "fault-unit" (pgUnit "EUR" "USD"))
  ensure (statusOf clean "shop:Product.price" "store:Item.cost" != "conflict") "clean run has a conflict"
  ensure (statusOf bad "shop:Product.price" "store:Item.cost" == "conflict") s!"unit mismatch: {statusOf bad "shop:Product.price" "store:Item.cost"}"
  let some it := caughtItem clean bad "store:Item.cost" "store" | throw "no item about store:Item.cost"
  return s!"conflict on shop:Product.price / store:Item.cost: {((jArr it "rules").map fun r => (jStr r "sentence").getD "")}"

def faultSameName (clean : Out) : TestM String := do
  let b' := baseB ++ [owlClass (B "Order"), comment (B "Order") "A religious order."]
  let cb' := casesB ++ [("Order", "benedictines")]
  let bad ← runBase "fault-name" { b := b', cb := cb' }
  let st := statusOf bad "a:Order" "b:Order"
  ensure (st == "discarded") s!"same-name candidate: {st}"
  let some it := caughtItem clean bad "b:Order" "b" | throw "no item about b:Order"
  return s!"a:Order / b:Order {st}: {(jStr it "title").getD ""}"

def faultNoCases (clean : Out) : TestM String := do
  let b' := baseB ++ [owlClass (B "Supplier"), subOf (B "Supplier") (B "Actor")]
  let d' := baseDecisions ++ [("a:Company", "same", "b:Supplier")]
  let bad ← runBase "fault-nocases" { b := b', decisions := d' }
  let some r := row? bad "a:Company" "b:Supplier" | throw "no row for a:Company / b:Supplier"
  ensure (jStr r "status" != some "match") "a concept without cases passed as a match"
  ensure (jStr r "reason" == some "no_cases" || jStr r "status" == some "conflict") s!"reason {(jStr r "reason").getD ""}"
  let _ := clean
  return s!"a:Company / b:Supplier: {(jStr r "status").getD ""} ({(jStr r "reason").getD ""})"

def faultPath : TestM String := do
  let layer (target : String) : String := (Json.mkObj [
    ("concepts", Json.arr #[Json.mkObj [("name", "Customer")], Json.mkObj [("name", "Vendor")]]),
    ("disjoint", Json.arr #[Json.arr #["Customer", "Vendor"]]),
    ("mappings", Json.arr #[
      Json.mkObj [("from", "core:Customer"), ("to", "a:Person"), ("relation", "same"), ("confidence", Json.num ⟨9, 1⟩)],
      Json.mkObj [("from", Json.str s!"core:{target}"), ("to", "b:Human"), ("relation", "same"), ("confidence", Json.num ⟨9, 1⟩)]])]).compress
  let clean ← runBase "fault-path-clean" { extra := [("layers/core/core.json", layer "Customer")] }
  let bad ← runBase "fault-path" { extra := [("layers/core/core.json", layer "Vendor")] }
  ensure (statusOf clean "core:Customer" "b:Human" != "discarded") "clean path discarded"
  let st := statusOf bad "core:Vendor" "b:Human"
  ensure (st == "discarded" || st == "conflict") s!"second path: {st}"
  let some it := caughtItem clean bad "b:Human" "core" | throw "no item about the path through core"
  return s!"core:Vendor / b:Human {st}: {(jStr it "title").getD ""}"

def faultNewRule (clean : Out) : TestM String := do
  let bad ← runBase "fault-newrule" { a := baseA ++ [disjWith (A "Company") (A "Order")] }
  let some it := (newItems clean bad).find? fun it =>
      (jStr it "kind" == some "new_subclass" || jStr it "kind" == some "new_disjointness") &&
      (mentions it "b:Purchase" || mentions it "b:Firm") && inOnto it "b"
    | throw "no new-rule item about b:Purchase or b:Firm"
  return (jStr it "title").getD ""

def faultUnread (clean : Out) : TestM String := do
  let bad ← runBase "fault-unread" { a := baseA ++ [objProp (A "places"), tr (A "places") (iri (owlNs ++ "inverseOf")) (A "placedBy")] }
  let some o := (jArr bad.json "ontologies").find? (jStr · "name" == some "a") | throw "no ontology a"
  let some o0 := (jArr clean.json "ontologies").find? (jStr · "name" == some "a") | throw "no ontology a"
  let un := jStrs o "unread"
  ensure (un.size > (jStrs o0 "unread").size) "nothing new unread"
  ensure (un.any fun u => (u.splitOn "places").length > 1 || (u.splitOn "placedBy").length > 1) s!"unread list does not name the property: {un}"
  return s!"unread in a: {un}"

def faultIriVariant (clean : Out) : TestM String := do
  let bad ← runBase "fault-iri" { a := baseA ++ [eqClass (A "Company") (iri "https://b.example/Firm/")] }
  let sp := jArr bad.json "iri_spellings"
  let some s := sp.find? fun s => jStr s "in" == some "a" | throw s!"no merged address for a: {sp.map (·.compress)}"
  ensure ((jStr s "read_as").getD "" == "http://b.example/Firm") s!"read as {(jStr s "read_as").getD ""}"
  ensure ((jArr clean.json "iri_spellings").isEmpty) "clean base already has merged addresses"
  return s!"{(jStr s "written").getD ""} in a read as {(jStr s "read_as").getD ""}"

/-! ## Harmless changes (12), self-contradiction (13), items (14), new ontology (17) -/

def sameVerdicts (x y : Out) : Bool :=
  let vx := verdicts x
  vx.toArray.all fun (k, v) => (verdicts y).get? k == some v

def testHarmless : TestM String := do
  let clean ← runBase "harmless-clean" {}
  let changes : List (String × Base) := [
    ("unrelated class", { a := baseA ++ [owlClass (A "Vehicle")] }),
    ("unrelated ontology", { extra := [("ontologies/c/c.nt", ntFile [owlClass (C "Planet"), owlClass (C "Moon"), subOf (C "Moon") (C "Planet")])] }),
    ("reordering", { a := baseA.reverse, b := baseB.reverse, ca := casesA.reverse, cb := casesB.reverse }),
    ("case with the same verdict", { ca := casesA ++ [("Person", "dave")], cb := casesB ++ [("Human", "dave")] }),
    ("description edit", { a := baseA.map fun l => if l == comment (A "Person") "A human being who buys." then comment (A "Person") "Someone who places orders." else l })]
  let mut n := 0
  for (what, x) in changes do
    let o ← runBase s!"harmless-{n}" x
    n := n + 1
    ensure (sameVerdicts clean o) s!"{what} changed a verdict"
    ensure ((verdicts o).size == (verdicts clean).size) s!"{what} changed the number of mappings"
  return s!"{changes.length} harmless changes, no verdict changed"

def testSelfContradiction : TestM String := do
  let o ← runBase "self-contra" { a := baseA ++ [subOf (A "Person") (A "Company")] }
  ensure ((matchesOf o).all fun m => !(m.startsWith "a:")) s!"matches with a contradictory ontology: {matchesOf o}"
  let some it := o.items.find? (·.kind == .selfContra) | throw "no self-contradiction item"
  ensure (isMinimal it.rules it.claim) "the reported rule set is not minimal"
  return s!"no match; contradicting rules: {it.rules.size} ({it.rules.map fun r => o.a.ctx.ruleText .en r.rule})"

/-- Characters and words that would show Lean syntax or logic notation. -/
def forbidden : List String := ["⊑", "⊓", "⊔", "∀", "∃", "¬", "→", "∧", "∨", "⊥", "⊤", "≡", ":=", "fun ", "Claim.", "Rule.", ".sub ", ".disj ", "#[", "theorem "]

def checkItems (o : Out) : TestM Nat := do
  let mut n := 0
  for it in o.items do
    if it.status != .conflict && it.status != .difference then continue
    n := n + 1
    ensure (!it.case_.id.isEmpty) s!"item {it.id} has no case"
    ensure (!it.verdicts.isEmpty) s!"item {it.id} has no verdict"
    ensure (!it.rules.isEmpty) s!"item {it.id} has no rules"
    ensure (!(o.a.ctx.actionText .en it).isEmpty) s!"item {it.id} has no action"
    -- the minimal set: removing any one rule makes the claim unprovable, so the item disappears
    if (it.verdicts[0]?.map (·.verdict)) == some "proved" then
      ensure (isMinimal it.rules it.claim) s!"item {it.id}: rule set not minimal"
  for md in [o.md, (({ a := o.a, items := o.items, lang := .ko } : Run).markdown)] do
    for f in forbidden do
      ensure ((md.splitOn f).length == 1) s!"report text contains {f}"
  return n

def testItems : TestM String := do
  let mut n := 0
  n := n + (← checkItems (← runBase "items-flip" { decisions := [("a:Person", "same", "b:Human"), ("a:Person", "broader", "b:Actor")] }))
  n := n + (← checkItems (← runBase "items-newrule" { a := baseA ++ [disjWith (A "Company") (A "Order")] }))
  n := n + (← checkItems (← runBase "items-rule" { a := baseA ++ [subOf (A "Person") (A "Company")] }))
  n := n + (← checkItems (← check "demo"))
  n := n + (← checkItems (← check (("experiments" : System.FilePath) / "2026-12-12-trilogy" / "outputs")))
  ensure (n ≥ 5) s!"only {n} items checked"
  return s!"{n} conflict and difference items: case, verdicts, minimal rules, action; English and Korean text without Lean syntax or logic symbols"

def testNewOntology : TestM String := do
  let before ← runBase "newonto-before" {}
  let c := ntFile [owlClass (C "Client"), owlClass (C "Enterprise")]
  let cc := casesJson [("Client", "alice"), ("Client", "bob"), ("Enterprise", "acme")]
  let after ← runBase "newonto-after" { extra := [("ontologies/c/c.nt", c), ("ontologies/c/cases.json", cc)] }
  ensure (sameVerdicts before after) "an existing verdict changed"
  let new := (verdicts after).toArray.filter fun (k, _) => !(verdicts before).contains k
  ensure (new.all fun (k, _) => (k.splitOn "c:").length > 1) s!"new mappings without c: {new}"
  ensure (new.size > 0) "the new ontology was not connected"
  return s!"existing verdicts unchanged; new: {new.map (·.1)}"

/-! ## Change detection (requirement 7) -/

def testBaseline : TestM String := do
  let before ← runBase "baseline-before" {}
  let after ← runBase "baseline-after" { cb := [("Firm", "alice"), ("Human", "bob"), ("Firm", "acme"), ("Purchase", "o1"), ("Purchase", "o2")] }
  let r : Run := { a := after.a, items := after.items, lang := .en }
  let ev : Run := { a := before.a, items := before.items, lang := .en }
  let ch := changesAgainst r before.json (some ev.evidenceJson)
  ensure (ch.any fun c => jStr c "mapping" == some "a:Person|b:Human") s!"changes: {ch.map (·.compress)}"
  return s!"{ch.size} changed verdicts reported with their cause"

/-! ## Runner -/

def tests : List TestCase := [
  ⟨"reader_three_notations_same_value", testThreeNotations⟩,
  ⟨"reader_all_vs_one_of_domain", testAllVsOneOf⟩,
  ⟨"contract_property_graph_example_reads", testContractPropertyGraph⟩,
  ⟨"demo_matches_expected", testDemoExpected⟩,
  ⟨"demo_report_shows_merge_declarations_rates", testDemoShows⟩,
  ⟨"readme_commands_reproduce_demo", testReadmeCommands⟩,
  ⟨"trilogy_three_matches", testTrilogy⟩,
  ⟨"rerun_three_matches", testRerun⟩,
  ⟨"export_passes_contract_schemas", testExportContract⟩,
  ⟨"iri_public_term_new_rule", testPublicTermRule⟩,
  ⟨"unmarked_iri_refuted_is_discarded", testUnmarkedIri⟩,
  ⟨"power_shown_and_no_trust_no_match", testPowerAndTrust⟩,
  ⟨"buyer_seller_symmetry_residual_then_decided", testBuyerSeller⟩,
  ⟨"harmless_changes_keep_verdicts", testHarmless⟩,
  ⟨"self_contradiction_reported", testSelfContradiction⟩,
  ⟨"items_minimal_case_action_plain_text", testItems⟩,
  ⟨"new_ontology_keeps_verdicts", testNewOntology⟩,
  ⟨"baseline_reports_changed_verdicts", testBaseline⟩]

def faultTests (clean : Out) : List TestCase := [
  ⟨"fault_mapping_flip", faultFlip clean⟩,
  ⟨"fault_case_verdict_flip", faultCaseFlip clean⟩,
  ⟨"fault_cardinality_contradiction", faultCardinality clean⟩,
  ⟨"fault_disjoint_violation", faultDisjoint clean⟩,
  ⟨"fault_contradictory_rule", faultContradictoryRule clean⟩,
  ⟨"fault_unit_mismatch", faultUnit⟩,
  ⟨"fault_same_name_only", faultSameName clean⟩,
  ⟨"fault_concept_without_cases", faultNoCases clean⟩,
  ⟨"fault_path_mismatch", faultPath⟩,
  ⟨"fault_new_rule", faultNewRule clean⟩,
  ⟨"fault_unread_rule", faultUnread clean⟩,
  ⟨"fault_iri_variant", faultIriVariant clean⟩]

def main (args : List String) : IO UInt32 := do
  let t0 ← IO.monoMsNow
  let clean ← runBase "fault-clean" {}
  let all := tests ++ faultTests clean
  let all := if args.isEmpty then all else all.filter fun t => args.any (t.name.startsWith ·)
  let mut failed := 0
  let mut faultsCaught := 0
  for t in all do
    let s ← IO.monoMsNow
    match ← (t.run.run).toBaseIO with
    | .ok (.ok msg) =>
      IO.println s!"PASS {t.name} ({(← IO.monoMsNow) - s} ms): {msg}"
      if t.name.startsWith "fault_" then faultsCaught := faultsCaught + 1
    | .ok (.error e) =>
      failed := failed + 1
      IO.println s!"FAIL {t.name}: {e}"
    | .error e =>
      failed := failed + 1
      IO.println s!"FAIL {t.name}: {e}"
  IO.println s!"compile-time checks: {Tests.compileChecks}"
  IO.println s!"faults caught: {faultsCaught} of {(faultTests clean).length}"
  IO.println s!"{all.length - failed} of {all.length} tests passed in {(← IO.monoMsNow) - t0} ms"
  return if failed == 0 then 0 else 1
