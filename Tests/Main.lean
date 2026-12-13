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

def demoOut : IO System.FilePath := return (← workRoot) / "demo-out"

def runDemoCheck : IO (UInt32 × Json) := do
  let demoOut ← demoOut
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
  let md ← IO.FS.readFile ((← demoOut) / "report.md")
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
  -- direction: 'narrower' and 'same' keep it, 'broader' turns it round
  let rows := Json.mkObj [("mappings", Json.arr #[
    Json.mkObj [("source", "x:Dog"), ("target", "y:Animal"), ("relation", "narrower"), ("status", "difference")],
    Json.mkObj [("source", "x:Pet"), ("target", "y:Cat"), ("relation", "broader"), ("status", "difference")],
    Json.mkObj [("source", "x:Fish"), ("target", "y:Fish"), ("relation", "same"), ("status", "match")],
    Json.mkObj [("source", "x:Rock"), ("target", "y:Bird"), ("relation", "same"), ("status", "discarded")]])]
  let got := (jArr (exportAom rows) "save_concept").map fun x =>
    let r := (jArr x "relations")[0]!
    s!"{(jStr x "name").getD ""} {(jStr r "relation").getD ""} {(jStr r "target").getD ""}"
  ensure (got == #["Dog is_a Animal", "Cat is_a Pet", "x:Fish same_as y:Fish"]) s!"exported relations: {got}"
  -- the validator rejects a broken argument
  ensure (!(validate (schemas.getObjValD "set_relationship") (Json.mkObj [("action", "merge")]) "x").isEmpty) "validator accepted a bad action"
  return s!"{sc.size} save_concept and {sr.size} set_relationship arguments pass the contract schemas"

/-- Joins of the export by source table and column, sorted. -/
def joinsOf (e : Json) : Array String :=
  ((jArr e "set_relationship").map fun x => s!"{(jStr x "source").getD ""}={(jStr x "target").getD ""}").qsort (· < ·)

/-- Join names come from the output (contract 1.1) or, without them, from the
rule only where the rule gives the exact name; the rest are listed as skipped. -/
def testJoinNames : TestM String := do
  let trilogy : System.FilePath := "demo" / "trilogy"
  -- contract 1.1: the store's names, read from the output
  let e11 := exportAom (← check (trilogy / "names-1.1")).json
  let want11 := #["companies.name=firms.name", "entity_490de5a0s.name=entity_df33a498s.name",
    "entity_9fb47775s.name=entity_617674dbs.name", "staff_members.name=team_members.name"]
  ensure (joinsOf e11 == want11) s!"contract 1.1 joins {joinsOf e11}"
  ensure (jArr e11 "skipped").isEmpty s!"contract 1.1 skipped {(jArr e11 "skipped").size}"
  -- contract 1.0: Korean type names get no join, but are still saved as concepts
  let e10 := exportAom (← check (trilogy / "names")).json
  ensure (joinsOf e10 == #["companies.name=firms.name", "staff_members.name=team_members.name"]) s!"contract 1.0 joins {joinsOf e10}"
  let sk := ((jArr e10 "skipped").map fun x => s!"{(jStr x "source").getD ""}={(jStr x "target").getD ""}").qsort (· < ·)
  ensure (sk == #["제품=상품", "직원=사원"]) s!"skipped {sk}"
  ensure ((jArr e10 "skipped").all fun x => !((jStr x "reason").getD "").isEmpty) "a skipped join has no reason"
  ensure ((jArr e10 "save_concept").size == 4) s!"{(jArr e10 "save_concept").size} save_concept arguments; expected 4"
  ensure ((e10.compress.splitOn "entities.name").length == 1) "a join on entities.name was given"
  -- the rule is not used for a key named id or a name longer than 60 characters
  let long := String.ofList (List.replicate 61 'a')
  let pair (tn key : String) : String :=
    let ty (n : String) := Json.mkObj [("name", Json.str n), ("keys", Json.arr #[Json.str key]),
      ("properties", Json.mkObj [(key, Json.mkObj [("type", "string")])])]
    let ent (i n v : String) := Json.mkObj [("id", Json.str i), ("type", Json.str n), ("properties", Json.mkObj [(key, Json.str v)])]
    (Json.mkObj [("schema", Json.mkObj [("entity_types", Json.arr #[ty tn, ty "Other"]), ("relation_types", Json.arr #[]), ("constraints", Json.arr #[])]),
      ("entities", Json.arr #[ent "1" tn "one", ent "2" tn "two", ent "3" "Other" "three", ent "4" "Other" "four"]),
      ("relations", Json.arr #[])]).compress
  let mut seen : Array String := #[]
  for (label, tn, key) in [("id key", "Thing", "id"), ("long name", long, "name")] do
    let dir ← mkWs s!"join-rule-{label}" [("ontologies/x/pg.json", pair tn key), ("ontologies/y/pg.json", pair tn key)]
    let e := exportAom (← check dir).json
    ensure ((joinsOf e).all (·.startsWith "others.")) s!"{label}: joins {joinsOf e}"
    ensure ((jArr e "skipped").any fun x => ((jStr x "source").getD "").endsWith tn) s!"{label}: skipped {(Json.arr (jArr e "skipped")).compress}"
    seen := seen.push label
  return s!"contract 1.1: {want11.size} joins from the output; contract 1.0: 2 joins by rule, 2 skipped (제품, 직원); no rule join for {seen}"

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
  -- the same with no case on either side, so no data can disagree: only the
  -- missing cases keep it from being a match
  let bare ← runBase "fault-nocases-bare" { b := b', decisions := d', ca := casesA.filter (·.1 != "Company") }
  let some r2 := row? bare "a:Company" "b:Supplier" | throw "no row for a:Company / b:Supplier without cases"
  ensure (jStr r2 "status" == some "unconfirmed" && jStr r2 "reason" == some "no_cases")
    s!"without any case: {(jStr r2 "status").getD ""} ({(jStr r2 "reason").getD ""}), expected unconfirmed (no_cases)"
  let _ := clean
  return s!"a:Company / b:Supplier: {(jStr r "status").getD ""} ({(jStr r "reason").getD ""}); with no case on either side: {(jStr r2 "status").getD ""} ({(jStr r2 "reason").getD ""})"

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
  let bad ← runBase "fault-unread" { a := baseA ++ [objProp (A "places"), tr (A "places") (iri (owlNs ++ "propertyChainAxiom")) (A "placedBy")] }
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

/-! ## Robustness: undeclared RDFS terms, input errors, fuzzing -/

/-- The base ontology `a` written without any `rdf:type`: RDFS makes the terms
of `subClassOf`, `disjointWith`, `domain` and `range` classes and properties. -/
def testUndeclaredRdfs : TestM String := do
  let typed (l : String) : Bool := (l.splitOn (rdfNs ++ "type")).length > 1
  let bare := baseA.filter (!typed ·)
  ensure (bare.length + 5 == baseA.length) s!"expected 5 type lines in baseA, removed {baseA.length - bare.length}"
  let extraAxiom := tr (A "placedBy") (iri (owlNs ++ "propertyDisjointWith")) (A "shippedBy")
  let d1 ← mkWs "undeclared-declared" [("ontologies/a/a.nt", ntFile baseA)]
  let d2 ← mkWs "undeclared-bare" [("ontologies/a/a.nt", ntFile (bare ++ [extraAxiom]))]
  let w1 ← loadWorkspace d1
  let w2 ← loadWorkspace d2
  let k1 := ruleKeys w1 "a"
  let k2 := ruleKeys w2 "a"
  ensure (k1.size == 5) s!"declared reading has {k1.size} rules: {k1}"
  ensure (k1 == k2) s!"declared {k1} differs from undeclared {k2}"
  let some o := w2.ontos.find? (·.name == "a") | throw "no ontology a"
  ensure (o.unread.any fun u => (u.splitOn "propertyDisjointWith").length > 1)
    s!"an OWL axiom with no rule was dropped silently: unread {o.unread}"
  -- the whole check gives the same verdicts
  let clean ← runBase "undeclared-clean" {}
  let bareRun ← runBase "undeclared-run" { a := bare }
  ensure (sameVerdicts clean bareRun && (verdicts clean).size == (verdicts bareRun).size)
    s!"verdicts differ: {(verdicts clean).toArray} vs {(verdicts bareRun).toArray}"
  return s!"{k2.size} rules read without rdf:type, same as declared; verdicts unchanged; unread: {o.unread}"

def toolBin : String := ((".lake" : System.FilePath) / "build" / "bin" / "meta-ontology").toString

/-- Run the command; (exit code, standard error). -/
def runTool (args : Array String) : IO (UInt32 × String) := do
  let o ← IO.Process.output { cmd := toolBin, args := args }
  return (o.exitCode, o.stderr)

/-- Lines of standard error that are not log lines. -/
def errLines (stderr : String) : List String :=
  (stderr.splitOn "\n").filter fun l => l != "" && !l.startsWith "[meta-ontology]"

def crashed (stderr : String) : Bool :=
  (stderr.splitOn "PANIC").length > 1 || (stderr.splitOn "uncaught exception").length > 1 ||
  (stderr.splitOn "INTERNAL PANIC").length > 1

def notUtf8 : ByteArray := ⟨#[0x7b, 0x22, 0xff, 0xfe, 0xc3, 0x28, 0x22, 0x7d, 0x0a]⟩

def testInputErrors : TestM String := do
  let wr ← workRoot
  let good := Base.files {}
  let w (name : String) (files : List (String × String)) : IO System.FilePath := mkWs s!"inerr-{name}" files
  let mut cases : Array (String × Array String × String) := #[]
  -- (what, args, a word the message must contain)
  let empty ← w "empty" []
  cases := cases.push ("folder with no ontologies", #["check", empty.toString], "no ontologies")
  let missing := wr / "inerr-does-not-exist"
  cases := cases.push ("folder that does not exist", #["check", missing.toString], "not a folder")
  let man ← w "manifest-missing" (good ++ [("ontologies/c/ontology.json", "{\"files\": [\"../../nowhere/c.nt\"]}")])
  cases := cases.push ("manifest lists a missing file", #["check", man.toString], "does not exist")
  let manBad ← w "manifest-broken" (good ++ [("ontologies/c/ontology.json", "{\"files\": [")])
  cases := cases.push ("broken manifest", #["check", manBad.toString], "ontology.json")
  let mapBad ← w "mapping-broken" (good ++ [("mappings/ai.json", "{\"mappings\": [{\"from\": ")])
  cases := cases.push ("broken mapping file", #["check", mapBad.toString], "ai.json")
  let mapBin ← w "mapping-binary" good
  IO.FS.createDirAll (mapBin / "mappings")
  IO.FS.writeBinFile (mapBin / "mappings" / "ai.json") notUtf8
  cases := cases.push ("mapping file that is not UTF-8", #["check", mapBin.toString], "UTF-8")
  let decBad ← w "decision-broken" (good.filter (·.1 != "decisions/decisions.json") ++ [("decisions/d.json", "[{")])
  cases := cases.push ("broken decision file", #["check", decBad.toString], "d.json")
  let decUnknown ← w "decision-unknown" (good ++ [("decisions/more.json", mappingsJson [("a:Persn", "same", "b:Human")])])
  cases := cases.push ("decision naming an unknown term", #["check", decUnknown.toString], "a:Persn")
  let caseUnknown ← w "decision-case-unknown" (good ++ [("decisions/case.json", "{\"cases\": [{\"id\": \"x\", \"in\": [\"b:Nobody\"]}]}")])
  cases := cases.push ("decided case naming an unknown class", #["check", caseUnknown.toString], "b:Nobody")
  let layerBad ← w "layer-broken" (good ++ [("layers/core/core.json", "{\"concepts\": [")])
  cases := cases.push ("broken layer file", #["check", layerBad.toString], "core.json")
  let dirAsFile ← w "folder-as-file" good
  IO.FS.createDirAll (dirAsFile / "ontologies" / "a" / "extra.nt")
  cases := cases.push ("a folder named like an ontology file", #["check", dirAsFile.toString], "folder")
  let outFile ← w "out-is-file" (good ++ [("blocker", "x")])
  cases := cases.push ("--out is a file", #["check", outFile.toString, "--out", (outFile / "blocker").toString], "blocker")
  cases := cases.push ("unknown option", #["check", empty.toString, "--fast"], "unknown option")
  let notReport ← w "export-not-report" [("r.json", "{\"x\": 1}")]
  cases := cases.push ("export of a JSON that is not a report", #["export", "--to", "auto-ontology-mcp", "--report", (notReport / "r.json").toString], "not a report")
  cases := cases.push ("export of a missing report", #["export", "--to", "auto-ontology-mcp", "--report", (notReport / "none.json").toString], "cannot read")
  let mut out : Array String := #[]
  for (what, args, word) in cases do
    let args := if args[0]! == "check" then args ++ #["--no-kernel", "--lang", "en"] ++ (if args.contains "--out" then #[] else #["--out", (wr / "inerr-out").toString]) else args
    let (code, err) ← runTool args
    ensure (!crashed err) s!"{what}: crashed: {err}"
    ensure (code == 2) s!"{what}: exit code {code}, expected 2; stderr: {err}"
    let ls := errLines err
    ensure (ls.length == 1 || (ls.length > 1 && ls.head!.startsWith "meta-ontology: unknown option")) s!"{what}: {ls.length} message lines: {ls}"
    ensure ((ls.head!.splitOn word).length > 1) s!"{what}: message does not say '{word}': {ls.head!}"
    out := out.push what
  -- unreadable parts of an ontology file are reported, not fatal
  let soft ← w "soft" (good ++ [("ontologies/a/notes.json", "{\"title\": \"not an ontology\"}")])
  IO.FS.writeBinFile (soft / "ontologies" / "b" / "extra.nt") notUtf8
  let (code, err) ← runTool #["check", soft.toString, "--no-kernel", "--lang", "en", "--out", (wr / "inerr-soft-out").toString]
  ensure (code == 0 && !crashed err) s!"unreadable ontology parts stopped the check: exit {code}: {err}"
  let rr : Except String Json ← readJsonFile (wr / "inerr-soft-out" / "report.json")
  let rep ← match rr with
    | .ok j => pure j
    | .error e => throw s!"no report: {e}"
  let unread := (jArr rep "ontologies").flatMap (jStrs · "unread")
  ensure (unread.any fun u => (u.splitOn "notes.json").length > 1) s!"notes.json not listed as unread: {unread}"
  ensure (unread.any fun u => (u.splitOn "extra.nt: not UTF-8").length > 1) s!"extra.nt not listed as unread: {unread}"
  return s!"{out.size} input errors end with one line and exit code 2; unreadable ontology parts are listed as unread"

/-- A fixed pseudo-random sequence (64-bit LCG), so failures reproduce. -/
structure Rng where
  s : UInt64

def Rng.next (r : Rng) : Rng × Nat :=
  let s := r.s * 6364136223846793005 + 1442695040888963407
  (⟨s⟩, (s >>> 33).toNat)

def Rng.below (r : Rng) (n : Nat) : Rng × Nat :=
  let (r, x) := r.next
  (r, if n == 0 then 0 else x % n)

/-- Bytes that break the notations: quotes, brackets, IRIs, blank nodes, bad UTF-8. -/
def nasty : Array (List UInt8) := #[
  "\"".toUTF8.toList, "{".toUTF8.toList, "}".toUTF8.toList, "[".toUTF8.toList, "]".toUTF8.toList,
  "<".toUTF8.toList, ">".toUTF8.toList, " .\n".toUTF8.toList, "_:b0".toUTF8.toList, ":".toUTF8.toList,
  ",".toUTF8.toList, "null".toUTF8.toList, "\\u0000".toUTF8.toList, "\n".toUTF8.toList,
  "https://".toUTF8.toList, "#".toUTF8.toList, "-1".toUTF8.toList, "1e999".toUTF8.toList,
  [0xff], [0xc3], [0xe2, 0x82], [0x00]]

/-- Change a file a few times: delete, insert, duplicate or truncate. -/
def mutateBytes (r : Rng) (b : ByteArray) : Rng × ByteArray := Id.run do
  let mut r := r
  let mut xs := b.data.toList
  let (r1, k) := r.below 4
  r := r1
  for _ in [0:k + 1] do
    let (r2, op) := r.below 5
    let (r3, at_) := r2.below (xs.length + 1)
    let (r4, len) := r3.below 24
    r := r4
    match op with
    | 0 => xs := xs.take at_ ++ xs.drop (at_ + len + 1)
    | 1 =>
      let (r5, j) := r.below nasty.size
      r := r5
      xs := xs.take at_ ++ nasty[j]! ++ xs.drop at_
    | 2 => xs := xs.take at_ ++ (xs.drop at_).take len ++ xs.drop at_
    | 3 => xs := xs.take at_
    | _ =>
      let (r5, v) := r.below 256
      r := r5
      xs := xs.take at_ ++ [v.toUInt8] ++ xs.drop (at_ + 1)
  return (r, ⟨xs.toArray⟩)

def fuzzSeeds : IO (List (String × String)) := do
  let pg ← IO.FS.readFile (("experiments" : System.FilePath) / "2026-12-12-trilogy" / "outputs" / "group-a.property_graph.json")
  let layer := "{\"concepts\": [{\"name\": \"Customer\", \"description\": \"buys\"}], \"mappings\": [{\"from\": \"a:Person\", \"to\": \"core:Customer\", \"relation\": \"broader\"}], \"disjoint\": [[\"Customer\", \"Customer\"]]}"
  let jsonld := "{\"@context\": {\"rdfs\": \"http://www.w3.org/2000/01/rdf-schema#\"}, \"@graph\": [{\"@id\": \"http://c.example/X\", \"@type\": \"http://www.w3.org/2002/07/owl#Class\", \"rdfs:subClassOf\": {\"@id\": \"http://c.example/Y\"}}]}"
  return Base.files { extra := [("mappings/ai.json", mappingsJson [("a:Company", "same", "b:Firm"), ("a:Order", "same", "b:Purchase")]),
    ("layers/core/core.json", layer), ("ontologies/g/g.json", pg), ("ontologies/c/c.jsonld", jsonld)] }

def testFuzz : TestM String := do
  let seeds ← fuzzSeeds
  let runs := 300
  let mut r : Rng := ⟨20261212⟩
  let mut codes : Array Nat := #[0, 0, 0]
  for n in [0:runs] do
    let dir ← mkWs "fuzz" seeds
    let (r1, k) := r.below seeds.length
    let (path, content) := seeds[k]!
    let (r2, bytes) := mutateBytes r1 content.toUTF8
    r := r2
    IO.FS.writeBinFile (dir / path) bytes
    -- every 30th run also writes and checks kernel proofs
    let kernel := n % 30 == 29
    let out := (← workRoot) / "fuzz-out"
    if ← out.pathExists then IO.FS.removeDirAll out
    let (code, err) ← runTool (#["check", dir.toString, "--lang", "en", "--out", out.toString] ++ (if kernel then #[] else #["--no-kernel"]))
    let keep := s!"run {n}: {path} mutated; input kept in {dir}"
    ensure (!crashed err) s!"{keep}: crashed: {err}"
    ensure (code ≤ 2) s!"{keep}: exit code {code}"
    if code == 2 then
      ensure ((errLines err).any (·.startsWith "meta-ontology: ")) s!"{keep}: exit 2 without a message: {err}"
    else
      let rr : Except String Json ← readJsonFile (out / "report.json")
      if let .error e := rr then throw s!"{keep}: exit {code} but no readable report: {e}"
    codes := codes.modify code.toNat (· + 1)
  return s!"{runs} mutated working folders: exit 0 {codes[0]!}, conflict 1 {codes[1]!}, input error 2 {codes[2]!}; no crash"

/-! ## Turtle, RDF/XML and files that are not read -/

def ontoCounts (ws : Workspace) (o : String) : Option (Nat × Nat × Nat × Nat) :=
  (ws.ontos.find? (·.name == o)).map fun x => (x.terms.size, x.rules.size, x.unread.size, x.decls.size)

/-- One small ontology in N-Triples, Turtle and RDF/XML (blank nodes, a
restriction, a list, `a`, `;` and `,`, `@base`, a long string, a number, a
boolean, an entity): all three give the same terms, rules, unread rules and
declarations. The Turtle and RDF/XML files have misleading extensions, as the
format is told by the content. FOAF's published RDF/XML reads like its
N-Triples copy. -/
def testTurtleRdfXml : TestM String := do
  let x := "http://x.example/o#"
  let nt := String.intercalate "\n" [
    s!"<{x}Agent> <{rdfNs}type> <{owlNs}Class> .",
    s!"<{x}Person> <{rdfNs}type> <{owlNs}Class> .",
    s!"<{x}Org> <{rdfNs}type> <{owlNs}Class> .",
    s!"<{x}Person> <{rdfsNs}subClassOf> <{x}Agent> .",
    s!"<{x}Org> <{rdfsNs}subClassOf> <{x}Agent> .",
    s!"<{x}Person> <{owlNs}disjointWith> <{x}Org> .",
    s!"<{x}Person> <{rdfsNs}comment> \"A \\\"human\\\" being\\nwho buys.\"@en .",
    s!"<{x}Person> <{rdfsNs}subClassOf> _:r .",
    s!"_:r <{rdfNs}type> <{owlNs}Restriction> .",
    s!"_:r <{owlNs}onProperty> <{x}name> .",
    s!"_:r <{owlNs}maxCardinality> \"1\"^^<http://www.w3.org/2001/XMLSchema#nonNegativeInteger> .",
    s!"<{x}Member> <{rdfNs}type> <{owlNs}Class> .",
    s!"<{x}Member> <{owlNs}unionOf> _:l1 .",
    s!"_:l1 <{rdfNs}first> <{x}Person> .",
    s!"_:l1 <{rdfNs}rest> _:l2 .",
    s!"_:l2 <{rdfNs}first> <{x}Org> .",
    s!"_:l2 <{rdfNs}rest> <{rdfNs}nil> .",
    s!"<{x}name> <{rdfNs}type> <{owlNs}DatatypeProperty> .",
    s!"<{x}name> <{rdfsNs}domain> <{x}Agent> .",
    s!"<{x}name> <{rdfsNs}range> <http://www.w3.org/2001/XMLSchema#string> .",
    s!"<{x}worksFor> <{rdfNs}type> <{owlNs}ObjectProperty> .",
    s!"<{x}worksFor> <{rdfsNs}domain> <{x}Person> .",
    s!"<{x}worksFor> <{rdfsNs}range> <{x}Org> .",
    s!"<{x}worksFor> <{owlNs}deprecated> \"false\"^^<http://www.w3.org/2001/XMLSchema#boolean> .",
    s!"<{x}worksFor> <{owlNs}equivalentProperty> <http://xmlns.com/foaf/0.1/workplaceHomepage> ."] ++ "\n"
  let ttl := String.intercalate "\n" [
    "@base <http://x.example/o> .",
    "@prefix owl: <http://www.w3.org/2002/07/owl#> .",
    "PREFIX rdfs: <http://www.w3.org/2000/01/rdf-schema#>",
    "@prefix xsd: <http://www.w3.org/2001/XMLSchema#> .",
    "@prefix : <http://x.example/o#> .",
    "# a comment",
    "<#Agent> a owl:Class .",
    ":Person a owl:Class ; rdfs:subClassOf :Agent , [ a owl:Restriction ; owl:onProperty :name ;",
    "    owl:maxCardinality \"1\"^^xsd:nonNegativeInteger ] ;",
    "  owl:disjointWith :Org ;",
    "  rdfs:comment \"\"\"A \"human\" being",
    "who buys.\"\"\"@en .",
    ":Org a owl:Class; rdfs:subClassOf :Agent.",
    ":Member a owl:Class ; owl:unionOf ( :Person :Org ) .",
    ":name a owl:DatatypeProperty ; rdfs:domain :Agent ; rdfs:range xsd:string .",
    ":worksFor a owl:ObjectProperty ; rdfs:domain :Person ; rdfs:range :Org ; owl:deprecated false ;",
    "  owl:equivalentProperty <http://xmlns.com/foaf/0.1/workplaceHomepage> ."] ++ "\n"
  let xml := String.intercalate "\n" [
    "<?xml version=\"1.0\"?>",
    "<!DOCTYPE rdf:RDF [ <!ENTITY xsd \"http://www.w3.org/2001/XMLSchema#\"> ]>",
    "<!-- a comment -->",
    "<rdf:RDF xmlns:rdf=\"http://www.w3.org/1999/02/22-rdf-syntax-ns#\" xmlns:rdfs=\"http://www.w3.org/2000/01/rdf-schema#\"",
    "  xmlns:owl=\"http://www.w3.org/2002/07/owl#\" xml:base=\"http://x.example/o\">",
    "  <owl:Class rdf:ID=\"Agent\"/>",
    "  <owl:Class rdf:about=\"#Person\">",
    "    <rdfs:subClassOf rdf:resource=\"#Agent\"/>",
    "    <rdfs:subClassOf><owl:Restriction><owl:onProperty rdf:resource=\"#name\"/>",
    "      <owl:maxCardinality rdf:datatype=\"&xsd;nonNegativeInteger\">1</owl:maxCardinality></owl:Restriction></rdfs:subClassOf>",
    "    <owl:disjointWith><owl:Class rdf:about=\"http://x.example/o#Org\"/></owl:disjointWith>",
    "    <rdfs:comment xml:lang=\"en\">A &quot;human&quot; being",
    "who buys.</rdfs:comment>",
    "  </owl:Class>",
    "  <rdf:Description rdf:about=\"#Org\"><rdfs:subClassOf rdf:resource=\"#Agent\"/></rdf:Description>",
    "  <owl:Class rdf:about=\"#Member\"><owl:unionOf rdf:parseType=\"Collection\">",
    "    <rdf:Description rdf:about=\"#Person\"/><rdf:Description rdf:about=\"#Org\"/></owl:unionOf></owl:Class>",
    "  <owl:DatatypeProperty rdf:about=\"#name\"><rdfs:domain rdf:resource=\"#Agent\"/>",
    "    <rdfs:range rdf:resource=\"&xsd;string\"/></owl:DatatypeProperty>",
    "  <owl:ObjectProperty rdf:about=\"#worksFor\" rdfs:label=\"works for\">",
    "    <rdfs:domain rdf:resource=\"#Person\"/><rdfs:range rdf:resource=\"#Org\"/>",
    "    <owl:deprecated rdf:datatype=\"&xsd;boolean\">false</owl:deprecated>",
    "    <owl:equivalentProperty rdf:resource=\"http://xmlns.com/foaf/0.1/workplaceHomepage\"/>",
    "  </owl:ObjectProperty>",
    "</rdf:RDF>"] ++ "\n"
  -- the RDF/XML has one more triple (the rdfs:label attribute); a label states no rule
  let d ← mkWs "formats" [("ontologies/nt/o.nt", nt), ("ontologies/ttl/schema.owl", ttl),
    ("ontologies/xml/schema.ttl", xml)]
  let ws ← loadWorkspace d
  let some cNt := ontoCounts ws "nt" | throw "no nt"
  let some cTtl := ontoCounts ws "ttl" | throw "no ttl"
  let some cXml := ontoCounts ws "xml" | throw "no xml"
  ensure (cNt.1 > 0 && cNt.2.1 > 0) s!"N-Triples read nothing: {cNt}"
  ensure (cTtl == cNt) s!"Turtle {cTtl} differs from N-Triples {cNt}"
  ensure (cXml == cNt) s!"RDF/XML {cXml} differs from N-Triples {cNt}"
  ensure (ruleKeys ws "ttl" == ruleKeys ws "nt") s!"Turtle rules {ruleKeys ws "ttl"} vs {ruleKeys ws "nt"}"
  ensure (ruleKeys ws "xml" == ruleKeys ws "nt") s!"RDF/XML rules {ruleKeys ws "xml"} vs {ruleKeys ws "nt"}"
  ensure (ws.ontos.all (·.unreadFiles.isEmpty)) "a readable file was listed as not read"
  -- FOAF as published (RDF/XML) and its N-Triples copy
  let foaf ← mkWs "formats-foaf" [("ontologies/a/.keep", ""), ("ontologies/b/.keep", "")]
  IO.FS.writeBinFile (foaf / "ontologies" / "a" / "index.rdf") (← IO.FS.readBinFile "demo/vendor/foaf/index.rdf")
  IO.FS.writeBinFile (foaf / "ontologies" / "b" / "foaf.nt") (← IO.FS.readBinFile "demo/vendor/foaf/foaf.nt")
  let wf ← loadWorkspace foaf
  let fa := ontoCounts wf "a"
  let fb := ontoCounts wf "b"
  ensure (fa == fb && (fa.map (·.1)).getD 0 > 0) s!"FOAF RDF/XML {fa} differs from its N-Triples copy {fb}"
  return s!"N-Triples, Turtle (in a .owl file) and RDF/XML (in a .ttl file) give {cNt} (terms, rules, unread, declarations); FOAF index.rdf gives {fa}, like foaf.nt"

/-- A file `check` cannot read is listed in report.json (`unread_files`),
report.md ('Reading') and on standard error; a folder where no file can be
read stops with exit code 2. OWL/XML is named as such. -/
def testUnreadFiles : TestM String := do
  let wr ← workRoot
  let owlXml := "<?xml version=\"1.0\"?>\n<Ontology xmlns=\"http://www.w3.org/2002/07/owl#\" ontologyIRI=\"http://x.example/o\">\n  <Declaration><Class IRI=\"#A\"/></Declaration>\n</Ontology>\n"
  let d ← mkWs "unread-files" (Base.files {} ++ [("ontologies/a/schema.sql", "CREATE TABLE person (id INT);\n"),
    ("ontologies/b/b.owx", owlXml)])
  let out := wr / "unread-files-out"
  let (code, err) ← runTool #["check", d.toString, "--no-kernel", "--lang", "en", "--out", out.toString]
  ensure (code ≤ 1 && !crashed err) s!"exit {code}: {err}"
  let rr : Except String Json ← readJsonFile (out / "report.json")
  let rep ← match rr with
    | .ok j => pure j
    | .error e => throw s!"no report: {e}"
  let files (o : String) : Array String :=
    ((jArr rep "ontologies").find? (jStr · "name" == some o)).map (jStrs · "unread_files") |>.getD #[]
  ensure ((files "a").any (·.startsWith "schema.sql: ")) s!"schema.sql not in unread_files of a: {files "a"}"
  ensure ((files "b").any fun u => u.startsWith "b.owx: " && (u.splitOn "OWL/XML").length > 1) s!"OWL/XML not named in unread_files of b: {files "b"}"
  let md ← IO.FS.readFile (out / "report.md")
  ensure ((md.splitOn "Files not read in a (1): schema.sql").length > 1) "report.md does not list schema.sql under Reading"
  ensure ((err.splitOn "file not read: schema.sql").length > 1) s!"no line on standard error for schema.sql: {err}"
  -- nothing readable at all: exit 2 with the file name and the notations read
  let none_ ← mkWs "unread-none" [("ontologies/x/schema.sql", "CREATE TABLE t (id INT);\n"), ("ontologies/x/t.ttl", "this is not turtle\n")]
  let (code2, err2) ← runTool #["check", none_.toString, "--no-kernel", "--lang", "en", "--out", (wr / "unread-none-out").toString]
  ensure (code2 == 2 && !crashed err2) s!"a folder with nothing readable ended with exit {code2}: {err2}"
  let ls := errLines err2
  ensure (ls.length == 1) s!"expected one message line: {ls}"
  ensure ((ls.head!.splitOn "schema.sql").length > 1 && (ls.head!.splitOn "t.ttl").length > 1 &&
    (ls.head!.splitOn "Turtle").length > 1 && (ls.head!.splitOn "RDF/XML").length > 1) s!"message lacks the files or the notations: {ls.head!}"
  return s!"unread_files: {files "a"} {files "b"}; nothing readable: exit 2, '{ls.head!}'"

/-- 'Every p value is in B' and 'some p value is in C', with B and C disjoint,
make D empty (HermiT agrees). Both restrictions are read as rules, so neither is
listed as unread; A (exactly B and C) and E (below B and C) are empty too, and
A's definition is read both ways. -/
def testAllSomeEmpty : TestM String := do
  let d ← mkWs "all-some" [("ontologies/t/.keep", "")]
  IO.FS.writeBinFile (d / "ontologies" / "t" / "t.nt") (← IO.FS.readBinFile "Tests/data/limit/t.nt")
  let o ← check d
  let empty := (jArr o.json "items").filterMap fun it =>
    if jStr it "kind" == some "empty_in_ontology" then (jStrs it "concepts")[0]? else none
  ensure (empty.contains "t:A" && empty.contains "t:E" && empty.contains "t:D")
    s!"A, D and E not all found empty: {empty}"
  let some itD := (jArr o.json "items").find? fun it =>
    jStr it "kind" == some "empty_in_ontology" && (jStrs it "concepts")[0]? == some "t:D"
    | throw "no item for D"
  ensure ((jArr itD "verdicts").any fun v => jStr v "verdict" == some "proved")
    s!"D's emptiness is not proved by the judge: {itD.compress}"
  let some t := (jArr o.json "ontologies").find? (jStr · "name" == some "t") | throw "no ontology t"
  let un := jStrs t "unread"
  ensure (un.isEmpty) s!"rules on A or D still listed as unread: {un}"
  -- the judge on the rules alone: D empty is proved, and the reader gave the rules
  let ws ← loadWorkspace d
  let some onto := ws.ontos.find? (·.name == "t") | throw "ontology t not read"
  let rs := onto.rules.toList.map (·.rule)
  ensure (rs.any (fun r => match r with | .someVal .. => true | _ => false) &&
    rs.any (fun r => match r with | .allVal .. => true | _ => false) &&
    rs.any (fun r => match r with | .inter .. => true | _ => false))
    s!"reader did not give someVal, allVal and inter: {rs.length} rules"
  return s!"empty: {empty}; D proved empty; unread: none"

/-- Reading and judging OWL 2 DL axioms (`hasValue`, `unionOf`, `complementOf`,
`inverseOf`, `TransitiveProperty`, `SymmetricProperty`, and reverse restriction
definitions) across Turtle, RDF/XML, and JSON-LD, with no unread axioms. -/
def testOwl2DlAxioms : TestM String := do
  let ttl := String.intercalate "\n" [
    "@prefix owl: <http://www.w3.org/2002/07/owl#> .",
    "@prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> .",
    "@prefix xsd: <http://www.w3.org/2001/XMLSchema#> .",
    "@prefix : <http://ex.test/o#> .",
    ":Pizza a owl:Class .",
    ":Topping a owl:Class .",
    ":Cheese a owl:Class ; rdfs:subClassOf :Topping .",
    ":Mozzarella a owl:Class ; rdfs:subClassOf :Cheese .",
    ":Meat a owl:Class ; rdfs:subClassOf :Topping ; owl:disjointWith :Cheese .",
    ":Region a owl:Class .",
    ":Alsace a :Region ; :locatedIn :France .",
    ":France a :Region .",
    ":hasTopping a owl:ObjectProperty ; owl:inverseOf :isToppingOf .",
    ":isToppingOf a owl:ObjectProperty ; rdfs:range :Pizza .",
    ":locatedIn a owl:ObjectProperty , owl:TransitiveProperty .",
    ":adjacentTo a owl:ObjectProperty , owl:SymmetricProperty ; rdfs:range :Region .",
    ":CheeseyPizza a owl:Class ; owl:equivalentClass [ a owl:Class ;",
    "  owl:intersectionOf ( :Pizza [ a owl:Restriction ; owl:onProperty :hasTopping ; owl:someValuesFrom :Cheese ] ) ] .",
    ":FrenchPizza a owl:Class ; owl:equivalentClass [ a owl:Class ;",
    "  owl:intersectionOf ( :Pizza [ a owl:Restriction ; owl:onProperty :locatedIn ; owl:hasValue :France ] ) ] .",
    ":AlsatianMargherita a owl:Class ; rdfs:subClassOf :Pizza ,",
    "  [ a owl:Restriction ; owl:onProperty :hasTopping ; owl:someValuesFrom :Mozzarella ] ,",
    "  [ a owl:Restriction ; owl:onProperty :locatedIn ; owl:hasValue :Alsace ] .",
    ":AnyTopping a owl:Class ; owl:unionOf ( :Cheese :Meat ) .",
    ":NonCheese a owl:Class ; owl:complementOf :Cheese ."
  ] ++ "\n"
  let jld := String.intercalate "\n" [
    "{",
    "  \"@context\": {",
    "    \"owl\": \"http://www.w3.org/2002/07/owl#\",",
    "    \"rdfs\": \"http://www.w3.org/2000/01/rdf-schema#\",",
    "    \"ex\": \"http://ex.test/j#\"",
    "  },",
    "  \"@graph\": [",
    "    {\"@id\": \"ex:A\", \"@type\": \"owl:Class\"},",
    "    {\"@id\": \"ex:B\", \"@type\": \"owl:Class\"},",
    "    {\"@id\": \"ex:C\", \"@type\": \"owl:Class\", \"owl:complementOf\": {\"@id\": \"ex:A\"}},",
    "    {\"@id\": \"ex:p\", \"@type\": [\"owl:ObjectProperty\", \"owl:TransitiveProperty\", \"owl:SymmetricProperty\"],",
    "     \"owl:inverseOf\": {\"@id\": \"ex:q\"}},",
    "    {\"@id\": \"ex:q\", \"@type\": \"owl:ObjectProperty\"}",
    "  ]",
    "}"
  ]
  let d ← mkWs "owl2dl" [("ontologies/p/p.ttl", ttl), ("ontologies/j/j.jsonld", jld)]
  let ws ← loadWorkspace d
  let some op := ws.ontos.find? (·.name == "p") | throw "ontology p not read"
  let some oj := ws.ontos.find? (·.name == "j") | throw "ontology j not read"
  ensure op.unread.isEmpty s!"unexpected unread in p: {op.unread}"
  ensure oj.unread.isEmpty s!"unexpected unread in j: {oj.unread}"
  let rs := op.rules.toList.map (·.rule)
  ensure (rs.any (fun r => match r with | .hasVal .. => true | _ => false)) "missing hasVal"
  ensure (rs.any (fun r => match r with | .hasValRev .. => true | _ => false)) "missing hasValRev"
  ensure (rs.any (fun r => match r with | .someValRev .. => true | _ => false)) "missing someValRev"
  ensure (rs.any (fun r => match r with | .union .. => true | _ => false)) "missing union"
  ensure (rs.any (fun r => match r with | .comp .. => true | _ => false)) "missing comp"
  ensure (rs.any (fun r => match r with | .inv .. => true | _ => false)) "missing inv"
  ensure (rs.any (fun r => match r with | .trans .. => true | _ => false)) "missing trans"
  ensure (rs.any (fun r => match r with | .symm .. => true | _ => false)) "missing symm"
  let idOf (nm : String) : TestM Nat := do
    match ws.sig.terms.findIdx? (fun t => t.onto == "p" && t.name == nm) with
    | some i => return i
    | none => throw s!"term {nm} not found"
  let als ← idOf "AlsatianMargherita"
  let chp ← idOf "CheeseyPizza"
  let frp ← idOf "FrenchPizza"
  let anyT ← idOf "AnyTopping"
  let top ← idOf "Topping"
  let meat ← idOf "Meat"
  let nonCh ← idOf "NonCheese"
  ensure ((judge rs (.sub als chp)).isProved) "AlsatianMargherita ⊑ CheeseyPizza not proved"
  ensure ((judge rs (.sub als frp)).isProved) "AlsatianMargherita ⊑ FrenchPizza not proved"
  ensure ((judge rs (.sub anyT top)).isProved) "AnyTopping ⊑ Topping not proved"
  ensure ((judge rs (.sub meat nonCh)).isProved) "Meat ⊑ NonCheese not proved"
  ensure (!(judge rs (.sub chp als)).isProved) "CheeseyPizza ⊑ AlsatianMargherita should not be proved"
  return s!"all 8 OWL 2 DL rule kinds read with 0 unread; 4 entailments proved, 1 non-entailment not proved"

/-! ## Schema review -/

def readJsonT (f : System.FilePath) : TestM Json := do
  let r : Except String Json ← readJsonFile f
  match r with
  | .ok j => pure j
  | .error e => throw s!"{f}: {e}"

/-- A `property_graph` output with held facts, as Ontology Anything writes it in
strict mode. `PRESCRIBED` wrongly says its source is a `Condition`. -/
def heldPg (held : List Json) : String :=
  let ty (n : String) := Json.mkObj [("name", Json.str n), ("keys", Json.arr #[Json.str "name"]),
    ("properties", Json.mkObj [("name", Json.mkObj [("type", Json.str "string"), ("required", Json.bool true)])])]
  let rel (n s t : String) := Json.mkObj [("name", Json.str n), ("source", Json.str s), ("target", Json.str t)]
  let ent (id t n : String) := Json.mkObj [("id", Json.str id), ("type", Json.str t),
    ("properties", Json.mkObj [("name", Json.str n)])]
  (Json.mkObj [
    ("schema", Json.mkObj [
      ("entity_types", Json.arr #[ty "Patient", ty "Clinician", ty "Medication", ty "Condition"]),
      ("relation_types", Json.arr #[rel "PRESCRIBED" "Condition" "Medication", rel "DIAGNOSED_WITH" "Patient" "Condition"]),
      ("constraints", Json.arr #[])]),
    ("entities", Json.arr #[ent "e1" "Clinician" "Naomi Castell", ent "e2" "Clinician" "Jonah Pell",
      ent "e3" "Medication" "aspirin", ent "e4" "Medication" "ibuprofen", ent "e5" "Patient" "Ana Ruiz",
      ent "e6" "Condition" "asthma"]),
    ("relations", Json.arr #[Json.mkObj [("id", Json.str "r1"), ("type", Json.str "DIAGNOSED_WITH"),
      ("source_id", Json.str "e5"), ("target_id", Json.str "e6")]]),
    ("held", Json.arr held.toArray)]).compress

def heldRel (rel name quote : String) (verified : Bool := true) (types : Option (String × String) := none) : Json :=
  Json.mkObj ([("kind", Json.str "relation"), ("type", Json.str rel), ("name", Json.str name),
    ("reason", Json.str "schema_violation"),
    ("provenance", Json.mkObj [("evidence", Json.str quote), ("verified", Json.bool verified)])] ++
    (match types with
      | some (a, b) => [("source_type", Json.str a), ("target_type", Json.str b)]
      | none => []))

/-- Held facts are judged one by one, each proof is kernel-checked, and a new
source type is proposed (with a revised schema) only when two or more different
facts break the rule and outnumber the accepted ones. Facts that cannot be used
are counted with their reason. -/
def testSchemaReview : TestM String := do
  let wr ← workRoot
  let many := [heldRel "PRESCRIBED" "Dr. Naomi Castell -> aspirin" "Dr. Naomi Castell started aspirin",
    heldRel "PRESCRIBED" "Jonah Pell -> ibuprofen" "Jonah Pell prescribed ibuprofen",
    heldRel "PRESCRIBED" "Lee -> Zed" "Lee prescribed Zed" (types := some ("Clinician", "Medication")),
    heldRel "PRESCRIBED" "Nobody -> aspirin" "Nobody gave aspirin",
    heldRel "PRESCRIBED" "Jonah Pell -> aspirin" "Jonah Pell prescribed aspirin" (verified := false),
    Json.mkObj [("kind", Json.str "entity"), ("type", Json.str "Clinician"), ("name", Json.str "X"),
      ("reason", Json.str "schema_violation"), ("provenance", Json.mkObj [("verified", Json.bool true)])]]
  let d ← mkWs "schema-review" [("ontologies/med/doc1.json", heldPg many)]
  let out := wr / "schema-review-out"
  let (code, err) ← runTool #["check", d.toString, "--lang", "en", "--out", out.toString]
  ensure (code ≤ 1 && !crashed err) s!"exit {code}: {err}"
  let rep ← readJsonT (out / "report.json")
  let rv := rep.getObjValD "schema_review"
  let n (k : String) : Nat := (rv.getObjValAs? Nat k).toOption.getD 999
  ensure (n "held" == 6 && n "used" == 3 && n "proved" == 3 && n "not_used" == 3)
    s!"held/used/proved/not used: {n "held"} {n "used"} {n "proved"} {n "not_used"}"
  let reasons := (jArr rv "not_used_reasons").filterMap (jStr · "reason")
  ensure (reasons.contains "the source end is not an entity of this output" && reasons.contains "not a relation fact" &&
    reasons.contains "its quote was not found in the source") s!"reasons: {reasons}"
  let props := jArr rv "proposals"
  ensure (props.size == 1 && jStr props[0]! "relation" == some "PRESCRIBED" && jStr props[0]! "end" == some "source" &&
    jStr props[0]! "to" == some "Clinician") s!"proposals: {Json.arr props |>.compress}"
  let levels := (jArr rv "rules").flatMap fun r => (jArr r "facts").filterMap (jStr · "level")
  ensure (levels.size == 3 && levels.all (· == "kernel proof")) s!"levels: {levels}"
  let revised ← readJsonT (out / "schema" / "med.json")
  let ends := (jArr revised "relation_types").map fun r => s!"{(jStr r "name").getD ""} {(jStr r "source").getD ""} {(jStr r "target").getD ""}"
  ensure (ends == #["PRESCRIBED Clinician Medication", "DIAGNOSED_WITH Patient Condition"]) s!"revised: {ends}"
  ensure (((← IO.FS.readFile (out / "report.md")).splitOn "## Schema review").length > 1) "no Schema review section in report.md"
  -- one breaking fact is not enough; the old revised schema goes away
  let d1 ← mkWs "schema-review" [("ontologies/med/doc1.json", heldPg [many.head!])]
  let (code1, err1) ← runTool #["check", d1.toString, "--no-kernel", "--lang", "en", "--out", out.toString]
  ensure (code1 ≤ 1 && !crashed err1) s!"exit {code1}: {err1}"
  let rep1 ← readJsonT (out / "report.json")
  let rv1 := rep1.getObjValD "schema_review"
  ensure ((jArr rv1 "proposals").isEmpty && (rv1.getObjValAs? Nat "proved").toOption == some 1) s!"one fact: {rv1.compress}"
  let left ← (out / "schema" / "med.json").pathExists
  ensure (!left) "a revised schema was left from the earlier run"
  return s!"6 held, 3 used, 3 proved at kernel proof, 1 proposal (PRESCRIBED source Condition -> Clinician); one fact alone proposes nothing"

/-- A strict `property_graph` with no `held` facts and a reversed relation rule
(`PRESCRIBED` says `Medication -> Clinician`), plus an open/shadow `property_graph`
helper for blind-spot detection tests. -/
def reversedStrictPg (relSrc relTgt : String) : String :=
  let ty (n : String) := Json.mkObj [("name", Json.str n), ("keys", Json.arr #[Json.str "name"]),
    ("properties", Json.mkObj [("name", Json.mkObj [("type", Json.str "string"), ("required", Json.bool true)])])]
  let rel (n s t : String) := Json.mkObj [("name", Json.str n), ("source", Json.str s), ("target", Json.str t)]
  let ent (id t n : String) := Json.mkObj [("id", Json.str id), ("type", Json.str t),
    ("properties", Json.mkObj [("name", Json.str n)])]
  (Json.mkObj [
    ("schema", Json.mkObj [
      ("entity_types", Json.arr #[ty "Patient", ty "Clinician", ty "Medication", ty "Condition"]),
      ("relation_types", Json.arr #[rel "PRESCRIBED" relSrc relTgt, rel "DIAGNOSED_WITH" "Patient" "Condition"]),
      ("constraints", Json.arr #[])]),
    ("entities", Json.arr #[ent "e1" "Clinician" "Naomi Castell", ent "e2" "Clinician" "Jonah Pell",
      ent "e3" "Medication" "aspirin", ent "e4" "Medication" "ibuprofen", ent "e5" "Patient" "Ana Ruiz",
      ent "e6" "Condition" "asthma"]),
    ("relations", Json.arr #[Json.mkObj [("id", Json.str "r1"), ("type", Json.str "DIAGNOSED_WITH"),
      ("source_id", Json.str "e5"), ("target_id", Json.str "e6")]]),
    ("held", Json.arr #[])]).compress

def shadowPg (rels : List (String × String × String × String × String × String × String)) : String := Id.run do
  let mut ents : Array Json := #[]
  let mut rjs : Array Json := #[]
  let mut idx := 0
  for (rtype, sType, sName, tType, tName, quote, _) in rels do
    idx := idx + 1
    let sid := s!"s{idx}"
    let tid := s!"t{idx}"
    ents := ents.push (Json.mkObj [("id", Json.str sid), ("type", Json.str sType),
      ("properties", Json.mkObj [("name", Json.str sName)])])
    ents := ents.push (Json.mkObj [("id", Json.str tid), ("type", Json.str tType),
      ("properties", Json.mkObj [("name", Json.str tName)])])
    rjs := rjs.push (Json.mkObj [("id", Json.str s!"r{idx}"), ("type", Json.str rtype),
      ("source_id", Json.str sid), ("target_id", Json.str tid),
      ("provenance", Json.arr #[Json.mkObj [("evidence", Json.str quote), ("verified", Json.bool true)]])])
  (Json.mkObj [
    ("meta", Json.mkObj [("schema_mode", Json.str "open")]),
    ("entities", Json.arr ents),
    ("relations", Json.arr rjs)]).compress

/-- Shadow/open `property_graph` comparison catches a reversed relation rule
(`Medication -> Clinician` vs observed `Clinician -> Medication`) and hidden type
mismatches even when strict mode produced zero `held` facts. Works via both
`shadow/<ontology>/*.json` and `--shadow <dir>`, and requires >= 2 distinct quotes. -/
def testSchemaReviewShadow : TestM String := do
  let wr ← workRoot
  let shadowTwo := shadowPg [
    ("PRESCRIBED", "Clinician", "Dr. Naomi Castell", "Medication", "aspirin", "Dr. Naomi Castell prescribed aspirin", ""),
    ("PRESCRIBED", "Clinician", "Jonah Pell", "Medication", "ibuprofen", "Jonah Pell prescribed ibuprofen", "")]
  -- 1. Workspace shadow/<ontology>/*.json detects reversed direction without any held facts
  let d ← mkWs "schema-shadow-ws" [
    ("ontologies/med/doc1.json", reversedStrictPg "Medication" "Clinician"),
    ("shadow/med/open.json", shadowTwo)]
  let out := wr / "schema-shadow-out"
  let (code, err) ← runTool #["check", d.toString, "--lang", "en", "--out", out.toString]
  ensure (code ≤ 1 && !crashed err) s!"exit {code}: {err}"
  let rep ← readJsonT (out / "report.json")
  let rv := rep.getObjValD "schema_review"
  let n (k : String) : Nat := (rv.getObjValAs? Nat k).toOption.getD 999
  ensure (n "held" == 0 && n "shadow" == 2 && n "shadow_used" == 2 && n "shadow_proved" == 2)
    s!"counts: held={n "held"} shadow={n "shadow"} used={n "shadow_used"} proved={n "shadow_proved"}"
  let bs := jArr rv "blind_spots"
  ensure (bs.size == 1 && jStr bs[0]! "pattern" == some "reversed_direction" &&
    jStr bs[0]! "relation" == some "PRESCRIBED" &&
    jStr bs[0]! "schema_source" == some "Medication" && jStr bs[0]! "schema_target" == some "Clinician" &&
    jStr bs[0]! "observed_source" == some "Clinician" && jStr bs[0]! "observed_target" == some "Medication" &&
    (bs[0]!.getObjValAs? Nat "distinct_quotes").toOption == some 2)
    s!"blind_spots: {Json.arr bs |>.compress}"
  let props := jArr rv "proposals"
  ensure (props.size == 2) s!"expected 2 proposals (source + target), got: {Json.arr props |>.compress}"
  let revised ← readJsonT (out / "schema" / "med.json")
  let ends := (jArr revised "relation_types").map fun r => s!"{(jStr r "name").getD ""} {(jStr r "source").getD ""} {(jStr r "target").getD ""}"
  ensure (ends == #["PRESCRIBED Clinician Medication", "DIAGNOSED_WITH Patient Condition"]) s!"revised: {ends}"
  let md ← IO.FS.readFile (out / "report.md")
  ensure ((md.splitOn "### Blind spots").length > 1 && (md.splitOn "reversed direction").length > 1 &&
    (md.splitOn "Dr. Naomi Castell prescribed aspirin").length > 1) "report.md missing blind spot details"
  -- 2. CLI --shadow <dir> option works when workspace has no shadow/ folder
  let dNoShadow ← mkWs "schema-shadow-cli" [("ontologies/med/doc1.json", reversedStrictPg "Medication" "Clinician")]
  let extShadow := wr / "ext-shadow"
  IO.FS.createDirAll (extShadow / "med")
  IO.FS.writeFile (extShadow / "med" / "open.json") shadowTwo
  let outCli := wr / "schema-shadow-cli-out"
  let (code2, err2) ← runTool #["check", dNoShadow.toString, "--shadow", extShadow.toString, "--no-kernel", "--lang", "en", "--out", outCli.toString]
  ensure (code2 ≤ 1 && !crashed err2) s!"cli exit {code2}: {err2}"
  let rep2 ← readJsonT (outCli / "report.json")
  let bs2 := jArr (rep2.getObjValD "schema_review") "blind_spots"
  ensure (bs2.size == 1 && jStr bs2[0]! "pattern" == some "reversed_direction") s!"cli blind_spots: {Json.arr bs2 |>.compress}"
  -- 3. Duplicate quotes (< 2 distinct quotes) produce no blind spot and no proposal
  let shadowDup := shadowPg [
    ("PRESCRIBED", "Clinician", "Dr. Naomi Castell", "Medication", "aspirin", "Same quote repeated", ""),
    ("PRESCRIBED", "Clinician", "Jonah Pell", "Medication", "ibuprofen", "Same quote repeated", "")]
  let dDup ← mkWs "schema-shadow-dup" [
    ("ontologies/med/doc1.json", reversedStrictPg "Medication" "Clinician"),
    ("shadow/med/open.json", shadowDup)]
  let outDup := wr / "schema-shadow-dup-out"
  let (code3, err3) ← runTool #["check", dDup.toString, "--no-kernel", "--lang", "en", "--out", outDup.toString]
  ensure (code3 ≤ 1 && !crashed err3) s!"dup exit {code3}: {err3}"
  let rv3 := (← readJsonT (outDup / "report.json")).getObjValD "schema_review"
  ensure ((jArr rv3 "blind_spots").isEmpty && (jArr rv3 "proposals").isEmpty) s!"dup should not propose: {rv3.compress}"
  -- 4. Hidden type_mismatch (one end differs, no held facts) is detected and revised
  let dMis ← mkWs "schema-shadow-mismatch" [
    ("ontologies/med/doc1.json", reversedStrictPg "Condition" "Medication"),
    ("shadow/med/open.json", shadowTwo)]
  let outMis := wr / "schema-shadow-mis-out"
  let (code4, err4) ← runTool #["check", dMis.toString, "--no-kernel", "--lang", "en", "--out", outMis.toString]
  ensure (code4 ≤ 1 && !crashed err4) s!"mis exit {code4}: {err4}"
  let rv4 := (← readJsonT (outMis / "report.json")).getObjValD "schema_review"
  let bs4 := jArr rv4 "blind_spots"
  ensure (bs4.size == 1 && jStr bs4[0]! "pattern" == some "type_mismatch") s!"mis blind_spots: {Json.arr bs4 |>.compress}"
  let rev4 ← readJsonT (outMis / "schema" / "med.json")
  let ends4 := (jArr rev4 "relation_types").map fun r => s!"{(jStr r "name").getD ""} {(jStr r "source").getD ""} {(jStr r "target").getD ""}"
  ensure (ends4 == #["PRESCRIBED Clinician Medication", "DIAGNOSED_WITH Patient Condition"]) s!"mis revised: {ends4}"
  return "reversed_direction caught via shadow/ and --shadow with 0 held facts, duplicate quotes rejected, type_mismatch caught and revised"

/-- An RDF file's property values between individuals are read as facts, so a
value whose range is disjoint from its type makes the ontology contradict
itself; values of a property of another vocabulary are listed as unread. -/
def testRdfValues : TestM String := do
  let t (x : String) := iri s!"http://t/{x}"
  let lines := [owlClass (t "A"), owlClass (t "B"), s!"{t "A"} {iri (owlNs ++ "disjointWith")} {t "B"} .",
    objProp (t "p"), rngOf (t "p") (t "B"), typeOf (t "i/y") (t "A"), s!"{t "i/x"} {t "p"} {t "i/y"} .",
    s!"{t "i/x"} {iri "http://other.example/q"} \"v\" ."]
  let d ← mkWs "rdf-values" [("ontologies/x/x.nt", ntFile lines)]
  let o ← check d
  let some it := o.items.find? (·.kind == .selfContra) | throw "no self-contradiction from the property value"
  ensure (it.rules.any fun r => match r.rule with | .edge .. => true | _ => false) "the contradiction does not use the value"
  let some x := o.a.ctx.ws.ontos.find? (·.name == "x") | throw "no ontology x"
  ensure (x.unread.any (·.startsWith "values of q on individuals (1)")) s!"foreign value not listed as unread: {x.unread}"
  return s!"self-contradiction from {it.rules.size} rules; unread: {x.unread}"

/-! ## Cross-source instance fact conflicts -/

def fcEnt (id ty : String) (props : List (String × Json)) (quote : String) : Json :=
  Json.mkObj [
    ("id", Json.str id), ("type", Json.str ty),
    ("properties", Json.mkObj props),
    ("provenance", Json.arr #[Json.mkObj [("evidence", Json.str quote), ("verified", Json.bool true)]])]

def fcRel (id ty src tgt quote : String) (vf vu : Option String := none) : Json :=
  let extra : List (String × Json) :=
    (match vf with | some s => [("valid_from", Json.str s)] | none => []) ++
    (match vu with | some s => [("valid_until", Json.str s)] | none => [])
  Json.mkObj ([
    ("id", Json.str id), ("type", Json.str ty),
    ("source_id", Json.str src), ("target_id", Json.str tgt),
    ("properties", Json.mkObj []),
    ("provenance", Json.arr #[Json.mkObj [("evidence", Json.str quote), ("verified", Json.bool true)]])] ++ extra)

def fcSchema (entTypes : List (String × List (String × String)))
    (relTypes : List (String × String × String × String)) : Json :=
  Json.mkObj [
    ("entity_types", Json.arr (entTypes.toArray.map fun (tn, ps) =>
      Json.mkObj [
        ("name", Json.str tn),
        ("keys", Json.arr #[Json.str "name"]),
        ("properties", Json.mkObj (ps.map fun (pn, pty) =>
          (pn, Json.mkObj [("type", Json.str pty), ("required", Json.bool (pn == "name"))])))])),
    ("relation_types", Json.arr (relTypes.toArray.map fun (rn, s, t, card) =>
      Json.mkObj [
        ("name", Json.str rn), ("source", Json.str s), ("target", Json.str t),
        ("cardinality", if card.isEmpty then Json.null else Json.str card)])),
    ("constraints", Json.arr #[])]

/-- Cross-source conflicts on single-valued attributes and relations (`one_to_one`
and `many_to_one`) appear in `report.json` (`fact_conflicts`) and `report.md`
with both values, sources and provenance quotes, while `many_to_many` relations
and agreeing attributes are not flagged. -/
def testFactConflictDetection : TestM String := do
  let wr ← workRoot
  let sch := fcSchema
    [("Employee", [("name", "string"), ("title", "string"), ("country", "string")]),
     ("Team", [("name", "string")]),
     ("Product", [("name", "string")])]
    [("MEMBER_OF", "Employee", "Team", "many_to_one"),
     ("MANAGES", "Employee", "Product", "one_to_one"),
     ("COLLABORATES_WITH", "Employee", "Employee", "many_to_many")]
  let pgA := (Json.mkObj [
    ("schema", sch),
    ("entities", Json.arr #[
      fcEnt "e1" "Employee" [("name", "Alex Chen"), ("title", "CTO"), ("country", "KR")] "Alex Chen is CTO in KR",
      fcEnt "e2" "Employee" [("name", "Priya Natarajan")] "Priya Natarajan",
      fcEnt "t1" "Team" [("name", "Core Platform")] "Core Platform",
      fcEnt "p1" "Product" [("name", "Ontology Engine")] "Ontology Engine"]),
    ("relations", Json.arr #[
      fcRel "r1" "MEMBER_OF" "e1" "t1" "Alex Chen belongs to Core Platform",
      fcRel "r2" "MANAGES" "e1" "p1" "Alex Chen manages Ontology Engine",
      fcRel "r3" "COLLABORATES_WITH" "e1" "e2" "Alex Chen works with Priya"])]).compress
  let pgB := (Json.mkObj [
    ("schema", sch),
    ("entities", Json.arr #[
      fcEnt "e1" "Employee" [("name", "Alex Chen"), ("title", "VP Engineering"), ("country", "KR")] "Alex Chen serves as VP Engineering",
      fcEnt "e2" "Employee" [("name", "Hana Kim")] "Hana Kim",
      fcEnt "t1" "Team" [("name", "AI Infra")] "AI Infra",
      fcEnt "p1" "Product" [("name", "Review Console")] "Review Console"]),
    ("relations", Json.arr #[
      fcRel "r1" "MEMBER_OF" "e1" "t1" "Alex Chen is on AI Infra",
      fcRel "r2" "MANAGES" "e1" "p1" "Alex Chen leads Review Console",
      fcRel "r3" "COLLABORATES_WITH" "e1" "e2" "Alex Chen collaborates with Hana"])]).compress
  let d ← mkWs "fact-conflict-detect" [("ontologies/source-a/pg.json", pgA), ("ontologies/source-b/pg.json", pgB)]
  let outEn := wr / "fact-conflict-en"
  let (code, err) ← runTool #["check", d.toString, "--no-kernel", "--lang", "en", "--out", outEn.toString]
  ensure (code == 1 && !crashed err) s!"expected exit 1 on fact conflicts, got {code}: {err}"
  let rep ← readJsonT (outEn / "report.json")
  let fcs := jArr rep "fact_conflicts"
  ensure (fcs.size == 3) s!"expected 3 fact conflicts (title, MEMBER_OF, MANAGES), got {fcs.size}: {Json.arr fcs |>.compress}"
  let props := (fcs.filterMap (jStr · "property")).qsort (· < ·)
  ensure (props == #["MANAGES", "MEMBER_OF", "title"]) s!"conflict properties: {props}"
  for fc in fcs do
    let l := fc.getObjValD "left"
    let r := fc.getObjValD "right"
    ensure (jStr l "source" == some "source-a" && jStr r "source" == some "source-b")
      s!"unexpected sources: {fc.compress}"
    ensure (!((jStr l "quote").getD "").isEmpty && !((jStr r "quote").getD "").isEmpty)
      s!"missing provenance quote: {fc.compress}"
  let mdEn ← IO.FS.readFile (outEn / "report.md")
  for needle in ["## Fact conflicts (3)", "Alex Chen", "CTO", "VP Engineering",
                 "Alex Chen is CTO in KR", "Alex Chen serves as VP Engineering",
                 "Core Platform", "AI Infra", "Ontology Engine", "Review Console"] do
    ensure ((mdEn.splitOn needle).length > 1) s!"report.md (en) missing '{needle}'"
  for f in forbidden do
    ensure ((mdEn.splitOn f).length == 1) s!"report.md (en) contains forbidden '{f}'"
  let outKo := wr / "fact-conflict-ko"
  let (codeKo, errKo) ← runTool #["check", d.toString, "--no-kernel", "--lang", "ko", "--out", outKo.toString]
  ensure (codeKo == 1 && !crashed errKo) s!"ko exit {codeKo}: {errKo}"
  let mdKo ← IO.FS.readFile (outKo / "report.md")
  ensure ((mdKo.splitOn "## 사실 충돌 (3)").length > 1) "report.md (ko) missing '## 사실 충돌 (3)'"
  for f in forbidden do
    ensure ((mdKo.splitOn f).length == 1) s!"report.md (ko) contains forbidden '{f}'"
  return s!"3 conflicts reported in JSON and EN/KO Markdown with sources and quotes; many_to_many and equal attributes ignored"

/-- Non-overlapping `valid_from`/`valid_until` periods are treated as temporal
differences (not conflicts), while overlapping periods are reported as conflicts. -/
def testFactConflictTemporal : TestM String := do
  let sch := fcSchema
    [("Employee", [("name", "string")]), ("Company", [("name", "string")]), ("Team", [("name", "string")])]
    [("WORKS_FOR", "Employee", "Company", "many_to_one"),
     ("LEADS", "Employee", "Team", "one_to_one"),
     ("REPORTS_TO", "Employee", "Employee", "many_to_one")]
  let pgA := (Json.mkObj [
    ("schema", sch),
    ("entities", Json.arr #[
      fcEnt "e1" "Employee" [("name", "Alex Chen")] "Alex Chen",
      fcEnt "e2" "Employee" [("name", "Alice")] "Alice",
      fcEnt "c1" "Company" [("name", "Acme")] "Acme",
      fcEnt "t1" "Team" [("name", "Alpha")] "Alpha"]),
    ("relations", Json.arr #[
      -- Past job: 2020..2022 (disjoint from 2023..present)
      fcRel "r1" "WORKS_FOR" "e1" "c1" "Alex worked at Acme (2020-2022)" (some "2020-01-01") (some "2022-12-31"),
      -- Exact handoff boundary on 2024-06-01 (disjoint)
      fcRel "r2" "LEADS" "e1" "t1" "Alex led Alpha until 2024-06-01" none (some "2024-06-01"),
      -- Overlapping period: 2022-01-01..2024-06-30 vs 2024-01-01..2025-12-31
      fcRel "r3" "REPORTS_TO" "e1" "e2" "Alex reported to Alice in 2022-2024" (some "2022-01-01") (some "2024-06-30")])]).compress
  let pgB := (Json.mkObj [
    ("schema", sch),
    ("entities", Json.arr #[
      fcEnt "e1" "Employee" [("name", "Alex Chen")] "Alex Chen",
      fcEnt "e2" "Employee" [("name", "Bob")] "Bob",
      fcEnt "c1" "Company" [("name", "Globex")] "Globex",
      fcEnt "t1" "Team" [("name", "Beta")] "Beta"]),
    ("relations", Json.arr #[
      fcRel "r1" "WORKS_FOR" "e1" "c1" "Alex joined Globex in 2023" (some "2023-01-01") none,
      fcRel "r2" "LEADS" "e1" "t1" "Alex leads Beta from 2024-06-01" (some "2024-06-01") none,
      fcRel "r3" "REPORTS_TO" "e1" "e2" "Alex reported to Bob from 2024" (some "2024-01-01") (some "2025-12-31")])]).compress
  let d ← mkWs "fact-conflict-temporal" [("ontologies/old/pg.json", pgA), ("ontologies/new/pg.json", pgB)]
  let o ← check d
  let fcs := jArr o.json "fact_conflicts"
  ensure (fcs.size == 1) s!"expected only 1 overlapping conflict (REPORTS_TO), got {fcs.size}: {Json.arr fcs |>.compress}"
  let fc := fcs[0]!
  ensure (jStr fc "property" == some "REPORTS_TO") s!"unexpected property: {fc.compress}"
  let l := fc.getObjValD "left"
  let r := fc.getObjValD "right"
  ensure (jStr l "valid_from" == some "2024-01-01" && jStr r "valid_from" == some "2022-01-01")
    s!"temporal bounds not preserved: {fc.compress}"
  return "non-overlapping past facts and handoff boundary ignored; overlapping REPORTS_TO flagged with temporal bounds"

/-- `export --to auto-ontology-mcp` keeps `save_concept`, `set_relationship` and
`skipped` compatible with the contract schemas while forwarding `fact_conflicts`. -/
def testFactConflictExport : TestM String := do
  let wr ← workRoot
  let schA := fcSchema
    [("Employee", [("name", "string"), ("title", "string")]), ("Team", [("name", "string")])]
    [("MEMBER_OF", "Employee", "Team", "many_to_one")]
  let schB := fcSchema
    [("Staff", [("name", "string"), ("title", "string")]), ("Squad", [("name", "string")])]
    [("MEMBER_OF", "Staff", "Squad", "many_to_one")]
  let pgA := (Json.mkObj [
    ("schema", schA),
    ("entities", Json.arr #[
      fcEnt "e1" "Employee" [("name", "Alex Chen"), ("title", "CTO")] "Alex Chen is CTO",
      fcEnt "e2" "Employee" [("name", "Priya Natarajan"), ("title", "Staff Engineer")] "Priya is Staff Engineer",
      fcEnt "t1" "Team" [("name", "Core")] "Core"]),
    ("relations", Json.arr #[fcRel "r1" "MEMBER_OF" "e1" "t1" "Alex is in Core"])]).compress
  let pgB := (Json.mkObj [
    ("schema", schB),
    ("entities", Json.arr #[
      fcEnt "e1" "Staff" [("name", "Alex Chen"), ("title", "VP Engineering")] "Alex Chen is VP Engineering",
      fcEnt "e2" "Staff" [("name", "Priya Natarajan"), ("title", "Staff Engineer")] "Priya is Staff Engineer",
      fcEnt "t1" "Squad" [("name", "Core")] "Core"]),
    ("relations", Json.arr #[fcRel "r1" "MEMBER_OF" "e1" "t1" "Alex is in Core"])]).compress
  let d ← mkWs "fact-conflict-export" [("ontologies/a/pg.json", pgA), ("ontologies/b/pg.json", pgB)]
  let outDir := wr / "fact-conflict-export-out"
  let (code, err) ← runTool #["check", d.toString, "--no-kernel", "--lang", "en", "--out", outDir.toString]
  ensure (code ≤ 1 && !crashed err) s!"check exit {code}: {err}"
  let expFile := outDir / "export.json"
  let (eCode, eErr) ← runTool #["export", "--to", "auto-ontology-mcp", "--report", (outDir / "report.json").toString, "-o", expFile.toString]
  ensure (eCode == 0 && !crashed eErr) s!"export exit {eCode}: {eErr}"
  let e ← readJsonT expFile
  let schemas ← readJsonT (("contracts" : System.FilePath) / "auto-ontology-mcp" / "tool_schemas.json")
  let sc := jArr e "save_concept"
  let sr := jArr e "set_relationship"
  let fcs := jArr e "fact_conflicts"
  ensure (sc.size ≥ 1) s!"expected save_concept entries, got {sc.size}"
  ensure (sr.size ≥ 1) s!"expected set_relationship entries, got {sr.size}"
  for x in sc do
    let errs := validate (schemas.getObjValD "save_concept") x "save_concept"
    ensure errs.isEmpty s!"save_concept schema error: {errs}"
  for x in sr do
    let errs := validate (schemas.getObjValD "set_relationship") x "set_relationship"
    ensure errs.isEmpty s!"set_relationship schema error: {errs}"
  ensure (fcs.size == 1) s!"expected 1 exported fact_conflict, got {fcs.size}: {e.compress}"
  let fc := fcs[0]!
  ensure (jStr fc "entity_key" == some "Alex Chen" && jStr fc "property" == some "title")
    s!"unexpected exported conflict: {fc.compress}"
  -- Backward compatibility: a report without fact_conflicts still exports an empty array
  let emptyExp := exportAom (Json.mkObj [("mappings", Json.arr #[])])
  ensure ((jArr emptyExp "fact_conflicts").isEmpty) "empty report should export empty fact_conflicts array"
  return s!"exported {sc.size} save_concept, {sr.size} set_relationship (schema-valid) and {fcs.size} fact_conflicts"

/-! ## AI decision guardrails and layer authority bindings (MOL-23) -/

def buyerSellerFiles : List (String × String) :=
  let sym := ntFile [owlClass (A "Buyer"), owlClass (A "Seller"), owlClass (A "Party"),
    subOf (A "Buyer") (A "Party"), subOf (A "Seller") (A "Party"), disjWith (A "Buyer") (A "Seller")]
  let other := ntFile [owlClass (B "SideOne"), owlClass (B "SideTwo"), owlClass (B "Participant"),
    subOf (B "SideOne") (B "Participant"), subOf (B "SideTwo") (B "Participant"), disjWith (B "SideOne") (B "SideTwo")]
  let props := mappingsJson [("a:Buyer", "same", "b:SideOne"), ("a:Buyer", "same", "b:SideTwo")]
  [("ontologies/a/a.nt", sym), ("ontologies/b/b.nt", other), ("mappings/ai.json", props)]

/-- AI-submitted mappings and evidence-less or incomplete cases in `decisions/` are
rejected rather than promoted to trusted context, and recorded in `report.json`
and `report.md` with rejection reasons. -/
def testAiDecisionGuardrailReject : TestM String := do
  let aiDec := (Json.mkObj [
    ("by", Json.str "ai"),
    ("mappings", Json.arr #[
      Json.mkObj [("from", Json.str "a:Buyer"), ("to", Json.str "b:SideTwo"), ("relation", Json.str "same")]]),
    ("cases", Json.arr #[
      Json.mkObj [("id", Json.str "deal-no-evidence"), ("in", Json.arr #[Json.str "a:Buyer", Json.str "b:SideTwo"])],
      Json.mkObj [("id", Json.str "deal-empty-source"), ("in", Json.arr #[Json.str "a:Buyer", Json.str "b:SideTwo"]),
        ("quote", Json.str "Acme is Buyer"), ("source", Json.str "   ")],
      Json.mkObj [("id", Json.str "deal-no-table"), ("in", Json.arr #[Json.str "a:Buyer", Json.str "b:SideTwo"]),
        ("record_key", Json.str "rec_1")]])]).compress
  let o ← check (← mkWs "ai-dec-reject" (buyerSellerFiles ++ [("decisions/ai_attempt.json", aiDec)]))
  let r1 := row? o "a:Buyer" "b:SideOne"
  let r2 := row? o "a:Buyer" "b:SideTwo"
  let isResid (r : Option Json) := (r.bind (jBool · "residual")).getD false
  let isTrusted (r : Option Json) := (r.bind (jBool · "trusted")).getD false
  ensure (isResid r1 && isResid r2) s!"unbacked AI decision should not resolve residual: {r1.map (·.compress)} {r2.map (·.compress)}"
  ensure (!isTrusted r2) "AI mapping in decisions/ must not be promoted to trusted"
  ensure (statusOf o "a:Buyer" "b:SideTwo" != "match") s!"unexpected match: {statusOf o "a:Buyer" "b:SideTwo"}"
  let rej := jArr o.json "rejected_ai_decisions"
  ensure (rej.size == 4) s!"expected 4 rejected_ai_decisions (1 mapping + 3 cases), got {rej.size}: {(Json.arr rej).compress}"
  ensure (rej.any fun x => jStr x "kind" == some "mapping" && !((jStr x "reason").getD "").isEmpty)
    s!"missing rejected mapping entry: {(Json.arr rej).compress}"
  ensure ((rej.filter fun x => jStr x "kind" == some "case" && !((jStr x "reason").getD "").isEmpty).size == 3)
    s!"expected 3 rejected case entries: {(Json.arr rej).compress}"
  ensure ((o.md.splitOn "## Rejected AI decisions (4)").length > 1) "report.md missing Rejected AI decisions section"
  ensure ((o.md.splitOn "deal-no-evidence").length > 1 && (o.md.splitOn "a:Buyer same b:SideTwo").length > 1)
    "report.md missing rejected decision targets"
  return s!"rejected {rej.size} unbacked AI decisions (1 mapping, 3 cases); residual preserved"

/-- AI-submitted cases with valid quote+source or record_key+table evidence resolve
residual symmetry cleanly without triggering rejections. -/
def testAiDecisionEvidenceCases : TestM String := do
  -- (1) Original document quote + source
  let quoteDec := (Json.mkObj [
    ("by", Json.str "ai"),
    ("cases", Json.arr #[
      Json.mkObj [
        ("id", Json.str "deal-quote-1"),
        ("in", Json.arr #[Json.str "a:Buyer", Json.str "b:SideTwo"]),
        ("quote", Json.str "Acme Corp acted as Buyer (SideTwo) in Deal 1."),
        ("source", Json.str "contracts/deal-1.pdf#page=2")]])]).compress
  let oQuote ← check (← mkWs "ai-dec-quote" (buyerSellerFiles ++ [("decisions/ai_quote.json", quoteDec)]))
  ensure (statusOf oQuote "a:Buyer" "b:SideTwo" == "match") s!"quote case did not match Buyer/SideTwo: {statusOf oQuote "a:Buyer" "b:SideTwo"}"
  ensure (statusOf oQuote "a:Buyer" "b:SideOne" != "match") s!"Buyer/SideOne should not match: {statusOf oQuote "a:Buyer" "b:SideOne"}"
  ensure ((jArr oQuote.json "mappings").all fun r => !((jBool r "residual").getD false)) "residual remained after quote-backed AI case"
  ensure ((jArr oQuote.json "rejected_ai_decisions").isEmpty) "valid quote-backed AI case was rejected"
  -- (2) Database / store record_key + table
  let recDec := (Json.mkObj [
    ("by", Json.str "ai"),
    ("cases", Json.arr #[
      Json.mkObj [
        ("id", Json.str "deal-rec-2"),
        ("in", Json.arr #[Json.str "a:Buyer", Json.str "b:SideTwo"]),
        ("evidence", Json.mkObj [
          ("record_key", Json.str "deal_2_acme"),
          ("table", Json.str "erp_contracts")])]])]).compress
  let oRec ← check (← mkWs "ai-dec-record" (buyerSellerFiles ++ [("decisions/ai_record.json", recDec)]))
  ensure (statusOf oRec "a:Buyer" "b:SideTwo" == "match") s!"record case did not match Buyer/SideTwo: {statusOf oRec "a:Buyer" "b:SideTwo"}"
  ensure (statusOf oRec "a:Buyer" "b:SideOne" != "match") s!"Buyer/SideOne should not match: {statusOf oRec "a:Buyer" "b:SideOne"}"
  ensure ((jArr oRec.json "mappings").all fun r => !((jBool r "residual").getD false)) "residual remained after record-backed AI case"
  ensure ((jArr oRec.json "rejected_ai_decisions").isEmpty) "valid record-backed AI case was rejected"
  return "quote+source and record_key+table AI cases both resolved Buyer/SideTwo residual to match"

/-- `layers/` authority metadata is parsed at layer, concept, and mapping levels,
emitted in `report.json` and `report.md`, and missing authority on `by: "ai"`
layer entries produces warnings. -/
def testLayerAuthority : TestM String := do
  let sales := ntFile [owlClass (A "Account"), owlClass (A "Lead"), disjWith (A "Account") (A "Lead")]
  let fin := ntFile [owlClass (B "Customer"), owlClass (B "Prospect"), disjWith (B "Customer") (B "Prospect")]
  let layerBacked := (Json.mkObj [
    ("by", Json.str "ai"),
    ("authority", Json.mkObj [
      ("source", Json.str "Data Governance Handbook"),
      ("version", Json.str "2026.1")]),
    ("concepts", Json.arr #[
      Json.mkObj [
        ("name", Json.str "Party"),
        ("description", Json.str "Any external party.")],
      Json.mkObj [
        ("name", Json.str "PayingCustomer"),
        ("description", Json.str "A paying legal entity."),
        ("broader", Json.arr #[Json.str "Party"]),
        ("authority", Json.mkObj [
          ("source", Json.str "Finance Policy §3.2"),
          ("quote", Json.str "PayingCustomer is any legal entity with an active invoice."),
          ("version", Json.str "2026.2")])]]),
    ("mappings", Json.arr #[
      Json.mkObj [
        ("from", Json.str "policy:PayingCustomer"),
        ("to", Json.str "sales:Account"),
        ("relation", Json.str "same"),
        ("confidence", Json.num ⟨9, 1⟩),
        ("authority", Json.mkObj [
          ("source", Json.str "Sales-Finance Alignment Memo"),
          ("quote", Json.str "Sales Account maps 1:1 to PayingCustomer."),
          ("version", Json.str "2026.3")])],
      Json.mkObj [
        ("from", Json.str "policy:PayingCustomer"),
        ("to", Json.str "fin:Customer"),
        ("relation", Json.str "same"),
        ("confidence", Json.num ⟨9, 1⟩)]])]).compress
  let layerUnbacked := (Json.mkObj [
    ("by", Json.str "ai"),
    ("concepts", Json.arr #[
      Json.mkObj [
        ("name", Json.str "UnverifiedLead"),
        ("description", Json.str "Unbacked AI concept.")]]),
    ("mappings", Json.arr #[
      Json.mkObj [
        ("from", Json.str "policy:UnverifiedLead"),
        ("to", Json.str "sales:Lead"),
        ("relation", Json.str "same"),
        ("confidence", Json.num ⟨8, 1⟩)]])]).compress
  let d ← mkWs "layer-authority" [
    ("ontologies/sales/s.nt", sales),
    ("ontologies/fin/f.nt", fin),
    ("layers/policy/backed.json", layerBacked),
    ("layers/policy/unbacked.json", layerUnbacked)]
  let o ← check d
  let auths := jArr o.json "layer_authorities"
  -- 2 backed concepts (Party inherits layer authority, PayingCustomer overrides) + 2 backed mappings
  ensure (auths.size == 4) s!"expected 4 layer_authorities, got {auths.size}: {(Json.arr auths).compress}"
  let findAuth (kind target : String) := auths.find? fun x =>
    jStr x "kind" == some kind && jStr x "target" == some target
  let some partyAuth := findAuth "concept" "policy:Party" | throw "missing layer-level inherited authority for policy:Party"
  ensure (jStr (partyAuth.getObjValD "authority") "source" == some "Data Governance Handbook") s!"bad Party authority: {partyAuth.compress}"
  let some custAuth := findAuth "concept" "policy:PayingCustomer" | throw "missing concept-level authority for policy:PayingCustomer"
  ensure (jStr (custAuth.getObjValD "authority") "source" == some "Finance Policy §3.2" &&
          jStr (custAuth.getObjValD "authority") "version" == some "2026.2") s!"bad PayingCustomer authority: {custAuth.compress}"
  let some mapRow := row? o "policy:PayingCustomer" "sales:Account" | throw "missing mapping row for PayingCustomer / Account"
  ensure (jStr (mapRow.getObjValD "authority") "source" == some "Sales-Finance Alignment Memo")
    s!"mapping row missing authority: {mapRow.compress}"
  ensure ((o.md.splitOn "## Layer authorities (4)").length > 1) "report.md missing Layer authorities section"
  ensure ((o.md.splitOn "Finance Policy §3.2").length > 1 && (o.md.splitOn "Sales-Finance Alignment Memo").length > 1)
    "report.md missing authority document citations"
  let warns := jStrs o.json "warnings"
  ensure (warns.any fun w => (w.splitOn "policy:UnverifiedLead").length > 1 && (w.splitOn "missing authority").length > 1)
    s!"missing warning for unbacked AI layer concept: {warns}"
  ensure (warns.any fun w => (w.splitOn "sales:Lead").length > 1 && (w.splitOn "missing authority").length > 1)
    s!"missing warning for unbacked AI layer mapping: {warns}"
  ensure ((o.md.splitOn "Warnings (2):").length > 1) "report.md missing Warnings for unbacked AI layer entries"
  return s!"{auths.size} layer authorities reported (layer/concept/mapping) and {warns.size} missing-authority warnings emitted"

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
  ⟨"export_join_names_from_output", testJoinNames⟩,
  ⟨"iri_public_term_new_rule", testPublicTermRule⟩,
  ⟨"unmarked_iri_refuted_is_discarded", testUnmarkedIri⟩,
  ⟨"power_shown_and_no_trust_no_match", testPowerAndTrust⟩,
  ⟨"buyer_seller_symmetry_residual_then_decided", testBuyerSeller⟩,
  ⟨"harmless_changes_keep_verdicts", testHarmless⟩,
  ⟨"self_contradiction_reported", testSelfContradiction⟩,
  ⟨"items_minimal_case_action_plain_text", testItems⟩,
  ⟨"new_ontology_keeps_verdicts", testNewOntology⟩,
  ⟨"baseline_reports_changed_verdicts", testBaseline⟩,
  ⟨"reader_undeclared_rdfs_terms", testUndeclaredRdfs⟩,
  ⟨"reader_turtle_rdfxml_same_as_ntriples", testTurtleRdfXml⟩,
  ⟨"reader_unread_files_listed_exit_2", testUnreadFiles⟩,
  ⟨"all_some_values_empty_found", testAllSomeEmpty⟩,
  ⟨"owl2_dl_axioms_and_reverse_defs", testOwl2DlAxioms⟩,
  ⟨"schema_review_held_facts", testSchemaReview⟩,
  ⟨"schema_review_shadow_blind_spots", testSchemaReviewShadow⟩,
  ⟨"reader_rdf_individual_values", testRdfValues⟩,
  ⟨"fact_conflict_detection", testFactConflictDetection⟩,
  ⟨"fact_conflict_temporal", testFactConflictTemporal⟩,
  ⟨"fact_conflict_export", testFactConflictExport⟩,
  ⟨"ai_decisions_reject_unbacked_mappings_and_cases", testAiDecisionGuardrailReject⟩,
  ⟨"ai_decisions_evidence_cases_resolve_residual", testAiDecisionEvidenceCases⟩,
  ⟨"layer_authority_parsing_report_and_warnings", testLayerAuthority⟩,
  ⟨"input_errors_exit_2", testInputErrors⟩,
  ⟨"fuzz_inputs_never_crash", testFuzz⟩]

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
  -- the working folders are kept only when something failed
  if failed == 0 then IO.FS.removeDirAll (← workRoot)
  else IO.println s!"working folders kept in {← workRoot}"
  return if failed == 0 then 0 else 1
