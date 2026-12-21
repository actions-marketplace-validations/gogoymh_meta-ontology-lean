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

initialize demoCheckTaskRef : IO.Ref (Option (Task (Except IO.Error (UInt32 × Json)))) ← IO.mkRef none

def runDemoCheckUncached : IO (UInt32 × Json) := do
  let demoOut ← demoOut
  if ← demoOut.pathExists then IO.FS.removeDirAll demoOut
  let o ← IO.Process.output { cmd := ((".lake" : System.FilePath) / "build" / "bin" / "meta-ontology").toString,
                              args := #["check", "demo", "--out", demoOut.toString, "--lang", "en"] }
  let j ← match ← readJsonFile (demoOut / "report.json") with
    | .ok j => pure j
    | .error e => throw (IO.userError s!"no report: {e} {o.stderr}")
  return (o.exitCode, j)

def startDemoCheck : IO (Task (Except IO.Error (UInt32 × Json))) := do
  match ← demoCheckTaskRef.get with
  | some t => return t
  | none =>
    let t ← IO.asTask runDemoCheckUncached Task.Priority.dedicated
    demoCheckTaskRef.set (some t)
    return t

def runDemoCheck : IO (UInt32 × Json) := do
  let t ← startDemoCheck
  IO.ofExcept (← IO.wait t)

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

/-- The parallel path (MOL-112: tasks with private rule copies, results replayed in
sequential order) gives the report the sequential path gives. The demo has 1,000 times
fewer rules than the threshold, so the threshold is lowered to 0 for this run. -/
def testParallelSameReport : TestM String := do
  let out := (← workRoot) / "demo-par-out"
  if ← out.pathExists then IO.FS.removeDirAll out
  let o ← IO.Process.output { cmd := ((".lake" : System.FilePath) / "build" / "bin" / "meta-ontology").toString,
                              args := #["check", "demo", "--out", out.toString, "--lang", "en"],
                              env := #[("META_ONTOLOGY_PAR_MIN_RULES", some "0"), ("META_ONTOLOGY_TASKS", some "4"),
                                       ("META_ONTOLOGY_THREADS", none)] }
  ensure ((o.stderr.splitOn "rules, 4 tasks a step").length > 1) "the parallel path did not run"
  let j ← readJsonFile (out / "report.json")
  let exp ← readJsonFile (("demo" : System.FilePath) / "expected" / "report.json")
  ensure (j == exp) "the report with 4 parallel tasks differs from demo/expected/report.json"
  return "check demo/ with 4 parallel tasks equals demo/expected/report.json (14 difference, 28 unconfirmed, 5 match)"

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
  -- OA-299 / AOM pitfalls._forms table pluralization rules over contract 1.0 outputs
  let pluralCases : List (String × String) := [
    ("Branch", "branches"), ("Box", "boxes"), ("Dish", "dishes"),
    ("Address", "addresses"), ("Class", "classes"), ("Repairs", "repairs"),
    ("Company", "companies"), ("Copy", "copies"), ("Day", "days"),
    ("Survey", "surveys"), ("Biy", "biys"), ("Deploy", "deploys"),
    ("Guy", "guys"), ("Y", "ys")]
  for (tn, wantTbl) in pluralCases do
    ensure (aomTable tn == wantTbl) s!"aomTable {tn} = {aomTable tn}, expected {wantTbl}"
  let mkPluralDoc : String := Id.run do
    let mut tys : Array Json := #[]
    let mut ents : Array Json := #[]
    let mut idx := 0
    for (tn, _) in pluralCases do
      tys := tys.push (Json.mkObj [("name", Json.str tn), ("keys", Json.arr #[Json.str "name"]),
        ("properties", Json.mkObj [("name", Json.mkObj [("type", "string")])])])
      idx := idx + 1
      ents := ents.push (Json.mkObj [("id", Json.str s!"e{idx}a"), ("type", Json.str tn), ("properties", Json.mkObj [("name", Json.str s!"{tn}_1")])])
      ents := ents.push (Json.mkObj [("id", Json.str s!"e{idx}b"), ("type", Json.str tn), ("properties", Json.mkObj [("name", Json.str s!"{tn}_2")])])
    return (Json.mkObj [
      ("schema", Json.mkObj [("entity_types", Json.arr tys), ("relation_types", Json.arr #[]), ("constraints", Json.arr #[])]),
      ("entities", Json.arr ents), ("relations", Json.arr #[])]).compress
  let pluralDir ← mkWs "join-rule-oa299" [("ontologies/x/pg.json", mkPluralDoc), ("ontologies/y/pg.json", mkPluralDoc)]
  let ePlural := exportAom (← check pluralDir).json
  let wantPlural := (pluralCases.toArray.map fun (_, tbl) => s!"{tbl}.name={tbl}.name").qsort (· < ·)
  ensure (joinsOf ePlural == wantPlural) s!"OA-299 joins {joinsOf ePlural}, expected {wantPlural}"
  ensure (jArr ePlural "skipped").isEmpty s!"OA-299 skipped {(jArr ePlural "skipped").size}"
  return s!"contract 1.1: {want11.size} joins from the output; contract 1.0: 2 joins by rule, 2 skipped (제품, 직원), {pluralCases.length} OA-299 plural forms; no rule join for {seen}"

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

/-- A 'same' mapping with cases is a match only when the evidence singles out its
target: another class of the target's ontology with exactly the same cases, which no
check rejects in its place, leaves it unconfirmed (`indistinguishable`, the rival
named). When the rival holds other cases, or a rule tells it apart, the match stays
(bench/realdata/match-rules.md, rule `identifiable`). -/
def testMatchNeedsDistinguishableTarget : TestM String := do
  let a := [owlClass (A "Person"), owlClass (A "Reviewer"), owlClass (A "Author"),
    subOf (A "Reviewer") (A "Person"), subOf (A "Author") (A "Person"), subOf (A "Reviewer") (A "Author")]
  let ca := [("Person", "p3"), ("Author", "w3"), ("Reviewer", "r1"), ("Reviewer", "r2")]
  let b (extra : List String) := [owlClass (B "Human"), owlClass (B "Judge"), owlClass (B "PCMember"), owlClass (B "Writer"),
    subOf (B "Judge") (B "Human"), subOf (B "PCMember") (B "Human"), subOf (B "Writer") (B "Human")] ++ extra
  let cb (pc : List String) := [("Human", "p3"), ("Writer", "w3"), ("Judge", "r1"), ("Judge", "r2"),
    ("Writer", "r1"), ("Writer", "r2")] ++ pc.map (("PCMember", ·))
  let ai := mappingsJson [("a:Reviewer", "same", "b:Judge")]
  let files (bx : List String) (pc : List String) (withAi : Bool := false) : List (String × String) :=
    [("ontologies/a/a.nt", ntFile a), ("ontologies/a/cases.json", casesJson ca),
     ("ontologies/b/b.nt", ntFile (b bx)), ("ontologies/b/cases.json", casesJson (cb pc))] ++
    (if withAi then [("mappings/ai.json", ai)] else [])
  let reviewerRows (o : Out) := (jArr o.json "mappings").filter fun r =>
    (jStr r "source" == some "a:Reviewer" || jStr r "target" == some "a:Reviewer") && jStr r "relation" == some "same"
  -- 1. b:PCMember holds exactly b:Judge's cases and nothing in b, in the data or
  -- in the definitions, tells them apart
  let both := [subOf (B "Judge") (B "Writer"), subOf (B "PCMember") (B "Writer")]
  let o1 ← check (← mkWs "rival-same-cases" (files both ["r1", "r2"]))
  let m1 := matchesOf o1
  ensure (!(m1.any fun m => (m.splitOn "a:Reviewer").length > 1)) s!"a:Reviewer matched although b:Judge and b:PCMember hold the same cases: {m1}"
  let rows1 := reviewerRows o1
  let some r1 := rows1.find? (jStr · "reason" == some "indistinguishable")
    | throw s!"no 'same' row for a:Reviewer with reason indistinguishable: {rows1.map (·.compress)}"
  ensure (jStr r1 "status" == some "unconfirmed") s!"status {(jStr r1 "status").getD ""}"
  let rival := (r1.getObjValD "rival" |>.getObjValAs? String "class").toOption.getD ""
  let other := if jStr r1 "target" == some "b:Judge" then "b:PCMember" else "b:Judge"
  ensure (rival == other) s!"rival {rival}, expected {other}"
  ensure ((r1.getObjValAs? Nat "power_data").toOption.getD 0 + (r1.getObjValAs? Nat "power_structure").toOption.getD 0 ==
          (r1.getObjValD "power" |>.getObjValAs? Nat "caught").toOption.getD 99) "power_data + power_structure is not power.caught"
  ensure (m1.contains "a:Person=b:Human") s!"a:Person / b:Human, with no rival, is not a match: {m1}"
  -- 2. the rival holds other cases: the data tells them apart
  let o2 ← check (← mkWs "rival-other-cases" (files both ["r1"]))
  let s2 := statusOf o2 "a:Reviewer" "b:Judge"
  ensure (s2 == "match") s!"with other cases in b:PCMember, a:Reviewer / b:Judge is {s2}"
  -- 3. the same cases, but a rule tells them apart: in a every reviewer is an author,
  -- and in b a PC member is not said to be a writer
  let o3 ← check (← mkWs "rival-rule" (files [subOf (B "Judge") (B "Writer")] ["r1", "r2"]))
  let some r3 := row? o3 "a:Reviewer" "b:Judge" | throw "no row for a:Reviewer / b:Judge"
  ensure (jStr r3 "status" == some "match") s!"with a rule telling the rival apart: {(jStr r3 "status").getD ""} ({(jStr r3 "reason").getD ""}) rival {(r3.getObjValD "rival").compress}"
  ensure (r3.getObjValD "rival" == .null) "a rival is named although a rule rejects it"
  -- 4. the same cases and no rule, but an AI proposal favours b:Judge over b:PCMember,
  -- which only the data proposes: the definitions choose, as among passing candidates
  let o4 ← check (← mkWs "rival-definitions" (files both ["r1", "r2"] (withAi := true)))
  let some r4 := row? o4 "a:Reviewer" "b:Judge" | throw "no row for a:Reviewer / b:Judge with the AI proposal"
  ensure (jStr r4 "status" == some "match") s!"with an AI proposal for b:Judge: {(jStr r4 "status").getD ""} ({(jStr r4 "reason").getD ""})"
  let sc := (r4.getObjValD "same_cases_rival" |>.getObjValAs? String "class").toOption.getD ""
  ensure (sc == "b:PCMember") s!"same_cases_rival {sc}, expected b:PCMember"
  return s!"same cases, nothing between them: {(jStr r1 "source").getD ""} / {(jStr r1 "target").getD ""} unconfirmed, rival {rival}; other cases: {s2}; told apart by a rule: match; favoured by an AI proposal: match (same_cases_rival {sc})"

/-- Cases an AI typed test a 'same' mapping, they never ground it
(`bench/realdata/match-rules.md` Part 2, rule `tests_only`; `MatchRule`). With the
same ontologies and things, unmarked cases keep every match; marked `by: ai` they
leave unconfirmed (`cases_not_independent`) a candidate only the cases proposed, a
mapping whose target has a rival with the same cases, and one whose target has no
neighbour the cases refute, while a proposed mapping with refuted neighbours stays a
match. One thing a person puts in both classes, or a person's line, makes it a match. -/
def testAiTypedCasesTestNotGround : TestM String := do
  let a (extra : List String) := [owlClass (A "Person"), owlClass (A "Reviewer"), owlClass (A "Author"), owlClass (A "Topic"),
    subOf (A "Reviewer") (A "Person"), subOf (A "Author") (A "Person")] ++ extra
  let b (extra : List String) := [owlClass (B "Human"), owlClass (B "Judge"), owlClass (B "Writer"), owlClass (B "Subject"),
    subOf (B "Judge") (B "Human"), subOf (B "Writer") (B "Human")] ++ extra
  let ca := [("Person", "p1"), ("Author", "w1"), ("Author", "w2"), ("Reviewer", "r1"), ("Reviewer", "r2"), ("Topic", "t1")]
  let cb (extra : List (String × String)) := [("Human", "p1"), ("Writer", "w1"), ("Writer", "w2"), ("Judge", "r1"), ("Judge", "r2"),
    ("Subject", "t1")] ++ extra
  let cases (by_ : Option String) (cs : List (String × String)) : String :=
    (Json.mkObj ((match by_ with | some x => [("by", Json.str x)] | none => []) ++
      [("cases", Json.arr (cs.toArray.map fun (t, k) => Json.mkObj [("type", Json.str t), ("key", Json.str k)]))])).compress
  -- AI proposals for three pairs; a:Author / b:Writer only the shared cases propose
  let ai := mappingsJson [("a:Person", "same", "b:Human"), ("a:Reviewer", "same", "b:Judge"), ("a:Topic", "same", "b:Subject")]
  let files (by_ : Option String) (bx : List String) (cbx : List (String × String)) (extra : List (String × String) := []) :=
    [("ontologies/a/a.nt", ntFile (a [])), ("ontologies/a/cases.json", cases by_ ca),
     ("ontologies/b/b.nt", ntFile (b bx)), ("ontologies/b/cases.json", cases by_ (cb cbx)),
     ("mappings/ai.json", ai)] ++ extra
  let failed (o : Out) (x y : String) : String × String × String :=
    match row? o x y with
    | some r => ((jStr r "status").getD "", (jStr r "reason").getD "",
                 ((r.getObjValD "independence").getObjValAs? String "failed").toOption.getD "")
    | none => ("absent", "", "")
  -- 1. unmarked cases: facts, as before; every pair is a match
  let o0 ← check (← mkWs "ai-typed-facts" (files none [] []))
  for (x, y) in [("a:Person", "b:Human"), ("a:Reviewer", "b:Judge"), ("a:Author", "b:Writer"), ("a:Topic", "b:Subject")] do
    ensure (statusOf o0 x y == "match") s!"unmarked cases: {x} / {y} is {statusOf o0 x y}"
  -- 2. the same things typed by an AI
  let o1 ← check (← mkWs "ai-typed" (files (some "ai:test-model") [] []))
  for (x, y) in [("a:Person", "b:Human"), ("a:Reviewer", "b:Judge")] do
    ensure (statusOf o1 x y == "match") s!"AI-typed, proposed, neighbours refuted: {x} / {y} is {statusOf o1 x y}"
  let some rp := row? o1 "a:Reviewer" "b:Judge" | throw "no row for a:Reviewer / b:Judge"
  ensure (rp.getObjValD "cases_typed_by_ai" == Json.bool true) s!"cases_typed_by_ai {(rp.getObjValD "cases_typed_by_ai").compress}"
  let nbT := ((rp.getObjValD "neighbours_refuted").getObjValD "target" |>.getObjValAs? Nat "refuted").toOption.getD 0
  ensure (nbT ≥ 1) s!"neighbours_refuted {(rp.getObjValD "neighbours_refuted").compress}"
  let f1 := failed o1 "a:Author" "b:Writer"
  ensure (f1 == ("unconfirmed", "cases_not_independent", "no_other_ground")) s!"only the cases propose a:Author / b:Writer: {f1}"
  let f2 := failed o1 "a:Topic" "b:Subject"
  ensure (f2 == ("unconfirmed", "cases_not_independent", "no_neighbour_refuted")) s!"no neighbour of b:Subject: {f2}"
  ensure ((o1.md.splitOn "Backed only by AI-typed cases").length > 1) "the report has no line for the AI-typed cases"
  -- 3. b:PCMember holds exactly b:Judge's things; the AI proposal out-ranks it by the
  -- definitions (MOL-129), but with AI-typed cases that is the proposal confirming itself
  let pc := [owlClass (B "PCMember"), subOf (B "PCMember") (B "Human")]
  let pcCases := [("PCMember", "r1"), ("PCMember", "r2")]
  let o2f ← check (← mkWs "ai-typed-rival-facts" (files none pc pcCases))
  ensure (statusOf o2f "a:Reviewer" "b:Judge" == "match") s!"unmarked, rival out-ranked: {statusOf o2f "a:Reviewer" "b:Judge"}"
  let o2 ← check (← mkWs "ai-typed-rival" (files (some "ai") pc pcCases))
  let f3 := failed o2 "a:Reviewer" "b:Judge"
  ensure (f3 == ("unconfirmed", "cases_not_independent", "rival")) s!"AI-typed with a same-cases rival: {f3}"
  -- 4. the way back: one thing a person puts in both classes, or a person's line
  let o3 ← check (← mkWs "ai-typed-person-case" (files (some "ai") [] []
    [("decisions/case.json", "{\"cases\": [{\"key\": \"t1\", \"in\": [\"a:Topic\", \"b:Subject\"]}]}")]))
  ensure (statusOf o3 "a:Topic" "b:Subject" == "match") s!"after a person's case: {failed o3 "a:Topic" "b:Subject"}"
  let o4 ← check (← mkWs "ai-typed-person-line" (files (some "ai") [] []
    [("decisions/d.json", mappingsJson [("a:Author", "same", "b:Writer")])]))
  ensure (statusOf o4 "a:Author" "b:Writer" == "match") s!"after a person's line: {failed o4 "a:Author" "b:Writer"}"
  return s!"unmarked: 4 matches; AI-typed: proposed with refuted neighbours match, {f1.2.2} / {f2.2.2} / {f3.2.2} unconfirmed; a person's case or line: match"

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
  ensure (statusOf clean "core:Customer" "a:Person" != "discarded") "clean path discarded"
  -- the two layer mappings carry the same evidence, so either may be the one refuted;
  -- which one does not depend on the order they are written in (MOL-78)
  let dropped (st : String) : Bool := st == "discarded" || st == "conflict"
  let stV := statusOf bad "core:Vendor" "b:Human"
  let stC := statusOf bad "core:Customer" "a:Person"
  ensure (dropped stV || dropped stC) s!"neither path refuted: core:Vendor / b:Human {stV}, core:Customer / a:Person {stC}"
  ensure (!(dropped stV && dropped stC)) s!"both paths refuted: {stV}, {stC}"
  let some it := (caughtItem clean bad "b:Human" "core") <|> (caughtItem clean bad "a:Person" "core")
    | throw "no item about the path through core"
  let which := if dropped stV then s!"core:Vendor / b:Human {stV}" else s!"core:Customer / a:Person {stC}"
  return s!"{which}: {(jStr it "title").getD ""}"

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
      -- and every rule has a countermodel of the others (`minimal_of_check`); core rules always do
      if it.rules.all (·.rule.isCore) then
        ensure it.minimality.proved s!"item {it.id}: core rule set without a countermodel per rule"
    if let some ms := it.minimality.models? then
      ensure (minimalCheck (it.rules.map (·.rule)).toList it.claim ms)
        s!"item {it.id}: minimality witnesses do not check"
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

/-! ## Labels: numbered IRIs matched by name (MOL-89) -/

/-- Two ontologies whose class IRIs are numbers (OBO style) meet only through
their labels: `rdfs:label`, `skos:prefLabel` and `oboInOwl:hasExactSynonym`
(a literal, or a node with an `rdfs:label`), read from Turtle and from OWL
Functional syntax. A related synonym is no name (only a `synonym` candidate);
a name two classes of one ontology share is left to a person, not picked. -/
def testLabelCandidates : TestM String := do
  let mo := String.intercalate "\n" [
    "@prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> .",
    "@prefix owl: <http://www.w3.org/2002/07/owl#> .",
    "@prefix skos: <http://www.w3.org/2004/02/skos/core#> .",
    "@prefix oio: <http://www.geneontology.org/formats/oboInOwl#> .",
    "@prefix : <http://mo.test/obo/> .",
    ":MA_0000001 a owl:Class ; rdfs:label \"heart\" .",
    ":MA_0000002 a owl:Class ; skos:prefLabel \"left lung\" .",
    ":MA_0000005 a owl:Class ; rdfs:label \"eye\" .",
    ":MA_0000006 a owl:Class ; rdfs:label \"eyeball\" ; oio:hasExactSynonym \"Eye\" .",
    ":MA_0000007 a owl:Class ; rdfs:label \"renal organ\" ; oio:hasRelatedSynonym \"kidney\" .",
    ":MA_0000008 a owl:Class ; rdfs:label \"lien\" ; oio:hasExactSynonym [ a oio:Synonym ; rdfs:label \"spleen\" ] .",
    ":MA_0000009 a owl:Class ; rdfs:label \"heart wall\" ; rdfs:subClassOf :MA_0000001 ."] ++ "\n"
  let hu := String.intercalate "\n" [
    "Prefix(:=<http://hu.test/nci#>)",
    "Prefix(rdfs:=<http://www.w3.org/2000/01/rdf-schema#>)",
    "Prefix(skos:=<http://www.w3.org/2004/02/skos/core#>)",
    "Prefix(oio:=<http://www.geneontology.org/formats/oboInOwl#>)",
    "Ontology(<http://hu.test/nci>",
    "  Declaration(Class(:NCI_C12727))",
    "  Declaration(Class(:NCI_C12468))",
    "  Declaration(Class(:NCI_C12401))",
    "  Declaration(Class(:NCI_C12415))",
    "  Declaration(Class(:NCI_C12432))",
    "  AnnotationAssertion(rdfs:label :NCI_C12727 \"Heart\")",
    "  AnnotationAssertion(oio:hasExactSynonym :NCI_C12468 \"Left_Lung\")",
    "  AnnotationAssertion(skos:prefLabel :NCI_C12401 \"Eye\")",
    "  AnnotationAssertion(rdfs:label :NCI_C12415 \"Kidney\")",
    "  AnnotationAssertion(rdfs:label :NCI_C12432 \"Spleen\")",
    ")"] ++ "\n"
  let d ← mkWs "label-candidates" [("ontologies/mo/mo.ttl", mo), ("ontologies/hu/hu.ofn", hu)]
  let ws ← loadWorkspace d
  let keysOf (iri : String) : Array String :=
    match ws.sig.lookup iri with
    | some i => ws.sig.labelKeys.getD i #[]
    | none => #[]
  ensure (keysOf "http://mo.test/obo/MA_0000002" == #["leftlung"]) s!"prefLabel keys: {keysOf "http://mo.test/obo/MA_0000002"}"
  ensure (keysOf "http://mo.test/obo/MA_0000008" == #["lien", "spleen"]) s!"exact synonym node keys: {keysOf "http://mo.test/obo/MA_0000008"}"
  ensure (keysOf "http://mo.test/obo/MA_0000007" == #["renalorgan"]) s!"a related synonym read as a name: {keysOf "http://mo.test/obo/MA_0000007"}"
  ensure (keysOf "http://hu.test/nci#NCI_C12468" == #["leftlung"]) s!"Functional exact synonym keys: {keysOf "http://hu.test/nci#NCI_C12468"}"
  let o ← check d
  let relOf (a b : String) : String := match row? o a b with
    | some r => (jStr r "relation").getD "-"
    | none => "absent"
  let fromOf (a b : String) : Array String := match row? o a b with
    | some r => jStrs (r.getObjValD "evidence") "from"
    | none => #[]
  for (a, b) in [("mo:MA_0000001", "hu:NCI_C12727"), ("mo:MA_0000002", "hu:NCI_C12468"), ("mo:MA_0000008", "hu:NCI_C12432")] do
    ensure (relOf a b == "same") s!"{a} / {b}: {relOf a b}"
    ensure (fromOf a b == #["label"]) s!"{a} / {b} evidence {fromOf a b}"
  -- 'eye' names two classes of mo: both pairs are residual, neither is chosen
  for a in ["mo:MA_0000005", "mo:MA_0000006"] do
    let some r := row? o a "hu:NCI_C12401" | throw s!"no row for {a} / hu:NCI_C12401"
    ensure (jStr r "reason" == some "name_shared_in_one_ontology" && (r.getObjValD "residual") == Json.bool true &&
      relOf a "hu:NCI_C12401" == "-") s!"{a} / hu:NCI_C12401: {r.compress}"
  -- a related synonym is no name: it makes a weaker `synonym` candidate, not a label one
  ensure (fromOf "mo:MA_0000007" "hu:NCI_C12415" == #["synonym"] && relOf "mo:MA_0000007" "hu:NCI_C12415" == "same")
    s!"related synonym 'kidney': {(row? o "mo:MA_0000007" "hu:NCI_C12415").map (·.compress)}"
  let resid := (jArr o.json "mappings").filter fun r => (r.getObjValD "residual") == Json.bool true
  ensure (resid.size == 2) s!"{resid.size} residual rows"
  return s!"3 pairs joined by labels alone (label, prefLabel, exact synonym), 2 residual for the name 'eye' shared in mo, related synonym only a synonym candidate"

/-! ## Related synonyms: weaker candidates, labels first (MOL-99) -/

/-- Related synonyms (`oboInOwl:hasRelatedSynonym`, as a literal or as a node
with an `rdfs:label`, and `skos:altLabel`) are read from RDF/XML, Turtle and
OWL/XML as synonym keys, never as names. They make a `synonym` candidate only
(a) when neither class has a name or label candidate in the other ontology,
(b) through a key no ontology gives two of its classes, and (c) one to one.
Broad synonyms are not read. -/
def testSynonymCandidates : TestM String := do
  let cls (id label : String) (extra : String := "") : String :=
    s!"  <owl:Class rdf:about=\"http://mo.test/syn#{id}\"><rdfs:label>{label}</rdfs:label>{extra}</owl:Class>"
  let rel (v : String) : String := s!"<oboInOwl:hasRelatedSynonym>{v}</oboInOwl:hasRelatedSynonym>"
  let mo := String.intercalate "\n" [
    "<?xml version=\"1.0\"?>",
    "<rdf:RDF xmlns:rdf=\"http://www.w3.org/1999/02/22-rdf-syntax-ns#\" xmlns:rdfs=\"http://www.w3.org/2000/01/rdf-schema#\"",
    "  xmlns:owl=\"http://www.w3.org/2002/07/owl#\" xmlns:oboInOwl=\"http://www.geneontology.org/formats/oboInOwl#\">",
    cls "MA_1" "nasal passage" "<oboInOwl:hasRelatedSynonym rdf:resource=\"http://mo.test/syn#genid1\"/>",
    "  <rdf:Description rdf:about=\"http://mo.test/syn#genid1\"><rdfs:label>nasal cavity</rdfs:label></rdf:Description>",
    cls "MA_2" "pancreas" (rel "endocrine pancreas"),
    cls "MA_4" "cranial nerve ix" (rel "ninth nerve"),
    cls "MA_5" "glossopharyngeal" (rel "ninth nerve"),
    cls "MA_6" "eye",
    cls "MA_7" "eyeball" (rel "eye"),
    cls "MA_8" "gland x" (rel "alpha gland" ++ rel "beta gland"),
    cls "MA_9" "spleen",
    cls "MA_10" "skeleton",
    "</rdf:RDF>"] ++ "\n"
  let hu := String.intercalate "\n" [
    "@prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> .",
    "@prefix owl: <http://www.w3.org/2002/07/owl#> .",
    "@prefix skos: <http://www.w3.org/2004/02/skos/core#> .",
    "@prefix oio: <http://www.geneontology.org/formats/oboInOwl#> .",
    "@prefix : <http://hu.test/syn#> .",
    ":NCI_1 a owl:Class ; rdfs:label \"Nasal Cavity\" .",
    ":NCI_2 a owl:Class ; rdfs:label \"Pancreas\" .",
    ":NCI_3 a owl:Class ; rdfs:label \"Endocrine Pancreas\" .",
    ":NCI_4 a owl:Class ; rdfs:label \"Ninth Nerve\" .",
    ":NCI_5 a owl:Class ; rdfs:label \"Eye\" .",
    ":NCI_6 a owl:Class ; rdfs:label \"Alpha gland\" .",
    ":NCI_7 a owl:Class ; rdfs:label \"Beta gland\" .",
    ":NCI_8 a owl:Class ; rdfs:label \"Lien\" ; skos:altLabel \"Spleen\" .",
    ":NCI_9 a owl:Class ; rdfs:label \"Bone\" ; oio:hasBroadSynonym \"skeleton\" ."] ++ "\n"
  let d ← mkWs "synonym-candidates" [("ontologies/mo/mo.rdf", mo), ("ontologies/hu/hu.ttl", hu)]
  let ws ← loadWorkspace d
  let keys (iri : String) : Array String × Array String :=
    match ws.sig.lookup iri with
    | some i => (ws.sig.labelKeys.getD i #[], ws.sig.synonymKeys.getD i #[])
    | none => (#[], #[])
  -- (a) a related synonym written as a node is read through the node's label, apart from the names
  ensure (keys "http://mo.test/syn#MA_1" == (#["nasalpassage"], #["nasalcavity"])) s!"RDF/XML node synonym: {keys "http://mo.test/syn#MA_1"}"
  ensure (keys "http://hu.test/syn#NCI_8" == (#["lien"], #["spleen"])) s!"Turtle altLabel: {keys "http://hu.test/syn#NCI_8"}"
  ensure (keys "http://hu.test/syn#NCI_9" == (#["bone"], #[])) s!"a broad synonym was read: {keys "http://hu.test/syn#NCI_9"}"
  -- OWL/XML: a related synonym as an anonymous individual with a label, and an altLabel
  let ox := String.intercalate "\n" [
    "<?xml version=\"1.0\"?>",
    "<Ontology xmlns=\"http://www.w3.org/2002/07/owl#\" ontologyIRI=\"http://ox.test/o\">",
    "  <Declaration><Class IRI=\"http://ox.test/o#C1\"/></Declaration>",
    "  <AnnotationAssertion><AnnotationProperty IRI=\"http://www.w3.org/2000/01/rdf-schema#label\"/><IRI>http://ox.test/o#C1</IRI><Literal>nasal passage</Literal></AnnotationAssertion>",
    "  <AnnotationAssertion><AnnotationProperty IRI=\"http://www.geneontology.org/formats/oboInOwl#hasRelatedSynonym\"/><IRI>http://ox.test/o#C1</IRI><AnonymousIndividual nodeID=\"s1\"/></AnnotationAssertion>",
    "  <AnnotationAssertion><AnnotationProperty IRI=\"http://www.w3.org/2000/01/rdf-schema#label\"/><AnonymousIndividual nodeID=\"s1\"/><Literal>nasal cavity</Literal></AnnotationAssertion>",
    "  <AnnotationAssertion><AnnotationProperty IRI=\"http://www.w3.org/2004/02/skos/core#altLabel\"/><IRI>http://ox.test/o#C1</IRI><Literal>nose cavity</Literal></AnnotationAssertion>",
    "</Ontology>"] ++ "\n"
  let dx ← mkWs "synonym-owx" [("ontologies/ox/ox.owx", ox)]
  let wx ← loadWorkspace dx
  let oxKeys := match wx.sig.lookup "http://ox.test/o#C1" with
    | some i => (wx.sig.labelKeys.getD i #[], wx.sig.synonymKeys.getD i #[])
    | none => (#[], #[])
  ensure (oxKeys == (#["nasalpassage"], #["nasalcavity", "nosecavity"])) s!"OWL/XML synonym keys: {oxKeys}"
  let o ← check d
  let fromOf (a b : String) : Array String := match row? o a b with
    | some r => jStrs (r.getObjValD "evidence") "from"
    | none => #[]
  let relOf (a b : String) : String := match row? o a b with
    | some r => (jStr r "relation").getD "-"
    | none => "absent"
  -- synonym candidates: weaker than labels, kept 'same' after the same checks
  for (a, b) in [("mo:MA_1", "hu:NCI_1"), ("mo:MA_9", "hu:NCI_8")] do
    ensure (fromOf a b == #["synonym"] && relOf a b == "same") s!"{a} / {b}: {(row? o a b).map (·.compress)}"
    let conf := match row? o a b with
      | some r => ((r.getObjValD "evidence").getObjValD "confidence").getNum?.toOption.map (·.toFloat)
      | none => none
    ensure (conf == some 0.5) s!"{a} / {b} confidence {conf}"
  -- (b) labels first: pancreas already has a label candidate, so its synonym makes none
  ensure (fromOf "mo:MA_2" "hu:NCI_2" == #["label"]) s!"pancreas label pair: {fromOf "mo:MA_2" "hu:NCI_2"}"
  ensure (relOf "mo:MA_2" "hu:NCI_3" == "absent") "a synonym candidate for a class that has a label candidate"
  -- (c) a synonym key two classes of mo share names neither; and one to one
  for a in ["mo:MA_4", "mo:MA_5"] do
    ensure (relOf a "hu:NCI_4" == "absent") s!"{a} / hu:NCI_4 through the shared synonym 'ninth nerve'"
  for b in ["hu:NCI_6", "hu:NCI_7"] do
    ensure (relOf "mo:MA_8" b == "absent") s!"mo:MA_8 / {b}: synonym pairs not one to one"
  -- (d) a related synonym is no name: 'eye' stays one class's name in mo, so the
  -- label pair is clear (not name_shared_in_one_ontology), and eyeball gets nothing
  match row? o "mo:MA_6" "hu:NCI_5" with
  | some r => ensure (jStr r "reason" != some "name_shared_in_one_ontology" && (r.getObjValD "residual") == Json.bool false &&
      relOf "mo:MA_6" "hu:NCI_5" == "same" && fromOf "mo:MA_6" "hu:NCI_5" == #["label"]) s!"eye: {r.compress}"
  | none => throw "no row for mo:MA_6 / hu:NCI_5"
  ensure (relOf "mo:MA_7" "hu:NCI_5" == "absent") "eyeball joined through a synonym 'eye' mo also uses as a name"
  ensure (relOf "mo:MA_10" "hu:NCI_9" == "absent") "a broad synonym made a candidate"
  let syn := (jArr o.json "mappings").filter fun r => (jStrs (r.getObjValD "evidence") "from").contains "synonym"
  ensure (syn.size == 2) s!"{syn.size} synonym candidates"
  return "related synonyms read from RDF/XML nodes, Turtle altLabel and OWL/XML; 2 synonym candidates, none for a class with a label pair, a shared key or two partners"

/-! ## Robustness: undeclared RDFS terms, input errors, fuzzing -/

/-- The base ontology `a` written without any `rdf:type`: RDFS makes the terms
of `subClassOf`, `disjointWith`, `domain` and `range` classes and properties. -/
def testUndeclaredRdfs : TestM String := do
  let typed (l : String) : Bool := (l.splitOn (rdfNs ++ "type")).length > 1
  let bare := baseA.filter (!typed ·)
  ensure (bare.length + 5 == baseA.length) s!"expected 5 type lines in baseA, removed {baseA.length - bare.length}"
  -- a datatype facet still has no rule; `hasSelf` is a rule and would no longer be unread
  let extraAxiom := tr (A "placedBy") (iri (owlNs ++ "withRestrictions")) "_:facets"
  let d1 ← mkWs "undeclared-declared" [("ontologies/a/a.nt", ntFile baseA)]
  let d2 ← mkWs "undeclared-bare" [("ontologies/a/a.nt", ntFile (bare ++ [extraAxiom]))]
  let w1 ← loadWorkspace d1
  let w2 ← loadWorkspace d2
  let k1 := ruleKeys w1 "a"
  let k2 := ruleKeys w2 "a"
  ensure (k1.size == 5) s!"declared reading has {k1.size} rules: {k1}"
  ensure (k1 == k2) s!"declared {k1} differs from undeclared {k2}"
  let some o := w2.ontos.find? (·.name == "a") | throw "no ontology a"
  ensure (o.unread.any fun u => (u.splitOn "datatype facets").length > 1)
    s!"a datatype facet with no rule was dropped silently: unread {o.unread}"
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
  let mut jobs : Array (Nat × String × ByteArray × Bool) := #[]
  for n in [0:runs] do
    let (r1, k) := r.below seeds.length
    let (path, content) := seeds[k]!
    let (r2, bytes) := mutateBytes r1 content.toUTF8
    r := r2
    -- every 30th run also writes and checks kernel proofs
    let kernel := n % 30 == 29
    jobs := jobs.push (n, path, bytes, kernel)
  let workers := 6
  let mut tasks : Array (Task (Except IO.Error (Except String (Array Nat)))) := #[]
  for w in [0:workers] do
    let wJobs := jobs.filter fun (n, _, _, _) => n % workers == w
    let t ← IO.asTask (prio := Task.Priority.dedicated) do
      let mut codes : Array Nat := #[0, 0, 0]
      for (n, path, bytes, kernel) in wJobs do
        let dir ← mkWs s!"fuzz-{w}" seeds
        IO.FS.writeBinFile (dir / path) bytes
        let out := (← workRoot) / s!"fuzz-out-{w}"
        if ← out.pathExists then IO.FS.removeDirAll out
        let (code, err) ← runTool (#["check", dir.toString, "--lang", "en", "--out", out.toString] ++ (if kernel then #[] else #["--no-kernel"]))
        let keep := s!"run {n}: {path} mutated; input kept in {dir}"
        if crashed err then return Except.error s!"{keep}: crashed: {err}"
        if !(code ≤ 2) then return Except.error s!"{keep}: exit code {code}"
        if code == 2 then
          if !((errLines err).any (·.startsWith "meta-ontology: ")) then
            return Except.error s!"{keep}: exit 2 without a message: {err}"
        else
          let rr : Except String Json ← readJsonFile (out / "report.json")
          if let .error e := rr then return Except.error s!"{keep}: exit {code} but no readable report: {e}"
        codes := codes.modify code.toNat (· + 1)
      return Except.ok codes
    tasks := tasks.push t
  let mut codes : Array Nat := #[0, 0, 0]
  for t in tasks do
    let res ← liftM (m := IO) (IO.ofExcept (← IO.wait t))
    match res with
    | .error e => throw e
    | .ok c =>
      for i in [0:3] do
        codes := codes.modify i (· + c[i]!)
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
read stops with exit code 2. Non-RDF/OWL XML is named as such. -/
def testUnreadFiles : TestM String := do
  let wr ← workRoot
  let otherXml := "<?xml version=\"1.0\"?>\n<catalog><item id=\"1\"/></catalog>\n"
  let d ← mkWs "unread-files" (Base.files {} ++ [("ontologies/a/notes.txt", "These are plain notes, not an ontology.\n"),
    ("ontologies/b/catalog.xml", otherXml)])
  let out := wr / "unread-files-out"
  let (code, err) ← runTool #["check", d.toString, "--no-kernel", "--lang", "en", "--out", out.toString]
  ensure (code ≤ 1 && !crashed err) s!"exit {code}: {err}"
  let rr : Except String Json ← readJsonFile (out / "report.json")
  let rep ← match rr with
    | .ok j => pure j
    | .error e => throw s!"no report: {e}"
  let files (o : String) : Array String :=
    ((jArr rep "ontologies").find? (jStr · "name" == some o)).map (jStrs · "unread_files") |>.getD #[]
  ensure ((files "a").any (·.startsWith "notes.txt: ")) s!"notes.txt not in unread_files of a: {files "a"}"
  ensure ((files "b").any fun u => u.startsWith "catalog.xml: " && (u.splitOn "<catalog>").length > 1) s!"catalog.xml root not named in unread_files of b: {files "b"}"
  let md ← IO.FS.readFile (out / "report.md")
  ensure ((md.splitOn "Files not read in a (1): notes.txt").length > 1) "report.md does not list notes.txt under Reading"
  ensure ((err.splitOn "file not read: notes.txt").length > 1) s!"no line on standard error for notes.txt: {err}"
  -- nothing readable at all: exit 2 with the file name and the notations read
  let none_ ← mkWs "unread-none" [("ontologies/x/notes.txt", "plain prose\n"), ("ontologies/x/t.ttl", "this is not turtle\n")]
  let (code2, err2) ← runTool #["check", none_.toString, "--no-kernel", "--lang", "en", "--out", (wr / "unread-none-out").toString]
  ensure (code2 == 2 && !crashed err2) s!"a folder with nothing readable ended with exit {code2}: {err2}"
  let ls := errLines err2
  ensure (ls.length == 1) s!"expected one message line: {ls}"
  ensure ((ls.head!.splitOn "notes.txt").length > 1 && (ls.head!.splitOn "t.ttl").length > 1 &&
    (ls.head!.splitOn "Turtle").length > 1 && (ls.head!.splitOn "OWL/XML").length > 1 &&
    (ls.head!.splitOn "SQL DDL").length > 1 && (ls.head!.splitOn "JSON Schema").length > 1) s!"message lacks the files or the notations: {ls.head!}"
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

/-- MOL-31 regression: language tags and datatypes on literals must never be conflated. -/
def testLiteralSoundness : TestM String := do
  let ttl := String.intercalate "\n" [
    "@prefix owl: <http://www.w3.org/2002/07/owl#> .",
    "@prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> .",
    "@prefix xsd: <http://www.w3.org/2001/XMLSchema#> .",
    "@prefix : <http://ex.test/lit#> .",
    ":p a owl:DatatypeProperty .",
    ":AEn a owl:Class ; owl:equivalentClass [ a owl:Restriction ; owl:onProperty :p ; owl:hasValue \"x\"@en ] .",
    ":BFr a owl:Class ; rdfs:subClassOf [ a owl:Restriction ; owl:onProperty :p ; owl:hasValue \"x\"@fr ] .",
    ":CEnUpper a owl:Class ; rdfs:subClassOf [ a owl:Restriction ; owl:onProperty :p ; owl:hasValue \"x\"@EN ] .",
    ":DPlainAt a owl:Class ; rdfs:subClassOf [ a owl:Restriction ; owl:onProperty :p ; owl:hasValue \"x@en\" ] .",
    ":AStr a owl:Class ; owl:equivalentClass [ a owl:Restriction ; owl:onProperty :p ; owl:hasValue \"1\"^^xsd:string ] .",
    ":BInt a owl:Class ; rdfs:subClassOf [ a owl:Restriction ; owl:onProperty :p ; owl:hasValue \"1\"^^xsd:integer ] .",
    ":CPlain a owl:Class ; rdfs:subClassOf [ a owl:Restriction ; owl:onProperty :p ; owl:hasValue \"1\" ] .",
    ":ind1 a :BFr ; :p \"x\"@fr .",
    ":ind2 a :BInt ; :p \"1\"^^xsd:integer ."
  ] ++ "\n"
  let d ← mkWs "lit-sound" [("ontologies/l/l.ttl", ttl)]
  let ws ← loadWorkspace d
  let some ol := ws.ontos.find? (·.name == "l") | throw "ontology l not read"
  let rs := ol.rules.toList.map (·.rule)
  let idOf (nm : String) : TestM Nat := do
    match ws.sig.terms.findIdx? (fun t => t.onto == "l" && t.name == nm) with
    | some i => return i
    | none => throw s!"term {nm} not found"
  let aEn ← idOf "AEn"
  let bFr ← idOf "BFr"
  let cEnUpper ← idOf "CEnUpper"
  let dPlainAt ← idOf "DPlainAt"
  let aStr ← idOf "AStr"
  let bInt ← idOf "BInt"
  let cPlain ← idOf "CPlain"
  -- Counterexamples (must NOT be proved)
  ensure (!(judge rs (.sub bFr aEn)).isProved) "false positive: \"x\"@fr proved subclass of \"x\"@en"
  ensure (!(judge rs (.sub bInt aStr)).isProved) "false positive: \"1\"^^xsd:integer proved subclass of \"1\"^^xsd:string"
  ensure (!(judge rs (.sub dPlainAt aEn)).isProved) "false positive: plain \"x@en\" proved subclass of \"x\"@en"
  -- RDF 1.1 positive equivalences (must be proved)
  ensure ((judge rs (.sub cEnUpper aEn)).isProved) "\"x\"@EN should match \"x\"@en (case-insensitive tag)"
  ensure ((judge rs (.sub cPlain aStr)).isProved) "plain \"1\" should match \"1\"^^xsd:string (RDF 1.1)"
  -- Individual attr keys should also preserve tag and datatype (not plain "x" or "1")
  let attrs := rs.filterMap fun r => match r with | .attr _ _ v => some v | _ => none
  ensure (!attrs.contains "x") "attr dropped @fr language tag"
  ensure (!attrs.contains "1") "attr dropped xsd:integer datatype"
  return "language tags, datatypes, and plain strings separated (0 false positives, RDF 1.1 equivalences proved)"

/-- MOL-19 unit test: `func`, `maxCardRev`, `oneOf`, `func`+`hasVal` `allValRev`, and disjoint `minCardRev`. -/
def testOwl2DlFuncMaxCardOneOf : TestM String := do
  let ttl := String.intercalate "\n" [
    "@prefix owl: <http://www.w3.org/2002/07/owl#> .",
    "@prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> .",
    "@prefix xsd: <http://www.w3.org/2001/XMLSchema#> .",
    "@prefix : <http://ex.test/w#> .",
    ":Wine a owl:Class .",
    ":WhiteWine a owl:Class ; rdfs:subClassOf :Wine .",
    ":Sugar a owl:Class .",
    ":Dry a :Sugar . :OffDry a :Sugar . :Sweet a :Sugar .",
    ":Grape a owl:Class . :GamayGrape a :Grape .",
    ":hasSugar a owl:ObjectProperty , owl:FunctionalProperty .",
    ":madeFromGrape a owl:ObjectProperty .",
    ":DryWhiteWine a owl:Class ; rdfs:subClassOf :WhiteWine ,",
    "  [ a owl:Restriction ; owl:onProperty :hasSugar ; owl:hasValue :Dry ] .",
    ":WhiteNonSweetWine a owl:Class ; owl:equivalentClass [ a owl:Class ;",
    "  owl:intersectionOf ( :WhiteWine [ a owl:Restriction ; owl:onProperty :hasSugar ;",
    "    owl:allValuesFrom [ a owl:Class ; owl:oneOf ( :Dry :OffDry ) ] ] ) ] .",
    ":Gamay a owl:Class ; owl:equivalentClass [ a owl:Class ;",
    "  owl:intersectionOf ( :Wine",
    "    [ a owl:Restriction ; owl:onProperty :madeFromGrape ; owl:hasValue :GamayGrape ]",
    "    [ a owl:Restriction ; owl:onProperty :madeFromGrape ; owl:maxCardinality \"1\"^^xsd:nonNegativeInteger ] ) ] .",
    ":Beaujolais a owl:Class ; rdfs:subClassOf :Wine ,",
    "  [ a owl:Restriction ; owl:onProperty :madeFromGrape ; owl:hasValue :GamayGrape ] ,",
    "  [ a owl:Restriction ; owl:onProperty :madeFromGrape ; owl:maxCardinality \"1\"^^xsd:nonNegativeInteger ] .",
    ":Pizza a owl:Class . :T1 a owl:Class . :T2 a owl:Class ; owl:disjointWith :T1 .",
    ":T3 a owl:Class ; owl:disjointWith :T1 , :T2 .",
    ":hasTopping a owl:ObjectProperty .",
    ":InterestingPizza a owl:Class ; owl:equivalentClass [ a owl:Class ;",
    "  owl:intersectionOf ( :Pizza [ a owl:Restriction ; owl:onProperty :hasTopping ; owl:minCardinality \"3\"^^xsd:nonNegativeInteger ] ) ] .",
    ":American a owl:Class ; rdfs:subClassOf :Pizza ,",
    "  [ a owl:Restriction ; owl:onProperty :hasTopping ; owl:someValuesFrom :T1 ] ,",
    "  [ a owl:Restriction ; owl:onProperty :hasTopping ; owl:someValuesFrom :T2 ] ,",
    "  [ a owl:Restriction ; owl:onProperty :hasTopping ; owl:someValuesFrom :T3 ] ."
  ] ++ "\n"
  let d ← mkWs "owl2dl-ext" [("ontologies/w/w.ttl", ttl)]
  let ws ← loadWorkspace d
  let some ow := ws.ontos.find? (·.name == "w") | throw "ontology w not read"
  ensure ow.unread.isEmpty s!"unexpected unread in w: {ow.unread}"
  let rs := ow.rules.toList.map (·.rule)
  ensure (rs.any (fun r => match r with | .func .. => true | _ => false)) "missing func"
  ensure (rs.any (fun r => match r with | .maxCardRev .. => true | _ => false)) "missing maxCardRev"
  ensure (rs.any (fun r => match r with | .oneOf .. => true | _ => false)) "missing oneOf"
  let idOf (nm : String) : TestM Nat := do
    match ws.sig.terms.findIdx? (fun t => t.onto == "w" && t.name == nm) with
    | some i => return i
    | none => throw s!"term {nm} not found"
  let dww ← idOf "DryWhiteWine"
  let wns ← idOf "WhiteNonSweetWine"
  let bjl ← idOf "Beaujolais"
  let gam ← idOf "Gamay"
  let ame ← idOf "American"
  let ipz ← idOf "InterestingPizza"
  ensure ((judge rs (.sub dww wns)).isProved) "DryWhiteWine ⊑ WhiteNonSweetWine not proved"
  ensure (!(judge rs (.sub wns dww)).isProved) "WhiteNonSweetWine ⊑ DryWhiteWine should not be proved"
  ensure ((judge rs (.sub bjl gam)).isProved) "Beaujolais ⊑ Gamay not proved"
  ensure ((judge rs (.sub ame ipz)).isProved) "American ⊑ InterestingPizza not proved"
  ensure (!(judge rs (.sub ipz ame)).isProved) "InterestingPizza ⊑ American should not be proved"
  return "func, maxCardRev, oneOf, allValRev, and disjoint minCardRev proved with 0 unread"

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
itself; a value of a property of another vocabulary is a fact about an
external term, and a vocabulary statement with no rule (`owl:sameAs`) is listed
as unread. -/
def testRdfValues : TestM String := do
  let t (x : String) := iri s!"http://t/{x}"
  let lines := [owlClass (t "A"), owlClass (t "B"), s!"{t "A"} {iri (owlNs ++ "disjointWith")} {t "B"} .",
    objProp (t "p"), rngOf (t "p") (t "B"), typeOf (t "i/y") (t "A"), s!"{t "i/x"} {t "p"} {t "i/y"} .",
    s!"{t "i/x"} {iri "http://other.example/q"} \"v\" .", s!"{t "i/x"} {iri (owlNs ++ "sameAs")} {t "i/z"} ."]
  let d ← mkWs "rdf-values" [("ontologies/x/x.nt", ntFile lines)]
  let o ← check d
  let some it := o.items.find? (·.kind == .selfContra) | throw "no self-contradiction from the property value"
  ensure (it.rules.any fun r => match r.rule with | .edge .. => true | _ => false) "the contradiction does not use the value"
  let some x := o.a.ctx.ws.ontos.find? (·.name == "x") | throw "no ontology x"
  let some q := o.a.ctx.ws.sig.lookup "http://other.example/q" | throw "external property q not read"
  ensure (x.rules.any fun r => r.rule == .attr q (o.a.ctx.ws.sig.inds.getD "iri:t/i/x" 0) "v")
    s!"external value not read as a fact: {x.rules.size} rules"
  ensure (!x.terms.contains q && (x.externalIn o.a.ctx.ws.sig.isAux).contains q) "q is not an external term"
  ensure (x.unread.any (·.startsWith "values of sameAs on individuals (1)")) s!"sameAs value not listed as unread: {x.unread}"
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

/-! ## New format readers (OWL/XML, Functional, Manchester, SQL DDL, JSON Schema) -/

/-- OWL/XML is detected by content (even with a `.dat` extension), emits all core
OWL 2 DL rules and declarations, and reports unsupported axioms in `unread`. -/
def testOwlXmlReader : TestM String := do
  let owx := String.intercalate "\n" [
    "<?xml version=\"1.0\"?>",
    "<Ontology xmlns=\"http://www.w3.org/2002/07/owl#\" xml:base=\"http://ex.test/ox\" ontologyIRI=\"http://ex.test/ox\">",
    "  <Prefix name=\"\" IRI=\"http://ex.test/ox#\"/>",
    "  <Declaration><Class IRI=\"#Animal\"/></Declaration>",
    "  <Declaration><Class IRI=\"#Mammal\"/></Declaration>",
    "  <Declaration><Class IRI=\"#Bird\"/></Declaration>",
    "  <Declaration><Class IRI=\"#Pet\"/></Declaration>",
    "  <Declaration><Class IRI=\"#HousePet\"/></Declaration>",
    "  <Declaration><Class IRI=\"#NonBird\"/></Declaration>",
    "  <Declaration><Class IRI=\"#Vertebrate\"/></Declaration>",
    "  <Declaration><Class IRI=\"#Owner\"/></Declaration>",
    "  <Declaration><ObjectProperty IRI=\"#ownedBy\"/></Declaration>",
    "  <Declaration><ObjectProperty IRI=\"#owns\"/></Declaration>",
    "  <Declaration><ObjectProperty IRI=\"#ancestorOf\"/></Declaration>",
    "  <Declaration><ObjectProperty IRI=\"#relatedTo\"/></Declaration>",
    "  <Declaration><ObjectProperty IRI=\"#primaryOwner\"/></Declaration>",
    "  <Declaration><NamedIndividual IRI=\"#alice\"/></Declaration>",
    "  <Declaration><NamedIndividual IRI=\"#fido\"/></Declaration>",
    "  <SubClassOf><Class IRI=\"#Mammal\"/><Class IRI=\"#Animal\"/></SubClassOf>",
    "  <SubClassOf><Class IRI=\"#Bird\"/><Class IRI=\"#Animal\"/></SubClassOf>",
    "  <DisjointClasses><Class IRI=\"#Mammal\"/><Class IRI=\"#Bird\"/></DisjointClasses>",
    "  <EquivalentClasses>",
    "    <Class IRI=\"#HousePet\"/>",
    "    <ObjectIntersectionOf>",
    "      <Class IRI=\"#Mammal\"/>",
    "      <ObjectSomeValuesFrom><ObjectProperty IRI=\"#ownedBy\"/><Class IRI=\"#Owner\"/></ObjectSomeValuesFrom>",
    "    </ObjectIntersectionOf>",
    "  </EquivalentClasses>",
    "  <SubClassOf>",
    "    <Class IRI=\"#Pet\"/>",
    "    <ObjectAllValuesFrom><ObjectProperty IRI=\"#ownedBy\"/><Class IRI=\"#Owner\"/></ObjectAllValuesFrom>",
    "  </SubClassOf>",
    "  <SubClassOf>",
    "    <Class IRI=\"#Pet\"/>",
    "    <ObjectHasValue><ObjectProperty IRI=\"#primaryOwner\"/><NamedIndividual IRI=\"#alice\"/></ObjectHasValue>",
    "  </SubClassOf>",
    "  <EquivalentClasses>",
    "    <Class IRI=\"#Vertebrate\"/>",
    "    <ObjectUnionOf><Class IRI=\"#Mammal\"/><Class IRI=\"#Bird\"/></ObjectUnionOf>",
    "  </EquivalentClasses>",
    "  <EquivalentClasses>",
    "    <Class IRI=\"#NonBird\"/>",
    "    <ObjectComplementOf><Class IRI=\"#Bird\"/></ObjectComplementOf>",
    "  </EquivalentClasses>",
    "  <ObjectPropertyDomain><ObjectProperty IRI=\"#ownedBy\"/><Class IRI=\"#Pet\"/></ObjectPropertyDomain>",
    "  <ObjectPropertyDomain><ObjectProperty IRI=\"#primaryOwner\"/><Class IRI=\"#Pet\"/></ObjectPropertyDomain>",
    "  <ObjectPropertyRange><ObjectProperty IRI=\"#ownedBy\"/><Class IRI=\"#Owner\"/></ObjectPropertyRange>",
    "  <SubObjectPropertyOf><ObjectProperty IRI=\"#primaryOwner\"/><ObjectProperty IRI=\"#ownedBy\"/></SubObjectPropertyOf>",
    "  <InverseObjectProperties><ObjectProperty IRI=\"#ownedBy\"/><ObjectProperty IRI=\"#owns\"/></InverseObjectProperties>",
    "  <TransitiveObjectProperty><ObjectProperty IRI=\"#ancestorOf\"/></TransitiveObjectProperty>",
    "  <SymmetricObjectProperty><ObjectProperty IRI=\"#relatedTo\"/></SymmetricObjectProperty>",
    "  <FunctionalObjectProperty><ObjectProperty IRI=\"#primaryOwner\"/></FunctionalObjectProperty>",
    "  <AsymmetricObjectProperty><ObjectProperty IRI=\"#ancestorOf\"/></AsymmetricObjectProperty>",
    "  <ClassAssertion><Class IRI=\"#Mammal\"/><NamedIndividual IRI=\"#fido\"/></ClassAssertion>",
    "  <ObjectPropertyAssertion><ObjectProperty IRI=\"#ownedBy\"/><NamedIndividual IRI=\"#fido\"/><NamedIndividual IRI=\"#alice\"/></ObjectPropertyAssertion>",
    "</Ontology>"
  ] ++ "\n"
  -- Deliberately use `.dat` to verify content-based detection
  let d ← mkWs "reader-owx" [("ontologies/ox/model.dat", owx)]
  let ws ← loadWorkspace d
  let some o := ws.ontos.find? (·.name == "ox") | throw "ox ontology not loaded"
  ensure o.unreadFiles.isEmpty s!"ox file listed as unread: {o.unreadFiles}"
  let rs := o.rules.toList.map (·.rule)
  ensure (rs.any fun r => match r with | .sub .. => true | _ => false) "missing sub"
  ensure (rs.any fun r => match r with | .disj .. => true | _ => false) "missing disj"
  ensure (rs.any fun r => match r with | .dom .. => true | _ => false) "missing dom"
  ensure (rs.any fun r => match r with | .rng .. => true | _ => false) "missing rng"
  ensure (rs.any fun r => match r with | .subProp .. => true | _ => false) "missing subProp"
  ensure (rs.any fun r => match r with | .inv .. => true | _ => false) "missing inv"
  ensure (rs.any fun r => match r with | .trans .. => true | _ => false) "missing trans"
  ensure (rs.any fun r => match r with | .symm .. => true | _ => false) "missing symm"
  ensure (rs.any fun r => match r with | .func _ => true | _ => false) "missing func (FunctionalObjectProperty)"
  ensure (rs.any fun r => match r with | .someVal .. => true | _ => false) "missing someVal"
  ensure (rs.any fun r => match r with | .allVal .. => true | _ => false) "missing allVal"
  ensure (rs.any fun r => match r with | .hasVal .. => true | _ => false) "missing hasVal"
  ensure (rs.any fun r => match r with | .inter .. => true | _ => false) "missing inter"
  ensure (rs.any fun r => match r with | .union .. => true | _ => false) "missing union"
  ensure (rs.any fun r => match r with | .comp .. => true | _ => false) "missing comp"
  ensure (rs.any fun r => match r with | .isA .. => true | _ => false) "missing isA"
  ensure (rs.any fun r => match r with | .edge .. => true | _ => false) "missing edge"
  let anc := "http://ex.test/ox#ancestorOf"
  let some ap := ws.sig.lookup anc | throw "no ancestorOf"
  let some aq := ws.sig.lookup ("_aux:inv:" ++ iriKey anc) | throw s!"no inverse of ancestorOf: {o.unread}"
  ensure (rs.any (· == .irrefl ap) && rs.any (· == .inv aq ap) && rs.any (· == .disjProp ap aq))
    s!"AsymmetricObjectProperty is not irrefl, inv and disjProp: {o.unread}"
  ensure (!(o.unread.any fun u => (u.splitOn "Asymmetric").length > 1))
    s!"AsymmetricObjectProperty still unread: {o.unread}"
  return s!"OWL/XML (.dat): {o.terms.size} terms, {o.rules.size} rules, {o.unread.size} unread"

/-- OWL 2 Functional-Style Syntax is detected by content (even with `.txt`),
converts core axioms into `Rule`s, and reports unsupported axioms in `unread`. -/
def testOwlFunctionalReader : TestM String := do
  let ofn := String.intercalate "\n" [
    "# Functional syntax fixture",
    "Prefix(:=<http://ex.test/ofn#>)",
    "Prefix(owl:=<http://www.w3.org/2002/07/owl#>)",
    "Ontology(<http://ex.test/ofn>",
    "  Declaration(Class(:Vehicle))",
    "  Declaration(Class(:Car))",
    "  Declaration(Class(:Boat))",
    "  Declaration(Class(:ElectricCar))",
    "  Declaration(Class(:Driver))",
    "  Declaration(ObjectProperty(:drivenBy))",
    "  Declaration(ObjectProperty(:drives))",
    "  Declaration(ObjectProperty(:follows))",
    "  Declaration(ObjectProperty(:linkedWith))",
    "  Declaration(ObjectProperty(:mainDriver))",
    "  Declaration(NamedIndividual(:bob))",
    "  Declaration(NamedIndividual(:car1))",
    "  SubClassOf(:Car :Vehicle)",
    "  SubClassOf(:Boat :Vehicle)",
    "  DisjointClasses(:Car :Boat)",
    "  EquivalentClasses(:ElectricCar ObjectIntersectionOf(:Car ObjectSomeValuesFrom(:drivenBy :Driver)))",
    "  ObjectPropertyDomain(:drivenBy :Vehicle)",
    "  ObjectPropertyDomain(:mainDriver :Vehicle)",
    "  ObjectPropertyRange(:drivenBy :Driver)",
    "  SubObjectPropertyOf(:mainDriver :drivenBy)",
    "  InverseObjectProperties(:drivenBy :drives)",
    "  TransitiveObjectProperty(:follows)",
    "  SymmetricObjectProperty(:linkedWith)",
    "  FunctionalObjectProperty(:mainDriver)",
    "  ReflexiveObjectProperty(:linkedWith)",
    "  ClassAssertion(:Car :car1)",
    "  ObjectPropertyAssertion(:drivenBy :car1 :bob)",
    ")"
  ] ++ "\n"
  let d ← mkWs "reader-ofn" [("ontologies/ofn/model.txt", ofn)]
  let ws ← loadWorkspace d
  let some o := ws.ontos.find? (·.name == "ofn") | throw "ofn ontology not loaded"
  ensure o.unreadFiles.isEmpty s!"ofn file listed as unread: {o.unreadFiles}"
  let rs := o.rules.toList.map (·.rule)
  ensure (rs.any fun r => match r with | .sub .. => true | _ => false) "missing sub"
  ensure (rs.any fun r => match r with | .disj .. => true | _ => false) "missing disj"
  ensure (rs.any fun r => match r with | .dom .. => true | _ => false) "missing dom"
  ensure (rs.any fun r => match r with | .rng .. => true | _ => false) "missing rng"
  ensure (rs.any fun r => match r with | .subProp .. => true | _ => false) "missing subProp"
  ensure (rs.any fun r => match r with | .inv .. => true | _ => false) "missing inv"
  ensure (rs.any fun r => match r with | .trans .. => true | _ => false) "missing trans"
  ensure (rs.any fun r => match r with | .symm .. => true | _ => false) "missing symm"
  ensure (rs.any fun r => match r with | .func _ => true | _ => false) "missing func (FunctionalObjectProperty)"
  ensure (rs.any fun r => match r with | .someVal .. => true | _ => false) "missing someVal"
  ensure (rs.any fun r => match r with | .inter .. => true | _ => false) "missing inter"
  ensure (rs.any fun r => match r with | .isA .. => true | _ => false) "missing isA"
  ensure (rs.any fun r => match r with | .edge .. => true | _ => false) "missing edge"
  let lw := "http://ex.test/ofn#linkedWith"
  let some lp := ws.sig.lookup lw | throw "no linkedWith"
  ensure (rs.any (· == .refl lp)) s!"ReflexiveObjectProperty is not refl: {o.unread}"
  ensure (!(o.unread.any fun u => (u.splitOn "Reflexive").length > 1))
    s!"ReflexiveObjectProperty still unread: {o.unread}"
  return s!"OWL Functional (.txt): {o.terms.size} terms, {o.rules.size} rules, {o.unread.size} unread"

/-- Manchester OWL Syntax is detected by content (even with `.txt`), converts
Class/ObjectProperty/Individual frames into `Rule`s, and reports unsupported
constructs in `unread`. -/
def testOwlManchesterReader : TestM String := do
  let omn := String.intercalate "\n" [
    "Prefix: : <http://ex.test/omn#>",
    "Ontology: <http://ex.test/omn>",
    "",
    "Class: Person",
    "Class: Employee",
    "  SubClassOf: Person, worksFor some Company",
    "  DisjointWith: Contractor",
    "Class: Contractor",
    "  SubClassOf: Person",
    "Class: Company",
    "Class: StaffMember",
    "  EquivalentTo: Person and (worksFor some Company)",
    "Class: SelfWorker",
    "  SubClassOf: worksFor Self",
    "",
    "ObjectProperty: worksFor",
    "  Domain: Person",
    "  Range: Company",
    "  Characteristics: Functional, Asymmetric",
    "",
    "ObjectProperty: employs",
    "  InverseOf: worksFor",
    "",
    "ObjectProperty: manages",
    "  SubPropertyOf: knows",
    "  Characteristics: Transitive",
    "",
    "ObjectProperty: knows",
    "  Characteristics: Symmetric",
    "",
    "Individual: alice",
    "  Types: Employee",
    "  Facts: worksFor acme",
    "Individual: acme",
    "  Types: Company"
  ] ++ "\n"
  let d ← mkWs "reader-omn" [("ontologies/omn/spec.txt", omn)]
  let ws ← loadWorkspace d
  let some o := ws.ontos.find? (·.name == "omn") | throw "omn ontology not loaded"
  ensure o.unreadFiles.isEmpty s!"omn file listed as unread: {o.unreadFiles}"
  let rs := o.rules.toList.map (·.rule)
  ensure (rs.any fun r => match r with | .sub .. => true | _ => false) "missing sub"
  ensure (rs.any fun r => match r with | .disj .. => true | _ => false) "missing disj"
  ensure (rs.any fun r => match r with | .dom .. => true | _ => false) "missing dom"
  ensure (rs.any fun r => match r with | .rng .. => true | _ => false) "missing rng"
  ensure (rs.any fun r => match r with | .subProp .. => true | _ => false) "missing subProp"
  ensure (rs.any fun r => match r with | .inv .. => true | _ => false) "missing inv"
  ensure (rs.any fun r => match r with | .trans .. => true | _ => false) "missing trans"
  ensure (rs.any fun r => match r with | .symm .. => true | _ => false) "missing symm"
  ensure (rs.any fun r => match r with | .func _ => true | _ => false) "missing func (Functional)"
  ensure (rs.any fun r => match r with | .someVal .. => true | _ => false) "missing someVal"
  ensure (rs.any fun r => match r with | .inter .. => true | _ => false) "missing inter"
  ensure (rs.any fun r => match r with | .isA .. => true | _ => false) "missing isA"
  ensure (rs.any fun r => match r with | .edge .. => true | _ => false) "missing edge"
  let wf := "http://ex.test/omn#worksFor"
  let some wp := ws.sig.lookup wf | throw "no worksFor"
  let some wq := ws.sig.lookup ("_aux:inv:" ++ iriKey wf) | throw s!"no inverse of worksFor: {o.unread}"
  ensure (rs.any (· == .irrefl wp) && rs.any (· == .inv wq wp) && rs.any (· == .disjProp wp wq))
    s!"Asymmetric is not irrefl, inv and disjProp: {o.unread}"
  ensure (rs.any fun r => match r with | .self .. => true | _ => false)
    s!"Manchester Self was not read: {o.unread}"
  ensure (!(o.unread.any fun u => (u.splitOn "Asymmetric").length > 1 || (u.splitOn "Self").length > 1))
    s!"Asymmetric or Self still unread: {o.unread}"
  return s!"Manchester OWL (.txt): {o.terms.size} terms, {o.rules.size} rules, {o.unread.size} unread"

/-- SQL DDL is detected by content (even with `.txt`), maps tables to classes,
columns to properties, PRIMARY KEY/UNIQUE to `key`, FOREIGN KEY to `rng`,
NOT NULL to `minCard 1`, CHECK IN / ENUM to `enum`, and reports unsupported
constraints in `unread`. -/
def testSqlDdlReader : TestM String := do
  let sql := String.intercalate "\n" [
    "-- Core billing schema",
    "CREATE TYPE tier_kind AS ENUM ('free', 'pro', 'enterprise');",
    "CREATE TABLE Customer (",
    "  id INT PRIMARY KEY,",
    "  email VARCHAR(255) NOT NULL UNIQUE,",
    "  tier tier_kind NOT NULL,",
    "  age INT CHECK (age >= 0)",
    ");",
    "CREATE TABLE OrderRec (",
    "  order_id INT NOT NULL,",
    "  customer_id INT NOT NULL,",
    "  status VARCHAR(20) NOT NULL CHECK (status IN ('open', 'paid', 'cancelled')),",
    "  priority ENUM('low', 'high'),",
    "  PRIMARY KEY (order_id),",
    "  FOREIGN KEY (customer_id) REFERENCES Customer(id)",
    ");",
    "CREATE VIEW active_orders AS SELECT * FROM OrderRec;"
  ] ++ "\n"
  let d ← mkWs "reader-sql" [("ontologies/db/schema.txt", sql)]
  let ws ← loadWorkspace d
  let some o := ws.ontos.find? (·.name == "db") | throw "db ontology not loaded"
  ensure o.unreadFiles.isEmpty s!"sql file listed as unread: {o.unreadFiles}"
  let idOf (nm : String) : TestM Nat := do
    match ws.sig.terms.findIdx? (fun t => t.onto == "db" && t.name == nm) with
    | some i => return i
    | none => throw s!"SQL term {nm} not found"
  let cust ← idOf "Customer"
  let ord ← idOf "OrderRec"
  let custId ← idOf "Customer.id"
  let custEmail ← idOf "Customer.email"
  let custTier ← idOf "Customer.tier"
  let ordId ← idOf "OrderRec.order_id"
  let ordCust ← idOf "OrderRec.customer_id"
  let ordStatus ← idOf "OrderRec.status"
  let ordPrio ← idOf "OrderRec.priority"
  let rs := o.rules.toList.map (·.rule)
  ensure (rs.contains (.key cust custId)) "missing PRIMARY KEY rule on Customer.id"
  ensure (rs.contains (.key cust custEmail)) "missing UNIQUE key rule on Customer.email"
  ensure (rs.contains (.minCard cust custEmail 1)) "missing NOT NULL minCard 1 on Customer.email"
  ensure (rs.contains (.key ord ordId)) "missing table-level PRIMARY KEY rule on OrderRec.order_id"
  ensure (rs.contains (.rng ordCust cust)) "missing FOREIGN KEY rng rule on OrderRec.customer_id"
  ensure (rs.contains (.minCard ord ordCust 1)) "missing NOT NULL minCard 1 on OrderRec.customer_id"
  ensure (rs.contains (.enum custTier ["free", "pro", "enterprise"])) "missing CREATE TYPE ENUM rule on Customer.tier"
  ensure (rs.contains (.enum ordStatus ["open", "paid", "cancelled"])) "missing CHECK IN enum rule on OrderRec.status"
  ensure (rs.contains (.enum ordPrio ["low", "high"])) "missing inline ENUM rule on OrderRec.priority"
  ensure (o.unread.any fun u => (u.splitOn "CHECK").length > 1) s!"unsupported CHECK predicate not in unread: {o.unread}"
  ensure (o.unread.any fun u => (u.splitOn "CREATE VIEW").length > 1) s!"unsupported CREATE VIEW not in unread: {o.unread}"
  return s!"SQL DDL (.txt): {o.terms.size} terms, {o.rules.size} rules, {o.unread.size} unread"

/-- JSON Schema is detected by content (even with `.dat`), maps root and `$defs`
to classes, `properties` to properties, `required` to `minCard 1`, `enum` to
`enum`, `allOf`/`$ref` to `sub` and `rng`, and reports unsupported keywords in
`unread`. -/
def testJsonSchemaReader : TestM String := do
  let js := String.intercalate "\n" [
    "{",
    "  \"$schema\": \"https://json-schema.org/draft/2020-12/schema\",",
    "  \"title\": \"Order\",",
    "  \"type\": \"object\",",
    "  \"allOf\": [{\"$ref\": \"#/$defs/Record\"}],",
    "  \"properties\": {",
    "    \"id\": {\"type\": \"string\", \"pattern\": \"^ORD-[0-9]+$\"},",
    "    \"buyer\": {\"$ref\": \"#/$defs/Customer\"},",
    "    \"status\": {\"$ref\": \"#/$defs/OrderStatus\"},",
    "    \"channel\": {\"type\": \"string\", \"enum\": [\"web\", \"mobile\"]}",
    "  },",
    "  \"required\": [\"id\", \"buyer\", \"status\"],",
    "  \"$defs\": {",
    "    \"Record\": {",
    "      \"type\": \"object\",",
    "      \"properties\": {\"createdAt\": {\"type\": \"string\"}},",
    "      \"required\": [\"createdAt\"]",
    "    },",
    "    \"Customer\": {",
    "      \"type\": \"object\",",
    "      \"properties\": {\"email\": {\"type\": \"string\"}},",
    "      \"required\": [\"email\"]",
    "    },",
    "    \"OrderStatus\": {",
    "      \"type\": \"string\",",
    "      \"enum\": [\"open\", \"paid\", \"cancelled\"]",
    "    }",
    "  }",
    "}"
  ] ++ "\n"
  let d ← mkWs "reader-jschema" [("ontologies/js/order.dat", js)]
  let ws ← loadWorkspace d
  let some o := ws.ontos.find? (·.name == "js") | throw "js ontology not loaded"
  ensure o.unreadFiles.isEmpty s!"json schema file listed as unread: {o.unreadFiles}"
  let idOf (nm : String) : TestM Nat := do
    match ws.sig.terms.findIdx? (fun t => t.onto == "js" && t.name == nm) with
    | some i => return i
    | none => throw s!"JSON Schema term {nm} not found"
  let ord ← idOf "Order"
  let recCls ← idOf "Record"
  let cust ← idOf "Customer"
  let ordId ← idOf "Order.id"
  let ordBuyer ← idOf "Order.buyer"
  let ordStatus ← idOf "Order.status"
  let ordChan ← idOf "Order.channel"
  let rs := o.rules.toList.map (·.rule)
  ensure (rs.contains (.sub ord recCls)) "missing allOf/$ref sub rule Order ⊑ Record"
  ensure (rs.contains (.rng ordBuyer cust)) "missing property $ref rng rule Order.buyer -> Customer"
  ensure (rs.contains (.minCard ord ordId 1)) "missing required minCard 1 on Order.id"
  ensure (rs.contains (.minCard ord ordBuyer 1)) "missing required minCard 1 on Order.buyer"
  ensure (rs.contains (.enum ordStatus ["open", "paid", "cancelled"])) "missing $defs enum rule on Order.status"
  ensure (rs.contains (.enum ordChan ["web", "mobile"])) "missing inline enum rule on Order.channel"
  ensure (o.unread.any fun u => (u.splitOn "pattern").length > 1) s!"unsupported keyword 'pattern' not in unread: {o.unread}"
  return s!"JSON Schema (.dat): {o.terms.size} terms, {o.rules.size} rules, {o.unread.size} unread"

/-- Cross-ontology mapping verification across SQL DDL, OWL/XML, and JSON Schema:
compatible classes match, a mapping that would add a disjointness rule to SQL DDL
is weakened to `difference`, and a wrong cross-format mapping is discarded. -/
def testCrossFormatMapping : TestM String := do
  let sql := String.intercalate "\n" [
    "CREATE TABLE Customer (",
    "  id INT PRIMARY KEY,",
    "  email VARCHAR(255) NOT NULL UNIQUE",
    ");",
    "CREATE TABLE Purchase (",
    "  id INT PRIMARY KEY,",
    "  customer_id INT NOT NULL REFERENCES Customer(id),",
    "  status VARCHAR(20) NOT NULL CHECK (status IN ('open', 'closed'))",
    ");"
  ] ++ "\n"
  let owx := String.intercalate "\n" [
    "<?xml version=\"1.0\"?>",
    "<Ontology xmlns=\"http://www.w3.org/2002/07/owl#\" xml:base=\"http://ex.test/dom\" ontologyIRI=\"http://ex.test/dom\">",
    "  <Declaration><Class IRI=\"#Client\"/></Declaration>",
    "  <Declaration><Class IRI=\"#Order\"/></Declaration>",
    "  <Declaration><ObjectProperty IRI=\"#placedBy\"/></Declaration>",
    "  <DisjointClasses><Class IRI=\"#Client\"/><Class IRI=\"#Order\"/></DisjointClasses>",
    "  <ObjectPropertyDomain><ObjectProperty IRI=\"#placedBy\"/><Class IRI=\"#Order\"/></ObjectPropertyDomain>",
    "  <ObjectPropertyRange><ObjectProperty IRI=\"#placedBy\"/><Class IRI=\"#Client\"/></ObjectPropertyRange>",
    "</Ontology>"
  ] ++ "\n"
  let jschema := String.intercalate "\n" [
    "{",
    "  \"$schema\": \"https://json-schema.org/draft/2020-12/schema\",",
    "  \"title\": \"OrderEvent\",",
    "  \"type\": \"object\",",
    "  \"properties\": {",
    "    \"buyer\": {\"$ref\": \"#/$defs/Account\"},",
    "    \"status\": {\"type\": \"string\", \"enum\": [\"open\", \"closed\"]}",
    "  },",
    "  \"required\": [\"buyer\", \"status\"],",
    "  \"$defs\": {",
    "    \"Account\": {",
    "      \"type\": \"object\",",
    "      \"properties\": {\"email\": {\"type\": \"string\"}},",
    "      \"required\": [\"email\"]",
    "    }",
    "  }",
    "}"
  ] ++ "\n"
  let dbCases := (Json.mkObj [("cases", Json.arr #[
    Json.mkObj [("type", Json.str "Customer"), ("key", Json.str "acme-1")],
    Json.mkObj [("type", Json.str "Purchase"), ("key", Json.str "ord-1")]])]).compress
  let owlCases := (Json.mkObj [("cases", Json.arr #[
    Json.mkObj [("type", Json.str "Client"), ("key", Json.str "acme-1")],
    Json.mkObj [("type", Json.str "Order"), ("key", Json.str "ord-1")]])]).compress
  let apiCases := (Json.mkObj [("cases", Json.arr #[
    Json.mkObj [("type", Json.str "Account"), ("key", Json.str "acme-1")],
    Json.mkObj [("type", Json.str "OrderEvent"), ("key", Json.str "ord-1")]])]).compress
  let props := (Json.mkObj [("by", Json.str "ai"), ("mappings", Json.arr #[
    Json.mkObj [("from", Json.str "db:Customer"), ("to", Json.str "dom:Client"),
      ("relation", Json.str "same"), ("confidence", Json.num ⟨9, 1⟩)],
    Json.mkObj [("from", Json.str "db:Purchase"), ("to", Json.str "dom:Order"),
      ("relation", Json.str "same"), ("confidence", Json.num ⟨9, 1⟩)],
    Json.mkObj [("from", Json.str "db:Customer"), ("to", Json.str "api:Account"),
      ("relation", Json.str "same"), ("confidence", Json.num ⟨9, 1⟩)],
    -- Wrong mapping: Purchase is not Client
    Json.mkObj [("from", Json.str "db:Purchase"), ("to", Json.str "dom:Client"),
      ("relation", Json.str "same"), ("confidence", Json.num ⟨4, 1⟩)]])]).compress
  let d ← mkWs "cross-format" [
    ("ontologies/db/schema.sql", sql),
    ("ontologies/db/cases.json", dbCases),
    ("ontologies/dom/domain.owx", owx),
    ("ontologies/dom/cases.json", owlCases),
    ("ontologies/api/order.schema.json", jschema),
    ("ontologies/api/cases.json", apiCases),
    ("mappings/cross.json", props)]
  let o ← check d
  ensure (statusOf o "db:Customer" "dom:Client" == "match")
    s!"db:Customer / dom:Client expected match, got {statusOf o "db:Customer" "dom:Client"}"
  ensure (statusOf o "db:Customer" "api:Account" == "match")
    s!"db:Customer / api:Account expected match, got {statusOf o "db:Customer" "api:Account"}"
  -- OWL/XML declares Client and Order disjoint whereas SQL DDL does not, so Purchase/Order
  -- is weakened from `same` to `difference` to avoid adding a new rule to SQL DDL.
  ensure (statusOf o "db:Purchase" "dom:Order" == "difference")
    s!"db:Purchase / dom:Order expected difference (new disjointness rule from OWL/XML), got {statusOf o "db:Purchase" "dom:Order"}"
  ensure (statusOf o "db:Purchase" "dom:Client" == "discarded")
    s!"wrong mapping db:Purchase / dom:Client expected discarded, got {statusOf o "db:Purchase" "dom:Client"}"
  return "SQL<->OWL/XML: Customer/Client match, Purchase/Order difference, Purchase/Client discarded; SQL<->JSON-Schema: Customer/Account match"

/-- `property_graph` relation_types `subclass_of` (internal `subProp` and external
`narrower` decl), `same_as` decl, inherited `cardinality` (Lean `maxCard` rule +
`FactConflict` detection), and `schema_review` proving held violations against
inherited relation domain/range rules. -/
def testPropertyGraphRelationInheritance : TestM String := do
  let sch := Json.mkObj [
    ("entity_types", Json.arr #[
      Json.mkObj [("name", Json.str "Employee"), ("keys", Json.arr #[Json.str "name"]),
        ("properties", Json.mkObj [("name", Json.mkObj [("type", Json.str "string")])])],
      Json.mkObj [("name", Json.str "Manager"), ("subclass_of", Json.str "Employee"),
        ("keys", Json.arr #[Json.str "name"]),
        ("properties", Json.mkObj [("name", Json.mkObj [("type", Json.str "string")])])],
      Json.mkObj [("name", Json.str "Company"), ("keys", Json.arr #[Json.str "name"]),
        ("properties", Json.mkObj [("name", Json.mkObj [("type", Json.str "string")])])]]),
    ("relation_types", Json.arr #[
      -- Put child before parent to verify two-pass resolution of relIds and cardinality inheritance
      Json.mkObj [
        ("name", Json.str "DIRECTLY_REPORTS_TO"),
        ("subclass_of", Json.str "REPORTS_TO"),
        ("same_as", Json.arr #[Json.str "https://schema.org/supervisor"]),
        ("source", Json.str "Employee")],
      Json.mkObj [
        ("name", Json.str "REPORTS_TO"),
        ("source", Json.str "Employee"),
        ("target", Json.str "Manager"),
        ("cardinality", Json.str "many-to-one")],
      Json.mkObj [
        ("name", Json.str "EXTERNAL_WORKS_FOR"),
        ("subclass_of", Json.str "https://schema.org/worksFor"),
        ("source", Json.str "Employee"),
        ("target", Json.str "Company")]])]
  let pgA := (Json.mkObj [
    ("schema", sch),
    ("entities", Json.arr #[
      fcEnt "e1" "Employee" [("name", "Alice")] "Alice",
      fcEnt "m1" "Manager" [("name", "Bob")] "Bob",
      fcEnt "c1" "Company" [("name", "Acme")] "Acme"]),
    ("relations", Json.arr #[
      fcRel "r1" "DIRECTLY_REPORTS_TO" "e1" "m1" "Alice directly reports to Bob"]),
    ("held", Json.arr #[
      Json.mkObj [
        ("reason", Json.str "schema_violation"),
        ("kind", Json.str "relation"),
        ("type", Json.str "DIRECTLY_REPORTS_TO"),
        ("name", Json.str "Alice -> Acme"),
        ("source_type", Json.str "Employee"),
        ("target_type", Json.str "Company"),
        ("provenance", Json.arr #[Json.mkObj [
          ("evidence", Json.str "Alice directly reports to Acme"),
          ("verified", Json.bool true)]])]])]).compress
  let pgB := (Json.mkObj [
    ("schema", sch),
    ("entities", Json.arr #[
      fcEnt "e1" "Employee" [("name", "Alice")] "Alice",
      fcEnt "m2" "Manager" [("name", "Carol")] "Carol"]),
    ("relations", Json.arr #[
      fcRel "r1" "DIRECTLY_REPORTS_TO" "e1" "m2" "Alice directly reports to Carol"])]).compress
  let d ← mkWs "pg-rel-inherit" [("ontologies/a/pg.json", pgA), ("ontologies/b/pg.json", pgB)]
  let ws ← loadWorkspace d
  let some oa := ws.ontos.find? (·.name == "a") | throw "ontology a not loaded"
  let idOf (nm : String) : TestM Nat := do
    match ws.sig.terms.findIdx? (fun t => t.onto == "a" && t.name == nm) with
    | some i => return i
    | none => throw s!"term {nm} not found in ontology a"
  let empId ← idOf "Employee"
  let mgrId ← idOf "Manager"
  let repId ← idOf "REPORTS_TO"
  let dirId ← idOf "DIRECTLY_REPORTS_TO"
  let extId ← idOf "EXTERNAL_WORKS_FOR"
  let rs := oa.rules.toList.map (·.rule)
  ensure (rs.contains (.subProp dirId repId)) "missing subProp rule DIRECTLY_REPORTS_TO ⊑ REPORTS_TO"
  ensure (rs.contains (.maxCard empId dirId 1)) "missing inherited maxCard 1 rule on DIRECTLY_REPORTS_TO"
  ensure (oa.decls.any fun dc => dc.src == dirId && dc.dstIri == "https://schema.org/supervisor" && dc.rel == .same)
    s!"missing relation_types same_as decl: {oa.decls.size}"
  ensure (oa.decls.any fun dc => dc.src == extId && dc.dstIri == "https://schema.org/worksFor" && dc.rel == .narrower)
    s!"missing external relation_types subclass_of narrower decl: {oa.decls.size}"
  let ctx : Ctx := { ws := ws }
  let rev := reviewSchema ctx
  ensure (rev.proved == 1) s!"expected 1 proved held violation on inherited range, got {rev.proved}"
  ensure (rev.judged.any fun j => j.h.rel == dirId && j.side == "target" && j.ruleType == mgrId)
    "expected held violation on DIRECTLY_REPORTS_TO against inherited target rule Manager"
  let o ← check d
  let fcs := jArr o.json "fact_conflicts"
  ensure (fcs.size == 1) s!"expected 1 inherited-cardinality FactConflict, got {fcs.size}: {Json.arr fcs |>.compress}"
  let fc := fcs[0]!
  ensure (jStr fc "property" == some "DIRECTLY_REPORTS_TO" && jStr fc "cardinality" == some "many_to_one")
    s!"unexpected conflict metadata: {fc.compress}"
  return "relation subclass_of/same_as/inherited cardinality read, inherited held range proved, inherited FactConflict detected"

/-- RDF and JSON-LD readers map single-property `owl:hasKey` on an own property to
`Rule.key` (keeping composite and external keys in `unread`), and map `rdfs:range`
`rdfs:Datatype` `owl:oneOf` literal lists to `Rule.enum` with `litKey` consistency. -/
def testRdfHasKeyAndDatatypeOneOf : TestM String := do
  let jld := String.intercalate "\n" [
    "{",
    "  \"@context\": {",
    "    \"rdf\": \"http://www.w3.org/1999/02/22-rdf-syntax-ns#\",",
    "    \"rdfs\": \"http://www.w3.org/2000/01/rdf-schema#\",",
    "    \"owl\": \"http://www.w3.org/2002/07/owl#\",",
    "    \"xsd\": \"http://www.w3.org/2001/XMLSchema#\",",
    "    \"ex\": \"http://ex.test/oa157#\"",
    "  },",
    "  \"@graph\": [",
    "    {\"@id\": \"ex:Person\", \"@type\": \"owl:Class\",",
    "     \"owl:hasKey\": {\"@list\": [{\"@id\": \"ex:email\"}]}},",
    "    {\"@id\": \"ex:Order\", \"@type\": \"owl:Class\",",
    "     \"owl:hasKey\": {\"@list\": [{\"@id\": \"ex:org\"}, {\"@id\": \"ex:seq\"}]}},",
    "    {\"@id\": \"ex:ExtKeyed\", \"@type\": \"owl:Class\",",
    "     \"owl:hasKey\": {\"@list\": [{\"@id\": \"https://schema.org/identifier\"}]}},",
    "    {\"@id\": \"ex:email\", \"@type\": \"owl:DatatypeProperty\", \"rdfs:domain\": {\"@id\": \"ex:Person\"}},",
    "    {\"@id\": \"ex:org\", \"@type\": \"owl:DatatypeProperty\", \"rdfs:domain\": {\"@id\": \"ex:Order\"}},",
    "    {\"@id\": \"ex:seq\", \"@type\": \"owl:DatatypeProperty\", \"rdfs:domain\": {\"@id\": \"ex:Order\"}},",
    "    {\"@id\": \"ex:status\", \"@type\": \"owl:DatatypeProperty\", \"rdfs:domain\": {\"@id\": \"ex:Order\"},",
    "     \"rdfs:range\": {\"@type\": \"rdfs:Datatype\", \"owl:oneOf\": {\"@list\": [\"open\", \"closed\"]}}},",
    "    {\"@id\": \"ex:code\", \"@type\": \"owl:DatatypeProperty\", \"rdfs:domain\": {\"@id\": \"ex:Order\"},",
    "     \"rdfs:range\": {\"@type\": \"rdfs:Datatype\", \"owl:oneOf\": {\"@list\": [",
    "       {\"@value\": \"1\", \"@type\": \"xsd:integer\"},",
    "       {\"@value\": \"2\", \"@type\": \"xsd:integer\"}]}}}",
    "  ]",
    "}"
  ] ++ "\n"
  let ttl := String.intercalate "\n" [
    "@prefix rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#> .",
    "@prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> .",
    "@prefix owl: <http://www.w3.org/2002/07/owl#> .",
    "@prefix xsd: <http://www.w3.org/2001/XMLSchema#> .",
    "@prefix ex: <http://ex.test/oa157t#> .",
    "ex:Person a owl:Class ; owl:hasKey ( ex:email ) .",
    "ex:Order a owl:Class ; owl:hasKey ( ex:org ex:seq ) .",
    "ex:email a owl:DatatypeProperty ; rdfs:domain ex:Person .",
    "ex:org a owl:DatatypeProperty ; rdfs:domain ex:Order .",
    "ex:seq a owl:DatatypeProperty ; rdfs:domain ex:Order .",
    "ex:status a owl:DatatypeProperty ; rdfs:domain ex:Order ;",
    "  rdfs:range [ a rdfs:Datatype ; owl:oneOf ( \"open\" \"closed\" ) ] ."
  ] ++ "\n"
  let d ← mkWs "rdf-haskey-oneof" [
    ("ontologies/jld/schema.jsonld", jld),
    ("ontologies/ttl/schema.ttl", ttl)]
  let ws ← loadWorkspace d
  let some oj := ws.ontos.find? (·.name == "jld") | throw "jld ontology not loaded"
  let some ot := ws.ontos.find? (·.name == "ttl") | throw "ttl ontology not loaded"
  let idOf (oname nm : String) : TestM Nat := do
    match ws.sig.terms.findIdx? (fun t => t.onto == oname && t.name == nm) with
    | some i => return i
    | none => throw s!"term {nm} not found in {oname}"
  let jPerson ← idOf "jld" "Person"
  let jEmail ← idOf "jld" "email"
  let jOrder ← idOf "jld" "Order"
  let jOrg ← idOf "jld" "org"
  let jStatus ← idOf "jld" "status"
  let jCode ← idOf "jld" "code"
  let jrs := oj.rules.toList.map (·.rule)
  ensure (jrs.contains (.key jPerson jEmail)) "JSON-LD missing Rule.key for single own owl:hasKey"
  ensure (!jrs.contains (.key jOrder jOrg)) "JSON-LD composite owl:hasKey should not produce Rule.key"
  ensure (oj.unread.any fun u => (u.splitOn "Order: hasKey").length > 1)
    s!"JSON-LD composite owl:hasKey not kept in unread: {oj.unread}"
  let jExt ← idOf "jld" "ExtKeyed"
  let some extId := ws.sig.lookup "https://schema.org/identifier" | throw "external key property not read"
  ensure (jrs.contains (.key jExt extId) && !oj.unread.any fun u => (u.splitOn "ExtKeyed").length > 1)
    s!"JSON-LD owl:hasKey on an external property not read as Rule.key: {oj.unread}"
  ensure (jrs.contains (.enum jStatus ["open", "closed"]))
    "JSON-LD missing Rule.enum for plain-literal rdfs:Datatype owl:oneOf"
  let int1 := litKey "1" (V.xsd ++ "integer") ""
  let int2 := litKey "2" (V.xsd ++ "integer") ""
  ensure (jrs.contains (.enum jCode [int1, int2]))
    "JSON-LD missing Rule.enum with litKey for typed-literal rdfs:Datatype owl:oneOf"
  let tPerson ← idOf "ttl" "Person"
  let tEmail ← idOf "ttl" "email"
  let tStatus ← idOf "ttl" "status"
  let trs := ot.rules.toList.map (·.rule)
  ensure (trs.contains (.key tPerson tEmail)) "Turtle missing Rule.key for single own owl:hasKey"
  ensure (ot.unread.any fun u => (u.splitOn "Order: hasKey").length > 1)
    s!"Turtle composite owl:hasKey not kept in unread: {ot.unread}"
  ensure (trs.contains (.enum tStatus ["open", "closed"]))
    "Turtle missing Rule.enum for rdfs:Datatype owl:oneOf"
  return "JSON-LD & Turtle: single owl:hasKey (own or external property) -> key, composite -> unread, rdfs:Datatype owl:oneOf -> enum"

/-- OWL/XML, Functional and Manchester export one key and a data enumeration as
the RDF triples Turtle reads as `Rule.key` and `Rule.enum`. The file has no
unread rule. A key of two properties stays unread and is not `Rule.key`.
Manchester `{red, green}` stays an individual `oneOf`. -/
def testOwlKeyAndDatatypeOneOf : TestM String := do
  let ttl := String.intercalate "\n" [
    "@prefix owl: <http://www.w3.org/2002/07/owl#> .",
    "@prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> .",
    "@prefix ex: <http://ex.test/kt#> .",
    "ex:Person a owl:Class ; owl:hasKey ( ex:email ) .",
    "ex:email a owl:DatatypeProperty ; rdfs:domain ex:Person ;",
    "  rdfs:range [ a rdfs:Datatype ; owl:oneOf ( \"open\" \"closed\" ) ] ."
  ] ++ "\n"
  let owx := String.intercalate "\n" [
    "<?xml version=\"1.0\"?>",
    "<Ontology xmlns=\"http://www.w3.org/2002/07/owl#\" ontologyIRI=\"http://ex.test/kx\">",
    "  <Declaration><Class IRI=\"http://ex.test/kx#Person\"/></Declaration>",
    "  <Declaration><DataProperty IRI=\"http://ex.test/kx#email\"/></Declaration>",
    "  <Declaration><ObjectProperty IRI=\"http://ex.test/kx#code\"/></Declaration>",
    "  <DataPropertyDomain><DataProperty IRI=\"http://ex.test/kx#email\"/><Class IRI=\"http://ex.test/kx#Person\"/></DataPropertyDomain>",
    "  <HasKey><Class IRI=\"http://ex.test/kx#Person\"/><DataProperty IRI=\"http://ex.test/kx#email\"/></HasKey>",
    "  <HasKey><Class IRI=\"http://ex.test/kx#Person\"/><ObjectProperty IRI=\"http://ex.test/kx#code\"/></HasKey>",
    "  <DataPropertyRange><DataProperty IRI=\"http://ex.test/kx#email\"/><DataOneOf><Literal>open</Literal><Literal>closed</Literal></DataOneOf></DataPropertyRange>",
    "</Ontology>"
  ] ++ "\n"
  let ofn := String.intercalate "\n" [
    "Prefix(:=<http://ex.test/kf#>)",
    "Ontology(<http://ex.test/kf>",
    "  Declaration(Class(:Person))",
    "  Declaration(DataProperty(:email))",
    "  Declaration(ObjectProperty(:code))",
    "  DataPropertyDomain(:email :Person)",
    "  HasKey(:Person () (:email))",
    "  HasKey(:Person (:code) ())",
    "  DataPropertyRange(:email DataOneOf(\"open\" \"closed\"))",
    ")"
  ] ++ "\n"
  let omn := String.intercalate "\n" [
    "Prefix: : <http://ex.test/km#>",
    "Ontology: <http://ex.test/km>",
    "",
    "Class: Person",
    "  HasKey: email",
    "",
    "Class: Hue",
    "  EquivalentTo: {red, green}",
    "",
    "DataProperty: email",
    "  Domain: Person",
    "  Range: {\"open\", \"closed\"}",
    "",
    "ObjectProperty: code",
    "",
    "Individual: red",
    "Individual: green"
  ] ++ "\n"
  let owxC := String.intercalate "\n" [
    "<?xml version=\"1.0\"?>",
    "<Ontology xmlns=\"http://www.w3.org/2002/07/owl#\" ontologyIRI=\"http://ex.test/kxc\">",
    "  <Declaration><Class IRI=\"http://ex.test/kxc#Order\"/></Declaration>",
    "  <Declaration><DataProperty IRI=\"http://ex.test/kxc#org\"/></Declaration>",
    "  <Declaration><DataProperty IRI=\"http://ex.test/kxc#seq\"/></Declaration>",
    "  <HasKey><Class IRI=\"http://ex.test/kxc#Order\"/><DataProperty IRI=\"http://ex.test/kxc#org\"/><DataProperty IRI=\"http://ex.test/kxc#seq\"/></HasKey>",
    "</Ontology>"
  ] ++ "\n"
  let ofnC := String.intercalate "\n" [
    "Prefix(:=<http://ex.test/kfc#>)",
    "Ontology(<http://ex.test/kfc>",
    "  Declaration(Class(:Order))",
    "  Declaration(DataProperty(:org))",
    "  Declaration(DataProperty(:seq))",
    "  HasKey(:Order () (:org :seq))",
    ")"
  ] ++ "\n"
  let omnC := String.intercalate "\n" [
    "Prefix: : <http://ex.test/kmc#>",
    "Ontology: <http://ex.test/kmc>",
    "",
    "Class: Order",
    "  HasKey: org, seq",
    "",
    "DataProperty: org",
    "DataProperty: seq"
  ] ++ "\n"
  let d ← mkWs "owl-key-enum" [
    ("ontologies/ttl/s.ttl", ttl),
    ("ontologies/ox/s.owx", owx),
    ("ontologies/of/s.ofn", ofn),
    ("ontologies/om/s.omn", omn),
    ("ontologies/oxc/s.owx", owxC),
    ("ontologies/ofc/s.ofn", ofnC),
    ("ontologies/omc/s.omn", omnC)]
  let ws ← loadWorkspace d
  let idOf (on nm : String) : TestM Nat := do
    match ws.sig.terms.findIdx? (fun t => t.onto == on && t.name == nm) with
    | some i => return i
    | none => throw s!"term {nm} not found in {on}"
  let checkOne (on : String) (objKey : Bool) : TestM Unit := do
    let some o := ws.ontos.find? (·.name == on) | throw s!"{on} ontology not loaded"
    ensure o.unreadFiles.isEmpty s!"{on} file not read: {o.unreadFiles}"
    ensure o.unread.isEmpty s!"{on} unread rules: {o.unread}"
    let person ← idOf on "Person"
    let email ← idOf on "email"
    let rs := o.rules.toList.map (·.rule)
    ensure (rs.contains (.key person email)) s!"{on} missing Rule.key for one data property"
    ensure (rs.contains (.dom email person)) s!"{on} missing domain"
    ensure (rs.contains (.enum email ["open", "closed"])) s!"{on} missing Rule.enum ({rs.length} rules)"
    if objKey then
      let code ← idOf on "code"
      ensure (rs.contains (.key person code)) s!"{on} missing Rule.key for one object property"
  checkOne "ttl" false
  checkOne "ox" true
  checkOne "of" true
  checkOne "om" false
  let some om := ws.ontos.find? (·.name == "om") | throw "om ontology not loaded"
  let omRs := om.rules.toList.map (·.rule)
  ensure (omRs.any fun r => match r with | .oneOf _ is => is.length == 2 | _ => false)
    s!"Manchester individual oneOf was not read ({omRs.length} rules)"
  let checkComp (on : String) : TestM Unit := do
    let some o := ws.ontos.find? (·.name == on) | throw s!"{on} ontology not loaded"
    ensure o.unreadFiles.isEmpty s!"{on} composite file not read: {o.unreadFiles}"
    ensure (o.unread.any fun u => (u.splitOn "hasKey").length > 1)
      s!"{on} composite key not kept unread: {o.unread}"
    let rs := o.rules.toList.map (·.rule)
    ensure (!rs.any fun r => match r with | .key .. => true | _ => false)
      s!"{on} composite key became Rule.key ({rs.length} rules)"
  checkComp "oxc"
  checkComp "ofc"
  checkComp "omc"
  return "OWL/XML, Functional, Manchester: one key and data oneOf match Turtle; composite stays unread; individual oneOf stays oneOf"

/-- `normDateBound` normalizes fullwidth digits/separators, `/` and `.` separators,
and single-digit month/day so non-overlapping temporal facts are excluded from conflicts. -/
def testFactConflictTemporalFullwidth : TestM String := do
  ensure (normDateBound "２０２４－３－５" false == "2024-03-05")
    s!"fullwidth hyphen single-digit failed: {normDateBound "２０２４－３－５" false}"
  ensure (normDateBound "２０２４／３" true == "2024-03-31")
    s!"fullwidth slash year-month end failed: {normDateBound "２０２４／３" true}"
  ensure (normDateBound "２０２４．３．５" false == "2024-03-05")
    s!"fullwidth dot date failed: {normDateBound "２０２４．３．５" false}"
  ensure (normDateBound "2024/3/5" false == "2024-03-05")
    s!"ASCII slash date failed: {normDateBound "2024/3/5" false}"
  ensure (normDateBound "2024.3.5" false == "2024-03-05")
    s!"ASCII dot date failed: {normDateBound "2024.3.5" false}"
  ensure (normDateBound "2024-3" false == "2024-03-01" && normDateBound "2024-3" true == "2024-03-31")
    s!"single-digit month bounds failed: {normDateBound "2024-3" false} / {normDateBound "2024-3" true}"
  let sch := fcSchema
    [("Employee", [("name", "string")]), ("Team", [("name", "string")])]
    [("LEADS", "Employee", "Team", "one_to_one")]
  let pgA := (Json.mkObj [
    ("schema", sch),
    ("entities", Json.arr #[
      fcEnt "e1" "Employee" [("name", "Alice")] "Alice",
      fcEnt "e2" "Employee" [("name", "Bob")] "Bob",
      fcEnt "t1" "Team" [("name", "Alpha")] "Alpha",
      fcEnt "t2" "Team" [("name", "Gamma")] "Gamma"]),
    ("relations", Json.arr #[
      -- Non-overlapping: 2023/1/1 .. 2023.12.31 (fullwidth) vs 2024-1 .. 2024/6/5
      fcRel "r1" "LEADS" "e1" "t1" "Alice led Alpha in 2023" (some "２０２３／１／１") (some "２０２３．１２．３１"),
      -- Overlapping: 2024-1-1 .. 2024-6-30 (fullwidth) vs 2024.3.1 .. 2024.9.1
      fcRel "r2" "LEADS" "e2" "t2" "Bob led Gamma in H1 2024" (some "２０２４－１－１") (some "２０２４－６－３０")])]).compress
  let pgB := (Json.mkObj [
    ("schema", sch),
    ("entities", Json.arr #[
      fcEnt "e1" "Employee" [("name", "Alice")] "Alice",
      fcEnt "e2" "Employee" [("name", "Bob")] "Bob",
      fcEnt "t1" "Team" [("name", "Beta")] "Beta",
      fcEnt "t2" "Team" [("name", "Delta")] "Delta"]),
    ("relations", Json.arr #[
      fcRel "r1" "LEADS" "e1" "t1" "Alice led Beta in H1 2024" (some "2024-1") (some "2024/6/5"),
      fcRel "r2" "LEADS" "e2" "t2" "Bob led Delta in Q2-Q3 2024" (some "2024.3.1") (some "2024.9.1")])]).compress
  let d ← mkWs "fact-conflict-fullwidth" [("ontologies/a/pg.json", pgA), ("ontologies/b/pg.json", pgB)]
  let o ← check d
  let fcs := jArr o.json "fact_conflicts"
  ensure (fcs.size == 1) s!"expected 1 overlapping conflict (Bob), got {fcs.size}: {Json.arr fcs |>.compress}"
  ensure (jStr fcs[0]! "entity_key" == some "Bob") s!"expected conflict on Bob, got {fcs[0]!.compress}"
  return "fullwidth/slash/dot/single-digit non-overlapping interval excluded; overlapping Bob flagged"

/-! ## Kernel consistency (`witness_consistent`) and refutation (`refuted_sound`) -/

def testKernelConsistencyAndRefutation : TestM String := do
  -- 1. FinModel.toLean serialization (empty cofin vs non-empty cofin, nodes and string values)
  let m0 : FinModel := { cls := [(1, .node 0)], rel := [(5, .node 0, .val "ok")], inds := [(2, .node 1)], units := [(5, "EUR")] }
  let s0 := m0.toLean
  ensure ((s0.splitOn "(1, .node 0)").length > 1) s!"FinModel.toLean missing cls: {s0}"
  ensure ((s0.splitOn "(5, .node 0, .val \"ok\")").length > 1) s!"FinModel.toLean missing rel: {s0}"
  ensure ((s0.splitOn "(2, .node 1)").length > 1) s!"FinModel.toLean missing inds: {s0}"
  ensure ((s0.splitOn "(5, \"EUR\")").length > 1) s!"FinModel.toLean missing units: {s0}"
  ensure ((s0.splitOn "cofin").length == 1) s!"FinModel.toLean unexpected cofin: {s0}"
  let m1 : FinModel := { m0 with cofin := [3] }
  ensure ((m1.toLean.splitOn "cofin := [3]").length > 1) s!"FinModel.toLean missing cofin: {m1.toLean}"
  -- 2. Connected-component splitting by shared concepts
  let comps := splitRuleComponents #[.sub 0 1, .sub 1 2, .disj 10 11, .sub 20 21, .sub 21 22]
  ensure (comps.size == 3) s!"expected 3 connected components, got {comps.size}"
  -- 3. End-to-end check with kernel verification: multi-component ontology + refuted verdict + proved verdict
  let ontoA := ntFile [
    -- Component 1: Person/Agent/Org
    owlClass (A "Agent"), owlClass (A "Person"), owlClass (A "Org"),
    subOf (A "Person") (A "Agent"), subOf (A "Org") (A "Agent"), disjWith (A "Person") (A "Org"),
    -- Component 2 (disconnected): Vehicle/Car
    owlClass (A "Vehicle"), owlClass (A "Car"), subOf (A "Car") (A "Vehicle"),
    -- Component 3 (disconnected): Fruit/Apple
    owlClass (A "Fruit"), owlClass (A "Apple"), subOf (A "Apple") (A "Fruit")]
  let ontoB := ntFile [
    owlClass (B "Entity"), owlClass (B "Human"), owlClass (B "Company"),
    subOf (B "Human") (B "Entity"), subOf (B "Company") (B "Entity")]
  let dec := mappingsJson [("a:Person", "same", "b:Human")]
  let props := mappingsJson [("a:Org", "same", "b:Company")]
  let wsDir ← mkWs "kernel-cons-ref" [
    ("ontologies/a/a.nt", ontoA),
    ("ontologies/b/b.nt", ontoB),
    ("decisions/d.json", dec),
    ("mappings/ai.json", props)]
  let outDir := (← workRoot) / "kernel-cons-ref-out"
  if ← outDir.pathExists then IO.FS.removeDirAll outDir
  let proc ← IO.Process.output { cmd := toolBin, args := #["check", wsDir.toString, "--out", outDir.toString, "--lang", "en"] }
  ensure (proc.exitCode == 0) s!"check failed ({proc.exitCode}): {proc.stderr}"
  let proofs ← IO.FS.readFile (outDir / "proofs" / "Proofs.lean")
  ensure ((proofs.splitOn "witness_consistent").length > 1) "Proofs.lean lacks witness_consistent"
  ensure ((proofs.splitOn "refuted_sound'").length > 1) "Proofs.lean lacks refuted_sound'"
  ensure ((proofs.splitOn "checkProof_sound").length > 1 || (proofs.splitOn "proved_sound'").length > 1)
    "Proofs.lean lacks checkProof_sound / proved_sound'"
  let j ← readJsonFile (outDir / "report.json")
  let kj := j.getObjValD "summary" |>.getObjValD "kernel"
  let nProved := (kj.getObjValAs? Nat "proved").toOption.getD 0
  let nRefuted := (kj.getObjValAs? Nat "refuted").toOption.getD 0
  let nCons := (kj.getObjValAs? Nat "consistent").toOption.getD 0
  ensure (nProved ≥ 1 && nRefuted ≥ 1 && nCons ≥ 5) s!"kernel counts: proved={nProved}, refuted={nRefuted}, consistent={nCons}"
  let consArr := jArr j "consistency"
  let some consA := consArr.find? (jStr · "target" == some "a") | throw "no consistency entry for a"
  let some consM := consArr.find? (jStr · "target" == some "merged") | throw "no consistency entry for merged"
  ensure ((consA.getObjValAs? Nat "components_total").toOption == some 3) s!"a components: {consA.compress}"
  ensure ((consA.getObjValAs? Nat "components_checked").toOption == some 3) s!"a checked: {consA.compress}"
  ensure (jStr consA "level" == some "kernel proof") s!"a level: {consA.compress}"
  ensure (jStr consM "level" == some "kernel proof") s!"merged level: {consM.compress}"
  let items := jArr j "items"
  let hasRefKernel := items.any fun it =>
    (jArr it "verdicts").any fun v =>
      jStr v "verdict" == some "refuted" && jStr v "level" == some "kernel proof" && (jStr v "lean_name").isSome
  ensure hasRefKernel s!"no refuted verdict marked kernel proof in report.json"
  let md ← IO.FS.readFile (outDir / "report.md")
  ensure ((md.splitOn "## Consistency").length > 1) "report.md lacks Consistency section"
  ensure ((md.splitOn "connected components").length > 1) "report.md lacks connected components scope"
  for f in forbidden do
    ensure ((md.splitOn f).length == 1) s!"report.md contains forbidden token {f}"
  -- 4. Run.itemLevel supports primary refuted items
  let ws ← loadWorkspace wsDir
  let a ← analyze ws
  let refItem : Item := {
    id := "ref001", kind := .newSub, status := .unconfirmed, claim := .sub 1 0,
    case_ := { real := false, id := "c1" },
    verdicts := #[{ where_ := "a", verdict := "refuted", scope := "all cases", theorem_ := theoremRefuted,
                    rules := #[.sub 0 1], model := some { cls := [(1, .node 0)], rel := [], inds := [], units := [] } }] }
  let rChecked : Run := { a := a, items := #[refItem], lang := .en, kernel := ({} : Std.HashSet String).insert "ref001" }
  let rUnchecked : Run := { a := a, items := #[refItem], lang := .en }
  ensure (rChecked.itemLevel refItem == "kernel proof") "primary refuted item not kernel proof when in r.kernel"
  ensure (rUnchecked.itemLevel refItem == "execution check") "primary refuted item not execution check when absent from r.kernel"
  return s!"kernel verified {nProved} proved, {nRefuted} refuted, {nCons} consistency components (a: 3/3 components, merged: kernel proof)"

/-! ## An `overlaps` check closes only the new overlap (MOL-118) -/

/-- Above `deepSearchRules` an `overlaps` candidate of two classes skips the sweep of
individuals and older overlaps (`checkCandidate`): the overlap rule adds no edge, so
that sweep can find a contradiction `base` lacks only through the new overlap. Here
the check must give what the full sweep gives, with `base` consistent and not, and
`rejectOnly` (the power checks) must reject exactly when the full check does. -/
def testOverlapSweep : TestM String := do
  let pads := (List.range 300).map fun i => subOf (A s!"Pad{i}") (A s!"Pad{i + 1}")
  let ontoA := ntFile ([owlClass (A "X"), owlClass (A "W"), owlClass (A "V"), disjWith (A "X") (A "W")] ++ pads)
  let ontoB := ntFile [owlClass (B "U"), owlClass (B "Z")]
  let wsDir ← mkWs "overlap-sweep" [("ontologies/a/a.nt", ontoA), ("ontologies/b/b.nt", ontoB)]
  let ws ← loadWorkspace wsDir
  let (c, _) := buildCtx ws
  let findTerm (o nm : String) : Option Nat :=
    (ws.ontos.find? (·.name == o)).bind fun on =>
      on.terms.find? fun i => (ws.sig.term i).name == nm
  let some x := findTerm "a" "X" | throw "a:X not found"
  let some w := findTerm "a" "W" | throw "a:W not found"
  let some v := findTerm "a" "V" | throw "a:V not found"
  let some u := findTerm "b" "U" | throw "b:U not found"
  let some z := findTerm "b" "Z" | throw "b:Z not found"
  -- the context: both ontologies and b:U narrower a:W; then an individual in a:X and a:W
  let onto : Array RuleRec := ws.ontos.foldl (fun acc o => acc ++ o.rules) #[]
  let base1 := KB.ofRules (onto ++ mappingRules c u w .narrower "context")
  let base2 := base1.addAll #[⟨.isA 0 x, "case"⟩, ⟨.isA 0 w, "case"⟩]
  ensure (base1.rules.size > deepSearchRules) s!"only {base1.rules.size} rules: the shortcut is not taken"
  ensure (base1.incons.isNone && base2.incons.isSome) "base1 must be consistent and base2 not"
  let mut n := 0
  for (base, a, b, want) in [(base1, x, u, true), (base1, v, z, false), (base2, x, u, true), (base2, v, z, false),
                             (base2, x, z, false)] do
    -- the full sweep the shortcut stands for
    let kb := base.addAll (mappingRules c a b .overlaps "the candidate mapping")
    let below := kb.below #[3 * a, 3 * b]
    let inds := kb.individuals.filter fun i => (kb.indSeeds.getD i #[]).any fun (s, _) => below.contains s
    let swept := (kb.incons (some inds) (touched := some below)).isSome && (base.incons (some inds) (touched := some below)).isNone
    let full := swept || (kb.closeAndClash (hyp [3 * a, 3 * b])).2.isSome
    let res := checkCandidate c base a b .overlaps
    let fast := checkCandidate c base a b .overlaps (rejectOnly := true)
    ensure (res.rejected == want && full == want) s!"overlaps {a} {b}: rejected {res.rejected}, full sweep {full}, expected {want}"
    ensure (fast.rejected == res.rejected) s!"overlaps {a} {b}: rejectOnly gives {fast.rejected}, the full check {res.rejected}"
    n := n + 1
  return s!"{n} overlaps checks match the full sweep, with a consistent and an inconsistent context"

/-! ## `data_disagrees` kernel proof promotion (CWA) -/

def testDataDisagreesKernelProof : TestM String := do
  -- Two ontologies with overlapping key space:
  --   alice: a:Person, b:Firm (not b:Human -> breaks a:Person same/narrower b:Human)
  --   bob:   a:Person, b:Human (shared -> breaks a:Person disjoint b:Human; breaks a:Company broader b:Human)
  --   acme:  a:Company, b:Firm (a:Company & b:Human have both=0, onlyX=1, onlyY=1 -> breaks overlaps)
  let ontoA := ntFile [owlClass (A "Person"), owlClass (A "Company"), owlClass (A "Vendor")]
  let ontoB := ntFile [owlClass (B "Human"), owlClass (B "Firm")]
  let ca := casesJson [("Person", "alice"), ("Person", "bob"), ("Company", "acme"), ("Vendor", "acme")]
  let cb := casesJson [("Firm", "alice"), ("Human", "bob"), ("Firm", "acme")]
  let decs := mappingsJson [
    ("a:Person", "same", "b:Human"),
    ("a:Company", "broader", "b:Human"),
    ("a:Vendor", "overlaps", "b:Human")]
  let wsDir ← mkWs "data-disagrees-kernel" [
    ("ontologies/a/a.nt", ontoA),
    ("ontologies/a/cases.json", ca),
    ("ontologies/b/b.nt", ontoB),
    ("ontologies/b/cases.json", cb),
    ("decisions/d.json", decs)]
  -- 1. Direct checkCandidate & dataFinding checks for same, narrower, broader, disjoint, overlaps
  let ws ← loadWorkspace wsDir
  let (c, _) := buildCtx ws
  let findTerm (o nm : String) : Option Nat :=
    (ws.ontos.find? (·.name == o)).bind fun on =>
      on.terms.find? fun i => (ws.sig.term i).name == nm
  let some idPerson := findTerm "a" "Person" | throw "a:Person not found"
  let some idCompany := findTerm "a" "Company" | throw "a:Company not found"
  let some idHuman := findTerm "b" "Human" | throw "b:Human not found"
  let emptyKb : KB := {}
  let relCases : List (String × Nat × Nat × Rel) := [
    ("same", idPerson, idHuman, .same),
    ("narrower", idPerson, idHuman, .narrower),
    ("broader", idCompany, idHuman, .broader),
    ("disjoint", idPerson, idHuman, .disjoint)]
  for (label, x, y, rel) in relCases do
    let res := checkCandidate c emptyKb x y rel
    let some df := res.dataAgainst | throw s!"{label}: expected dataAgainst finding"
    ensure (!df.rules.isEmpty) s!"{label}: checkCandidate left rules empty"
    let some minRs := minimize df.rules df.claim | throw s!"{label}: minimize/judge failed on {df.rules.map (fun r => r.rule.toLean)}"
    ensure (isMinimal minRs df.claim) s!"{label}: rule set not minimal"
    if rel == Rel.disjoint then
      ensure (minRs.any fun (r : RuleRec) => match r.rule with | Rule.disj .. => true | _ => false) s!"disjoint: missing Rule.disj"
      ensure ((minRs.filter fun (r : RuleRec) => match r.rule with | Rule.isA .. => true | _ => false).size == 2) s!"disjoint: expected 2 Rule.isA"
    else
      ensure (minRs.any fun (r : RuleRec) => match r.rule with | Rule.isA .. => true | _ => false) s!"{label}: missing Rule.isA"
      ensure (minRs.any fun (r : RuleRec) => match r.rule with | Rule.notA .. => true | _ => false) s!"{label}: missing Rule.notA"
      ensure (minRs.any fun (r : RuleRec) => match r.rule with | Rule.sub .. => true | _ => false) s!"{label}: missing Rule.sub"
  -- overlaps: safe fallback to execution check (unproved)
  let ovRes := checkCandidate c emptyKb idCompany idHuman .overlaps
  let some ovDf := ovRes.dataAgainst | throw "overlaps: expected dataAgainst finding"
  ensure ((minimize ovDf.rules ovDf.claim).isNone) "overlaps: should fall back to unproved execution check"
  -- 2. End-to-end CLI with Lean kernel verification (EN & KO)
  let outEn := (← workRoot) / "data-disagrees-kernel-en"
  let outKo := (← workRoot) / "data-disagrees-kernel-ko"
  if ← outEn.pathExists then IO.FS.removeDirAll outEn
  if ← outKo.pathExists then IO.FS.removeDirAll outKo
  let procEn ← IO.Process.output { cmd := toolBin, args := #["check", wsDir.toString, "--out", outEn.toString, "--lang", "en"] }
  ensure (procEn.exitCode == 1) s!"EN check expected conflict exit 1, got {procEn.exitCode}: {procEn.stderr}"
  let procKo ← IO.Process.output { cmd := toolBin, args := #["check", wsDir.toString, "--out", outKo.toString, "--lang", "ko"] }
  ensure (procKo.exitCode == 1) s!"KO check expected conflict exit 1, got {procKo.exitCode}: {procKo.stderr}"
  -- Proofs.lean has proved_sound' with .isA and .notA for data_disagrees
  let proofs ← IO.FS.readFile (outEn / "proofs" / "Proofs.lean")
  ensure (((proofs.splitOn "checkProof_sound").length > 1 && (proofs.splitOn "(by decide +kernel)").length > 1) ||
          (proofs.splitOn "proved_sound' (by decide +kernel)").length > 1 ||
          (proofs.splitOn "proved_sound_with' (d := ").length > 1)
    "Proofs.lean lacks checkProof_sound / proved_sound' / proved_sound_with' (by decide +kernel)"
  ensure ((proofs.splitOn ".isA").length > 1 && (proofs.splitOn ".notA").length > 1 && (proofs.splitOn ".incons").length > 1)
    s!"Proofs.lean missing .isA/.notA/.incons: {proofs}"
  -- report.json checks
  let j ← readJsonFile (outEn / "report.json")
  let dataItems := (jArr j "items").filter (jStr · "kind" == some "data_disagrees")
  ensure (dataItems.size ≥ 3) s!"expected ≥3 data_disagrees items (same, broader, overlaps), got {dataItems.size}"
  let kernelData := dataItems.filter (jStr · "level" == some "kernel proof")
  let fallbackData := dataItems.filter (jStr · "level" == some "execution check")
  ensure (kernelData.size ≥ 2) s!"expected ≥2 kernel-proved data_disagrees items, got {kernelData.size}"
  ensure (fallbackData.size == 1) s!"expected 1 execution-check fallback (overlaps), got {fallbackData.size}"
  for it in kernelData do
    -- the theorem of the depth that proved it: `proved_sound` at `witnessDepth`,
    -- `proved_sound_with` at a shallower or deeper one
    ensure (jStr it "theorem" == some theoremProved || jStr it "theorem" == some theoremProvedWith)
      s!"item theorem: {it.compress}"
    ensure ((jStr it "lean_name").isSome) s!"item missing lean_name: {it.compress}"
    let v0 := (jArr it "verdicts")[0]!
    ensure (jStr v0 "verdict" == some "proved") s!"verdict0 not proved: {v0.compress}"
    ensure (jStr v0 "level" == some "kernel proof") s!"verdict0 not kernel proof: {v0.compress}"
    ensure ((((jStr v0 "scope").getD "").splitOn "CWA").length > 1) s!"verdict0 missing CWA scope: {v0.compress}"
  -- Markdown EN & KO checks (CWA scope + kernel proof level + no forbidden tokens)
  let mdEn ← IO.FS.readFile (outEn / "report.md")
  ensure ((mdEn.splitOn "closed-world assumption (CWA").length > 1) "EN report.md missing CWA scope"
  ensure ((mdEn.splitOn "Level: kernel proof").length > 1) "EN report.md missing kernel proof level"
  let mdKo ← IO.FS.readFile (outKo / "report.md")
  ensure ((mdKo.splitOn "닫힌 세계 가정(CWA: 해당 온톨로지 데이터에 키가 없으면 소속되지 않은 것으로 간주)").length > 1)
    "KO report.md missing Korean CWA scope"
  ensure ((mdKo.splitOn "검증 수준: 커널 증명").length > 1) "KO report.md missing Korean kernel proof level"
  for md in [mdEn, mdKo] do
    for f in forbidden do
      ensure ((md.splitOn f).length == 1) s!"report.md contains forbidden token {f}"
  return s!"{kernelData.size} data_disagrees items kernel-proved (isA/notA/sub, CWA scope EN/KO), {fallbackData.size} overlaps safely fell back to execution check"

/-! ## Parameterized `witnessDepth` and progressive depth retry -/

def testDeepWitnessDepth : TestM String := do
  -- 1. All four depth-4+ chains (someVal/allVal, union, comp, minCardRev):
  --    unknown at default depth 3, proved at depth 4 and via judgeProgressive (depth 5),
  --    and minimized via minimizeWithDepth at depth 5.
  let cases : List (String × List Rule × Claim) := [
    ("someVal_allVal", Tests.deepSomeAllRules, .empty 0),
    ("union", Tests.deepUnionRules, .empty 0),
    ("comp", Tests.deepCompRules, .sub 99 100),
    ("minCardRev", Tests.deepMinCardRevRules, .sub 0 60)]
  let mut items : Array Item := #[]
  for (label, rs, cl) in cases do
    let v3 := judge rs cl
    ensure (!v3.isProved && !v3.isRefuted) s!"{label}: expected unknown at depth 3, got {repr v3}"
    let v4 := judgeWith 4 rs cl
    ensure v4.isProved s!"{label}: expected proved at depth 4, got {repr v4}"
    let (vp, dp) := judgeProgressive rs cl
    ensure (vp.isProved && dp == 5) s!"{label}: expected judgeProgressive=(proved, 5), got ({repr vp}, {dp})"
    let recs : Array RuleRec := rs.toArray.map fun r => ⟨r, "test"⟩
    let some (minRs, minD) := minimizeWithDepth recs cl | throw s!"{label}: minimizeWithDepth failed"
    ensure (minD == 5) s!"{label}: expected minimizeWithDepth depth 5, got {minD}"
    ensure (isMinimalWith minD minRs cl) s!"{label}: minimized set not minimal at depth {minD}"
    items := items.push {
      id := s!"deep_{label}", kind := .unsat, status := .conflict,
      claim := cl, case_ := { real := false, id := label },
      verdicts := #[{ where_ := "merged", verdict := "proved", scope := "all cases", theorem_ := theoremProvedWith }],
      rules := minRs, proofDepth := minD }
  -- 2. KB.slice with depth 5 collects the 4-deep someVal/allVal chain
  let deepKb := KB.ofRules (Tests.deepSomeAllRules.toArray.map fun r => ⟨r, "deep"⟩)
  let some sl5 := deepKb.slice #[0] (depth := 5) | throw "KB.slice depth 5 returned none"
  ensure (judgeWith 5 sl5.toList (.empty 0)).isProved s!"KB.slice depth 5 did not suffice for judgeWith 5 (got {sl5.size} rules)"
  -- 3. kernelSource generates `proved_sound_with' (d := 5) (by decide +kernel)` and Lean kernel checks it
  let src := kernelSource items #[]
  ensure ((src.splitOn "proved_sound_with' (d := 5) (by decide +kernel)").length == cases.length + 1)
    s!"kernelSource missing expected proved_sound_with' calls:\n{src}"
  let outDir := (← workRoot) / "deep-witness-depth"
  IO.FS.createDirAll outDir
  let proofFile := outDir / "Proofs.lean"
  IO.FS.writeFile proofFile src
  let proc ← IO.Process.output { cmd := "lake", args := #["env", "lean", proofFile.toString] }
  ensure (proc.exitCode == 0) s!"Lean kernel check of generated deep Proofs.lean failed ({proc.exitCode}): {proc.stdout}{proc.stderr}"
  return s!"{cases.length} depth-4+ chains (someVal/allVal, union, comp, minCardRev): unknown@3 -> proved@4/5, minimizeWithDepth + KB.slice + kernel Proofs.lean verified"

/-! ## Proof-Carrying Checker (MOL-54) -/

def testProofCarryingChecker : TestM String := do
  -- 1. Broad rule coverage: prover generates valid certificates accepted by `checkProof`
  let coverageCases : List (String × List Rule × Claim) := [
    ("sub_chain", [.sub 0 1, .sub 1 2, .sub 2 3], .sub 0 3),
    ("disj_empty", [.sub 0 1, .sub 0 2, .disj 1 2], .empty 0),
    ("subProp_dom_rng", [.someVal 0 5 2, .subProp 5 6, .dom 6 3], .sub 0 3),
    ("inv_symm", [.someVal 0 5 2, .inv 5 6, .symm 6, .dom 6 3], .sub 0 3),
    ("inter", [.sub 0 1, .sub 0 2, .inter 3 [1, 2]], .sub 0 3),
    ("hasVal_trans_rev", [.sub 0 1, .hasVal 0 5 10, .edge 5 10 11, .trans 5,
                          .hasValRev 3 5 11, .inter 2 [1, 3]], .sub 0 2),
    ("hasLit_defn", [.hasLit 0 5 "dry", .sub 0 1, .defn 2 1 5 "dry"], .sub 0 2),
    ("oneOf_union", [.union 0 [1, 2], .oneOf 1 [10, 11], .isA 10 3, .isA 11 3, .sub 2 3], .sub 0 3),
    ("comp_lem", [.disj 0 2, .comp 1 2], .sub 0 1),
    ("allValRev_func", [.func 5, .hasVal 0 5 10, .oneOf 2 [10, 11], .allValRev 1 5 2], .sub 0 1),
    ("minCardRev_disj", [.someVal 0 5 2, .someVal 0 5 3, .disj 2 3, .minCardRev 1 5 2], .sub 0 1),
    ("maxCardRev_func", [.func 5, .maxCardRev 1 5 1], .sub 0 1),
    ("card_clash", [.minCard 0 5 2, .maxCard 1 6 1, .sub 0 1, .subProp 5 6], .empty 0),
    ("enum_clash", [.hasLit 0 5 "bad", .enum 5 ["ok"]], .empty 0),
    ("unit_clash", [.unit 3 "EUR", .unit 4 "USD", .sameUnit 3 4], .incons),
    ("irrefl_clash", [.edge 5 10 10, .irrefl 5], .incons),
    ("notA_clash", [.isA 7 0, .notA 7 1, .sub 0 1], .incons),
    ("overlap_clash", [.overlap 0 1, .disj 0 1], .incons),
    ("key_func_clash", [.isA 10 0, .isA 11 0, .edge 5 10 20, .edge 5 11 20,
                        .key 0 5, .isA 10 1, .notA 11 1], .incons)]
  for (label, rs, cl) in coverageCases do
    let some pf := prove rs cl | throw s!"{label}: prove returned none"
    ensure (checkProof rs cl pf) s!"{label}: checkProof rejected prover output"

  -- 2. Tamper rejection: forged or damaged certificates must return `checkProof = false`
  let tamperCases : List (String × List Rule × Claim × Proof) := [
    ("missing_rule", [.sub 0 1], .sub 0 2,
      .step (.sub 0 0 1) (.step (.sub 0 1 2) (.clashNeg 0 2))),
    ("missing_premise", [.sub 0 1, .sub 1 2], .sub 0 2,
      .step (.sub 0 1 2) (.clashNeg 0 2)),
    ("wrong_claim", [.sub 0 1, .sub 1 2], .sub 0 3,
      .step (.sub 0 0 1) (.step (.sub 0 1 2) (.clashNeg 0 2))),
    ("unbounded_node_comp", [.comp 1 2], .empty 0,
      .compBranch 1 2 99 (.clashComp 1 2 99) (.clashComp 1 2 99)),
    ("missing_union_branch", [.union 0 [1, 2], .disj 1 3], .empty 0,
      .unionBranch 0 0 [1, 2] [.clashDisj 1 3 0]),
    ("bad_prop_chain", [.minCard 0 5 2, .maxCard 0 6 1], .empty 0,
      .clashCard 0 5 2 0 6 1 0 [.subProp 5 6 false]),
    ("bad_unit_chain", [.unit 3 "EUR", .unit 4 "USD"], .incons,
      .clashUnit 3 4 "EUR" "USD" [{ p := 3, q := 4, rev := false }]),
    ("same_unit_not_clash", [.unit 3 "EUR", .unit 4 "EUR", .sameUnit 3 4], .incons,
      .clashUnit 3 4 "EUR" "EUR" [{ p := 3, q := 4, rev := false }]),
    ("forged_disj", [.sub 0 1], .empty 0,
      .clashDisj 0 1 0),
    ("forged_enum_valid_val", [.hasLit 0 5 "ok", .enum 5 ["ok"]], .empty 0,
      .step (.hasLit 0 5 0 "ok") (.clashEnum 5 0 "ok" ["ok"]))]
  for (label, rs, cl, badPf) in tamperCases do
    ensure (!checkProof rs cl badPf) s!"tamper case '{label}' was unexpectedly accepted!"

  -- 3. Extended OWL beyond `judge`:
  --    (a) Multi-branching union + someVal + allVal + comp + trans + func
  --    (b) Deep 6-level someVal + allVal + trans chain
  let deepTransRules : List Rule := [
    .trans 50, .allVal 0 50 90,
    .someVal 0 50 1, .someVal 1 50 2, .someVal 2 50 3,
    .someVal 3 50 4, .someVal 4 50 5, .someVal 5 50 6,
    .disj 6 90]
  let extCases : List (String × List Rule × Claim) := [
    ("complex_union_some_all_comp_trans_func", Tests.complexOwlCertRules, .empty 0),
    ("deep_6hop_trans_some_all", deepTransRules, .empty 0)]
  let mut certItems : Array Item := #[]
  for (label, rs, cl) in extCases do
    ensure (!(judgeWith 8 rs cl).isProved) s!"{label}: expected judgeWith 8 not to prove it"
    let recs : Array RuleRec := rs.toArray.map fun r => ⟨r, "ext"⟩
    let some (minRs, pf) := minimizeWithProver recs cl | throw s!"{label}: minimizeWithProver failed"
    ensure (checkProof (minRs.map (·.rule)).toList cl pf) s!"{label}: minimized proof failed checkProof"
    -- Verify deleting any rule invalidates the proof
    for idx in [0:minRs.size] do
      let without := (minRs.eraseIdx! idx).map (·.rule)
      ensure (!checkProof without.toList cl pf) s!"{label}: deleting rule {idx} still passed checkProof"
    certItems := certItems.push {
      id := s!"cert_{label}", kind := .unsat, status := .conflict,
      claim := cl, case_ := { real := false, id := label },
      verdicts := #[{ where_ := "merged", verdict := "proved", scope := "all cases", theorem_ := theoremCheckProof }],
      rules := minRs, proof := some pf }
  -- Also include a fallback item with `proof := none` to verify compatibility with `proved_sound'`
  certItems := certItems.push {
    id := "compat_fallback", kind := .newSub, status := .difference,
    claim := .sub 0 2, case_ := { real := false, id := "compat" },
    verdicts := #[{ where_ := "merged", verdict := "proved", scope := "all cases", theorem_ := theoremProved }],
    rules := #[⟨.sub 0 1, "c"⟩, ⟨.sub 1 2, "c"⟩], proof := none }

  -- 4. Emit Proofs.lean via `kernelSource` and verify with the real Lean kernel
  let src := kernelSource certItems #[]
  ensure ((src.splitOn "checkProof_sound (pf :=").length == extCases.length + 1)
    s!"kernelSource missing expected checkProof_sound calls:\n{src}"
  ensure ((src.splitOn "proved_sound' (by decide +kernel)").length == 2)
    s!"kernelSource missing backward-compatible proved_sound' fallback:\n{src}"
  let outDir := (← workRoot) / "proof-carrying-checker"
  IO.FS.createDirAll outDir
  let proofFile := outDir / "Proofs.lean"
  IO.FS.writeFile proofFile src
  let t0 ← IO.monoMsNow
  let proc ← IO.Process.output { cmd := "lake", args := #["env", "lean", proofFile.toString] }
  let dt := (← IO.monoMsNow) - t0
  ensure (proc.exitCode == 0) s!"Lean kernel check of certificate Proofs.lean failed ({proc.exitCode}): {proc.stdout}{proc.stderr}"
  return s!"{coverageCases.length} rule families proved & checked, {tamperCases.length} tampered proofs rejected, {extCases.length} extended OWL cases beyond judge kernel-verified in {dt} ms"

def testFiniteModelFinder : TestM String := do
  -- 1. Consistency: complex union + comp + func + maxCard + key + trans where `extModel` fails
  let consRules := Tests.complexModelFinderRules
  ensure (consistencyModel consRules).isNone "expected consistencyModel (empty + extModel) to fail on complexModelFinderRules"
  let some mCons := findConsistencyModel consRules | throw "findConsistencyModel failed on complexModelFinderRules"
  ensure (mCons.checkAll consRules) "findConsistencyModel returned a model failing FinModel.checkAll"

  -- 2. Refutation: complex union + comp + func + maxCard + key + trans. The judge once
  -- returned `unknown` here; since MOL-100 it merges the two functional values, finds
  -- class 1 empty and refutes the claim with a checked model too. It must never prove it.
  let refRules : List Rule := [
    .union 0 [1, 2],
    .someVal 1 50 3, .someVal 1 50 4, .disj 3 4, .func 50,
    .comp 6 2, .sub 9 6,
    .someVal 2 51 7, .maxCard 2 51 1, .key 2 51, .trans 51]
  let refClaim : Claim := .sub 0 9
  ensure (!(judge refRules refClaim).isProved)
    "the judge proved a claim a finite model refutes"
  let some mRef := findCountermodel refRules refClaim | throw "findCountermodel failed on complex refutation rules"
  ensure (mRef.checkAll refRules && mRef.violates refClaim) "findCountermodel returned a model failing checkAll/violates"

  -- 3. 5-hop transitive irreflexive chain where extModel's 2-step transCloseStep fails
  let transChainRules : List Rule := [
    .edge 50 1 2, .edge 50 2 3, .edge 50 3 4, .edge 50 4 5, .edge 50 5 6,
    .trans 50, .irrefl 50]
  ensure (consistencyModel transChainRules).isNone "expected extModel to fail 5-hop transClose"
  let some mTrans ← findConsistencyModelIO transChainRules .auto (maxK := 6)
    | throw "findConsistencyModelIO failed on 5-hop trans + irrefl chain"
  ensure (mTrans.checkAll transChainRules) "5-hop trans model failed FinModel.checkAll"

  -- 4. External solver adapter (DIMACS formatting & output parsing for cadical/z3)
  let enc := encodeModelProblem [.sub 0 1, .disj 1 2] (.sub 1 0) 1
  let dimacs := toDimacs enc.cnf
  ensure (dimacs.startsWith s!"p cnf {enc.cnf.numVars} {enc.cnf.clauses.size}") s!"bad DIMACS header: {dimacs}"
  let some satParsed := parseSolverOutput "c comment\ns SATISFIABLE\nv 1 -2 3 0\n" 3
    | throw "parseSolverOutput failed on SAT competition format"
  ensure (satParsed[1]! == true && satParsed[2]! == false && satParsed[3]! == true) "wrong SAT parsed assignment"
  let some z3Parsed := parseSolverOutput "sat\n-1 2 -3\n" 3
    | throw "parseSolverOutput failed on Z3 dimacs format"
  ensure (z3Parsed[1]! == false && z3Parsed[2]! == true && z3Parsed[3]! == false) "wrong Z3 parsed assignment"
  ensure (parseSolverOutput "s UNSATISFIABLE\n" 3).isNone "UNSAT parsed as SAT"
  ensure (parseSolverOutput "unsat\n" 3).isNone "z3 unsat parsed as SAT"

  -- 5. Trust boundary: forged/corrupted models MUST be rejected by verifyConsistentModel / verifyCountermodel
  let badFunc : FinModel := { cls := [(0, .node 0), (1, .node 0)], rel := [(50, .node 0, .node 1), (50, .node 0, .node 2)], inds := [(10, .node 0), (11, .node 0)], units := [], cofin := [6] }
  ensure (verifyConsistentModel consRules badFunc).isNone "trust boundary accepted forged model violating func"
  let badNoViolate : FinModel := { cls := [(0, .node 0), (9, .node 0), (2, .node 0), (6, .node 0)], rel := [], inds := [], units := [], cofin := [6] }
  ensure (verifyCountermodel refRules refClaim badNoViolate).isNone "trust boundary accepted model not violating claim"

  -- 6. Report integration: `buildConsistencyFor` + `kernelSource` -> real Lean kernel (`witness_consistent` + `refuted_sound'`)
  let cp := buildConsistencyFor "complex_owl" "ontology" "complex_owl" consRules.toArray
  ensure (cp.components.size == 1 && cp.components[0]!.model.isSome && !cp.components[0]!.leanName.isEmpty)
    "buildConsistencyFor did not find/schedule consistency model via ModelFinder"
  let refItem : Item := {
    id := "mf_ref_complex", kind := .newSub, status := .difference,
    claim := refClaim, case_ := { real := false, id := "mf_ref" },
    verdicts := #[
      { where_ := "merged", verdict := "undecided", scope := "all cases", theorem_ := "" },
      { where_ := "complex_owl", verdict := "refuted", scope := "rules near these terms",
        theorem_ := theoremRefuted, rules := refRules.toArray, model := some mRef }],
    rules := refRules.toArray.map fun r => ⟨r, "complex_owl"⟩ }
  let src := kernelSource #[refItem] #[cp]
  ensure ((src.splitOn "witness_consistent (m :=").length == 2) s!"kernelSource missing witness_consistent:\n{src}"
  ensure ((src.splitOn "refuted_sound' (by decide +kernel)").length == 2) s!"kernelSource missing refuted_sound':\n{src}"
  let outDir := (← workRoot) / "model-finder-kernel"
  IO.FS.createDirAll outDir
  let proofFile := outDir / "Proofs.lean"
  IO.FS.writeFile proofFile src
  let t0 ← IO.monoMsNow
  let proc ← IO.Process.output { cmd := "lake", args := #["env", "lean", proofFile.toString] }
  let dt := (← IO.monoMsNow) - t0
  ensure (proc.exitCode == 0) s!"Lean kernel check of ModelFinder Proofs.lean failed ({proc.exitCode}): {proc.stdout}{proc.stderr}"
  return s!"consistency + refutation + 5-hop trans models found where extModel failed, trust boundary enforced, Proofs.lean kernel-verified in {dt} ms"

def testInfiniteModelPatterns : TestM String := do
  -- 1. Irreflexive + transitive existential cycle (consistency: class 0 inhabited via isA)
  let infCycleRules : List Rule := [
    .isA 10 0, .someVal 0 50 1, .someVal 1 50 0, .irrefl 50, .trans 50]
  ensure (findConsistencyModel infCycleRules (maxK := 4)).isNone "infinite cycle unexpectedly got a finite model"
  let some pat1 := detectInfiniteModelPattern infCycleRules .incons
    | throw "detectInfiniteModelPattern missed irrefl_trans_cycle"
  ensure (pat1.kind == "irrefl_trans_cycle") s!"expected irrefl_trans_cycle, got {pat1.kind}"

  -- 2. Same cycle WITHOUT isA: consistent (empty model) for .incons, infinite-only for Claim.empty 0
  let uninhCycleRules : List Rule := [.someVal 0 50 0, .irrefl 50, .trans 50]
  ensure (detectInfiniteModelPattern uninhCycleRules .incons).isNone
    "false positive: uninhabited cycle has empty finite model"
  ensure (findConsistencyModel uninhCycleRules).isSome "uninhabited cycle should accept empty model"
  let some pat2 := detectInfiniteModelPattern uninhCycleRules (.empty 0)
    | throw "detectInfiniteModelPattern missed irrefl_trans_cycle for Claim.empty 0"
  ensure (pat2.kind == "irrefl_trans_cycle") s!"expected irrefl_trans_cycle, got {pat2.kind}"

  -- 3. Injective map into a proper subset (Dedekind-infinite via key + someVal + sub + isA + notA)
  let dedekindRules : List Rule := [
    .isA 10 0, .notA 10 1, .sub 1 0, .someVal 0 50 1, .key 0 50]
  ensure (findConsistencyModel dedekindRules (maxK := 4)).isNone "Dedekind-infinite rules unexpectedly got a finite model"
  let some pat3 := detectInfiniteModelPattern dedekindRules .incons
    | throw "detectInfiniteModelPattern missed injective_proper_subset"
  ensure (pat3.kind == "injective_proper_subset") s!"expected injective_proper_subset, got {pat3.kind}"

  -- 4. Report integration: JSON and Markdown (Korean & English) distinguish infinite-model-only from plain unknown
  let cp := buildConsistencyFor "inf_onto" "ontology" "inf_onto" infCycleRules.toArray
  ensure (cp.components.size == 1 && cp.components[0]!.model.isNone && cp.components[0]!.infiniteModelPattern.isSome)
    "buildConsistencyFor did not attach infiniteModelPattern"
  let infItem : Item := {
    id := "inf_item", kind := .unsat, status := .unconfirmed,
    claim := .empty 0, case_ := { real := false, id := "inf_case" },
    verdicts := #[{ where_ := "inf_onto", verdict := "undecided", scope := "rules near these terms",
                    theorem_ := "", rules := uninhCycleRules.toArray, infiniteModelPattern := some pat2 }],
    rules := uninhCycleRules.toArray.map fun r => ⟨r, "inf_onto"⟩ }
  let runKo : Run := { a := default, items := #[infItem], lang := .ko, consistency := #[cp] }
  let runEn : Run := { a := default, items := #[infItem], lang := .en, consistency := #[cp] }
  let mdKo := runKo.markdown
  let mdEn := runEn.markdown
  ensure ((mdKo.splitOn "무한 모델만 허용하는 규칙 패턴 감지").length > 2)
    s!"Korean markdown missing infinite-model-only guidance:\n{mdKo}"
  ensure ((mdEn.splitOn "infinite-model-only rule pattern detected").length > 2)
    s!"English markdown missing infinite-model-only guidance:\n{mdEn}"
  let jKo := runKo.json.compress
  ensure ((jKo.splitOn "\"infinite_model_only\":true").length > 1) s!"JSON missing infinite_model_only:\n{jKo}"
  ensure ((jKo.splitOn "\"infinite_model_pattern\":\"irrefl_trans_cycle\"").length > 1)
    s!"JSON missing infinite_model_pattern:\n{jKo}"
  return "irrefl+trans cycle (consistency & refutation), Dedekind-infinite key pattern, and KO/EN report guidance verified"

/-! ## MOL-56 Expansion regression tests -/

def testExpansionQuestions : TestM String := do
  let aNt := ntFile [owlClass (A "Customer"), owlClass (A "VipCustomer"), owlClass (A "Order"),
    subOf (A "VipCustomer") (A "Customer"), objProp (A "places"), domOf (A "places") (A "Customer"), rngOf (A "places") (A "Order")]
  let bNt := ntFile [owlClass (B "Client"), owlClass (B "Purchase"),
    objProp (B "buys"), domOf (B "buys") (B "Client"), rngOf (B "buys") (B "Purchase")]
  let casesA := "{\"cases\":[{\"type\":\"Customer\",\"key\":\"c1\"},{\"type\":\"VipCustomer\",\"key\":\"c2\"},{\"type\":\"Order\",\"key\":\"o1\"}]}"
  let casesB := "{\"cases\":[{\"type\":\"Client\",\"key\":\"c1\"},{\"type\":\"Client\",\"key\":\"c2\"},{\"type\":\"Purchase\",\"key\":\"o1\"}]}"
  let decs := "{\"mappings\":[{\"from\":\"a:Customer\",\"to\":\"b:Client\",\"relation\":\"same\"},{\"from\":\"a:VipCustomer\",\"to\":\"b:Client\",\"relation\":\"narrower\"},{\"from\":\"a:Order\",\"to\":\"b:Purchase\",\"relation\":\"same\"},{\"from\":\"a:places\",\"to\":\"b:buys\",\"relation\":\"same\"}]}"
  let dir ← mkWs "exp-questions" [
    ("ontologies/a/o.nt", aNt), ("ontologies/a/cases.json", casesA),
    ("ontologies/b/o.nt", bNt), ("ontologies/b/cases.json", casesB),
    ("decisions/d.json", decs)]
  let ws ← loadWorkspace dir
  let a ← analyze ws
  let spec := Json.mkObj [("queries", Json.arr #[
    Json.mkObj [("id", "q_full"), ("source_ontology", "a"), ("target_ontology", "b"), ("aggregation", "count"), ("completeness", "complete"),
      ("query", Json.mkObj [("kind", "class"), ("class", "a:Customer")])],
    Json.mkObj [("id", "q_partial_upper"), ("source_ontology", "a"), ("target_ontology", "b"), ("aggregation", "count"), ("completeness", "complete"),
      ("query", Json.mkObj [("kind", "class"), ("class", "a:VipCustomer")])],
    Json.mkObj [("id", "q_withheld_unknown"), ("source_ontology", "a"), ("target_ontology", "b"), ("aggregation", "exists"), ("completeness", "unknown"),
      ("query", Json.mkObj [("kind", "rel"), ("property", "a:places"), ("target", Json.mkObj [("kind", "class"), ("class", "a:Order")])])],
    Json.mkObj [("id", "q_hop_exact"), ("source_ontology", "a"), ("target_ontology", "b"), ("aggregation", "select"), ("completeness", "complete"),
      ("query", Json.mkObj [("kind", "hop"), ("properties", Json.arr #["a:places"]), ("target", Json.mkObj [("kind", "class"), ("class", "a:Order")])])]
  ])]
  let .ok res := runQuerySuite a spec | throw "runQuerySuite failed"
  ensure ((res.getObjValAs? Nat "full").toOption == some 2) s!"expected 2 full, got {res.compress}"
  ensure ((res.getObjValAs? Nat "partial").toOption == some 1) s!"expected 1 partial, got {res.compress}"
  ensure ((res.getObjValAs? Nat "withheld").toOption == some 1) s!"expected 1 withheld, got {res.compress}"
  return "2 full, 1 partial (upper_bound), 1 withheld (unknown completeness)"

def testExpansionEvidence : TestM String := do
  let aNt := ntFile [owlClass (A "Party"), owlClass (A "Buyer"), owlClass (A "Seller"),
    subOf (A "Buyer") (A "Party"), subOf (A "Seller") (A "Party"), disjWith (A "Buyer") (A "Seller")]
  let bNt := ntFile [owlClass (B "Actor"), owlClass (B "Purchaser"), owlClass (B "Vendor"),
    subOf (B "Purchaser") (B "Actor"), subOf (B "Vendor") (B "Actor"), disjWith (B "Purchaser") (B "Vendor")]
  let maps := "{\"mappings\":[{\"from\":\"a:Buyer\",\"to\":\"b:Purchaser\",\"relation\":\"same\",\"confidence\":0.5,\"by\":\"ai\"},{\"from\":\"a:Buyer\",\"to\":\"b:Vendor\",\"relation\":\"same\",\"confidence\":0.5,\"by\":\"ai\"}]}"
  let dir ← mkWs "exp-evidence" [("ontologies/a/o.nt", aNt), ("ontologies/b/o.nt", bNt), ("mappings/m.json", maps)]
  let ws ← loadWorkspace dir
  let a ← analyze ws
  let aom := Json.mkObj [("records", Json.arr #[
    Json.mkObj [("entity_key", "k1"), ("concept", "a:Buyer"), ("polarity", "positive"), ("source", "crm.pdf"), ("quote", "Acme is a buyer")],
    Json.mkObj [("entity_key", "k2"), ("concept", "a:Seller"), ("polarity", "absent"), ("source", "crm.pdf"), ("quote", "not listed")],
    Json.mkObj [("entity_key", "k3"), ("concept", "a:Buyer"), ("polarity", "positive")]
  ])]
  let rep := runEvidenceReport a (some aom)
  let sum := rep.getObjValD "aom_evidence_summary"
  ensure ((rep.getObjValAs? Nat "discriminators_count").toOption.getD 0 ≥ 1) "expected ranked discriminators"
  ensure ((sum.getObjValAs? Nat "verified").toOption == some 1) s!"expected 1 verified: {sum.compress}"
  ensure ((sum.getObjValAs? Nat "absent_not_negated").toOption == some 1) s!"expected 1 absent_not_negated: {sum.compress}"
  ensure ((sum.getObjValAs? Nat "rejected_unsourced").toOption == some 1) s!"expected 1 rejected_unsourced: {sum.compress}"
  return "ranked discriminators + 1 verified, 1 absent_not_negated, 1 rejected_unsourced"

def testExpansionIncremental : TestM String := do
  let aNt1 := ntFile [owlClass (A "Person"), owlClass (A "Staff"), subOf (A "Staff") (A "Person")]
  let aNt2 := ntFile [owlClass (A "Person"), owlClass (A "Staff"), owlClass (A "Intern"), subOf (A "Staff") (A "Person"), subOf (A "Intern") (A "Person")]
  let bNt := ntFile [owlClass (B "Human"), owlClass (B "Worker"), subOf (B "Worker") (B "Human")]
  let cNt := ntFile [owlClass (C "Item"), owlClass (C "Book"), subOf (C "Book") (C "Item")]
  let decs := "{\"mappings\":[{\"from\":\"a:Person\",\"to\":\"b:Human\",\"relation\":\"same\"}]}"
  let d1 ← mkWs "exp-inc-1" [("ontologies/a/o.nt", aNt1), ("ontologies/b/o.nt", bNt), ("ontologies/c/o.nt", cNt), ("decisions/d.json", decs)]
  let d2 ← mkWs "exp-inc-2" [("ontologies/a/o.nt", aNt2), ("ontologies/b/o.nt", bNt), ("ontologies/c/o.nt", cNt), ("decisions/d.json", decs)]
  let ws1 ← loadWorkspace d1
  let a1 ← analyze ws1
  let r1 : Run := { a := a1, items := buildItems a1, lang := .en, consistency := buildConsistencyProofs a1 }
  let ev1 := r1.evidenceJson.setObjVal! "ontology_rules" (ontologyRulesJson a1.ctx)
  let ws2 ← loadWorkspace d2
  let a2 ← analyze ws2
  let r2 : Run := { a := a2, items := buildItems a2, lang := .en, consistency := buildConsistencyProofs a2 }
  let qs := Json.mkObj [("queries", Json.arr #[
    Json.mkObj [("id", "q_ab"), ("source_ontology", "a"), ("target_ontology", "b"), ("query", Json.mkObj [("kind", "class"), ("class", "a:Person")])],
    Json.mkObj [("id", "q_c"), ("source_ontology", "c"), ("target_ontology", "b"), ("query", Json.mkObj [("kind", "class"), ("class", "c:Book")])]
  ])]
  let imp := computeImpact r2 r1.json (some ev1) (some qs) 1
  ensure (imp.changedOntologies == #["a"]) s!"expected changedOntologies=[a], got {imp.changedOntologies}"
  ensure (imp.affectedQueries.contains "q_ab") s!"expected q_ab affected: {imp.affectedQueries}"
  ensure (imp.unchangedQueries.contains "q_c") s!"expected q_c unchanged: {imp.unchangedQueries}"
  ensure (imp.affectedReports.contains "ontologies/a.md") s!"expected ontologies/a.md affected"
  ensure (imp.unchangedReports.contains "ontologies/c.md") s!"expected ontologies/c.md unchanged"
  return s!"changed={imp.changedOntologies}, affected_queries={imp.affectedQueries}, unchanged_reports={imp.unchangedReports}"

def testExpansionConcepts : TestM String := do
  let aNt := ntFile [owlClass (A "Staff"), owlClass (A "Contractor"), disjWith (A "Staff") (A "Contractor")]
  let bNt := ntFile [owlClass (B "Worker")]
  let decs := "{\"mappings\":[{\"from\":\"a:Staff\",\"to\":\"b:Worker\",\"relation\":\"narrower\"}]}"
  let dir ← mkWs "exp-concepts" [("ontologies/a/o.nt", aNt), ("ontologies/b/o.nt", bNt), ("decisions/d.json", decs)]
  let ws ← loadWorkspace dir
  let a ← analyze ws
  let rep := runConceptsReport a
  ensure ((rep.getObjValAs? Nat "synthesized_count").toOption.getD 0 ≥ 1) "expected synthesized shared concept"
  ensure ((rep.getObjValAs? Bool "all_subsumptions_verified").toOption == some true) "subsumption must be verified"
  ensure ((rep.getObjValAs? Nat "total_new_rules_introduced").toOption == some 0) "0 new rules allowed"
  let oa := rep.getObjValD "ontology_anything_schema"
  ensure ((jArr oa "entity_types").size ≥ 2) "expected OA schema entity_types"
  return s!"synthesized {(rep.getObjValAs? Nat "synthesized_count").toOption.getD 0} shared concept(s), 0 new rules, OA schema exported"

def rehashCert (j : Json) : Json :=
  j.setObjVal! "certificate_hash" (Json.str (computeCertHash j))

def testSha256Vectors : TestM String := do
  ensure (sha256Hex "" == "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855")
    s!"empty string digest {sha256Hex ""}"
  ensure (sha256Hex "abc" == "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad")
    s!"abc digest {sha256Hex "abc"}"
  let long := "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"
  ensure (long.toUTF8.size ≥ 56) s!"vector is {long.toUTF8.size} bytes"
  ensure (sha256Hex long == "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1")
    s!"56-byte digest {sha256Hex long}"
  match scanJsonNumberSpellings "{\"n\":1.1,\"e\":1e2,\"z\":-3}" with
  | .ok _ => throw "decimal and exponent spellings were accepted"
  | .error _ => pure ()
  match scanJsonNumberSpellings "{\"n\":11}" with
  | .ok _ => pure ()
  | .error e => throw s!"integer spelling rejected: {e}"
  return "SHA-256 test vectors match; non-integer spellings are rejected"

def testCertificateForgeries : TestM String := do
  let sch := fcSchema
    [("Employee", [("name", "string"), ("title", "string")]),
     ("Team", [("name", "string")])]
    [("WORKS_FOR", "Employee", "Team", "many_to_one")]
  let pgA := (Json.mkObj [
    ("schema", sch),
    ("entities", Json.arr #[
      fcEnt "e1" "Employee" [("name", "Alex"), ("title", "CTO")] "Alex is CTO",
      fcEnt "t1" "Team" [("name", "Core")] "Core"]),
    ("relations", Json.arr #[fcRel "r1" "WORKS_FOR" "e1" "t1" "Alex works for Core"])]).compress
  let pgB := (Json.mkObj [
    ("schema", sch),
    ("entities", Json.arr #[
      fcEnt "e1" "Employee" [("name", "Alex"), ("title", "VP")] "Alex is VP",
      fcEnt "t1" "Team" [("name", "AI")] "AI"]),
    ("relations", Json.arr #[fcRel "r1" "WORKS_FOR" "e1" "t1" "Alex works for AI"])]).compress
  let dir ← mkWs "cert-forge" [("ontologies/a/pg.json", pgA), ("ontologies/b/pg.json", pgB)]
  let ws ← loadWorkspace dir
  let c1 ← issueCertificate ws
  let c2 ← issueCertificate ws
  ensure (canonicalJson c1 == canonicalJson c2) "the same workspace built two different certificates"
  let ok ← verifyCertificate c1 (some ws)
  ensure ok.valid s!"honest certificate rejected: {ok.errors}"
  ensure ok.sourceChecked "workspace rebuild was not recorded"
  let fcs := jArr c1 "fact_conflicts"
  ensure (fcs.size ≥ 1) s!"expected a fact conflict, got {fcs.size}"
  ensure ((jArr c1 "consistency").size ≥ 1) "expected a consistency witness"
  let fc0 := fcs[0]!
  ensure ((fc0.getObjVal? "proof").isOk && (fc0.getObjVal? "rules").isOk && (fc0.getObjVal? "claim").isOk)
    "fact conflict is missing claim, rules, or proof"
  let pf ← proofFromJson (fc0.getObjValD "proof")
  let claim ← claimFromJson (fc0.getObjValD "claim")
  let mut rules : List Rule := []
  for rj in jArr fc0 "rules" do
    rules := rules ++ [← ruleFromJson rj]
  ensure (checkProof rules claim pf) "fact-conflict proof does not check"
  ensure (acceptCertEntry rules claim (some pf) 0) "acceptCertEntry rejected a checked proof"
  let bare ← verifyCertificate c1 none
  ensure (bare.valid && !bare.sourceChecked) s!"proof-only check failed: {bare.errors}"
  let fake := Json.mkObj [
    ("item_id", Json.str "forged"),
    ("verdict", Json.str "proved"),
    ("claim", Json.mkObj [("kind", Json.str "empty"), ("args", Json.arr #[Json.num 0])]),
    ("rules", Json.arr #[
      Json.mkObj [("kind", Json.str "sub"), ("args", Json.arr #[Json.num 0, Json.num 1])],
      Json.mkObj [("kind", Json.str "disj"), ("args", Json.arr #[Json.num 0, Json.num 1])]]),
    ("level", Json.str "execution check"),
    ("proof", Json.null),
    ("proof_depth", Json.num 1)]
  let reject (name : String) (j : Json) : TestM Unit := do
    let res ← verifyCertificate (rehashCert j) (some ws)
    ensure (!res.valid) s!"accepted: {name}: {res.errors}"
  reject "invented proof" (c1.setObjVal! "proofs" (Json.arr ((jArr c1 "proofs").push fake)))
  reject "unknown verdict" (c1.setObjVal! "proofs" (Json.arr ((jArr c1 "proofs").push (fake.setObjVal! "verdict" (Json.str "certain")))))
  let aNt := ntFile [owlClass (A "C"), owlClass (A "D"), subOf (A "C") (A "D"), disjWith (A "C") (A "D")]
  let dirP ← mkWs "cert-forge-proof" [("ontologies/a/o.nt", aNt)]
  let wsP ← loadWorkspace dirP
  let cp ← issueCertificate wsP
  ensure ((jArr cp "proofs").size ≥ 1) s!"expected a proved contradiction, got {(jArr cp "proofs").size} proofs"
  let gone ← verifyCertificate (rehashCert (cp.setObjVal! "proofs" (Json.arr #[]))) (some wsP)
  ensure (!gone.valid) s!"accepted: proofs removed: {gone.errors}"
  reject "fact conflict removed" (c1.setObjVal! "fact_conflicts" (Json.arr (fcs.extract 0 (fcs.size - 1))))
  reject "fact conflict without rules" (c1.setObjVal! "fact_conflicts"
    (Json.arr (fcs.set! 0 (fc0.setObjVal! "rules" (Json.arr #[])))))
  reject "fact conflict without proof" (c1.setObjVal! "fact_conflicts"
    (Json.arr (fcs.set! 0 (jsonErase fc0 "proof"))))
  let cons := jArr c1 "consistency"
  reject "consistency witness removed" (c1.setObjVal! "consistency" (Json.arr (cons.extract 0 (cons.size - 1))))
  let decClaim := Json.mkObj [("kind", Json.str "empty"), ("args", Json.arr #[Json.num (Lean.JsonNumber.mk 11 1)])]
  let decProof := fake.setObjVal! "claim" decClaim
  let decRes ← verifyCertificate (rehashCert (c1.setObjVal! "proofs" (Json.arr #[decProof]))) (some ws)
  ensure (!decRes.valid) s!"decimal claim id accepted: {decRes.errors}"
  let tamperedModel := cons[0]!.setObjVal! "components" (Json.arr #[])
  reject "consistency witness emptied" (c1.setObjVal! "consistency" (Json.arr (cons.set! 0 tamperedModel)))
  -- MOL-77 counterexamples: fields the rebuilt certificate does not have, even with a recomputed hash
  reject "extra_toplevel" ((c1.setObjVal! "approved_by" (Json.str "auditor")).setObjVal! "extra_proofs" (Json.arr #[fake]))
  reject "toplevel_valid_flag" ((c1.setObjVal! "valid" (Json.bool true)).setObjVal! "source_checked" (Json.bool true))
  let ontos := jArr c1 "ontologies"
  reject "nested_level_in_ontology" (c1.setObjVal! "ontologies"
    (Json.arr (ontos.set! 0 (ontos[0]!.setObjVal! "level" (Json.str "verified-by-human")))))
  let maps := jArr c1 "mappings"
  if h : 0 < maps.size then
    reject "nested_level_in_mapping" (c1.setObjVal! "mappings"
      (Json.arr (maps.set 0 (maps[0].setObjVal! "level" (Json.str "verified-by-human")))))
  -- MOL-134: the minimality models are rechecked; a changed model or an added rule is refused,
  -- with the workspace and without it (adding a rule keeps the proof valid, so only
  -- the minimality check can see it)
  let pps0 := jArr cp "proofs"
  let some mi := pps0.findIdx? (fun pj => (jStr pj "minimality").getD "" == "proved") | throw "no proof entry with minimality proved"
  let pj := pps0[mi]!
  let models := jArr pj "minimality_models"
  ensure (models.size == (jArr pj "rules").size && models.size ≥ 2) s!"expected one model per rule, got {models.size}"
  let rejectBoth (name : String) (pj' : Json) : TestM Unit := do
    let forged := rehashCert (cp.setObjVal! "proofs" (Json.arr (pps0.set! mi pj')))
    let res ← verifyCertificate forged (some wsP)
    ensure (!res.valid) s!"accepted: {name}: {res.errors}"
    let bareRes ← verifyCertificate forged none
    ensure (!bareRes.valid && bareRes.errors.any (·.contains "minimality")) s!"accepted without workspace: {name}: {bareRes.errors}"
  rejectBoth "minimality model swapped" (pj.setObjVal! "minimality_models" (Json.arr (models.set! 0 models[1]!)))
  rejectBoth "minimality model emptied" (pj.setObjVal! "minimality_models"
    (Json.arr (models.set! 0 (({ cls := [], rel := [], inds := [], units := [] } : FinModel).toJson))))
  let extraRule := Json.mkObj [("kind", Json.str "sub"), ("args", Json.arr #[Json.num 0, Json.num 0])]
  rejectBoth "rule added to a minimal set" ((pj.setObjVal! "rules" (Json.arr ((jArr pj "rules").push extraRule))).setObjVal!
    "minimality_models" (Json.arr (models.push models[0]!)))
  rejectBoth "minimality claimed for an undecided entry" (pj.setObjVal! "verdict" (Json.str "undecided"))
  rejectBoth "minimality spelled wrong" (pj.setObjVal! "minimality" (Json.str "minimal"))
  -- only `proofs[].level` may differ: it says whether the Lean kernel ran
  let pps := jArr cp "proofs"
  let relevel ← verifyCertificate (rehashCert (cp.setObjVal! "proofs"
    (Json.arr (pps.set! 0 (pps[0]!.setObjVal! "level" (Json.str "execution check")))))) (some wsP)
  ensure relevel.valid s!"a changed proofs[].level was rejected: {relevel.errors}"
  return s!"stable body; {fcs.size} fact conflicts, {cons.size} witnesses and {models.size} minimality models rechecked; forgeries rejected"

def testExpansionCertificates : TestM String := do
  let aNt := ntFile [owlClass (A "Person"), owlClass (A "Staff"), subOf (A "Staff") (A "Person")]
  let dir ← mkWs "exp-cert" [
    ("ontologies/a/o.nt", aNt),
    ("ontologies/a/ontology.json", "{\"title\":\"A\",\"version\":\"1.0\"}")]
  let ws ← loadWorkspace dir
  let cert ← issueCertificate ws
  let okRes ← verifyCertificate cert (some ws)
  ensure okRes.valid s!"valid cert rejected: {okRes.errors}"
  -- Tamper with certificate hash
  let tampered := cert.setObjVal! "tool_version" (Json.str "9.9.9-tampered")
  let badRes ← verifyCertificate tampered (some ws)
  ensure (!badRes.valid) "tampered cert was not rejected"
  -- Version mismatch against modified workspace
  let dir2 ← mkWs "exp-cert-v2" [
    ("ontologies/a/o.nt", aNt),
    ("ontologies/a/ontology.json", "{\"title\":\"A\",\"version\":\"2.0\"}")]
  let ws2 ← loadWorkspace dir2
  let verRes ← verifyCertificate cert (some ws2)
  ensure (!verRes.valid) "version mismatch was not rejected"
  return "valid cert accepted; tampered cert and version mismatch both rejected"

def testExpansionContext : TestM String := do
  let aNt := ntFile [owlClass (A "Revenue")]
  let bNt := ntFile [owlClass (B "Revenue")]
  let decs := "{\"mappings\":[{\"from\":\"a:Revenue\",\"to\":\"b:Revenue\",\"relation\":\"same\"}]}"
  let dir ← mkWs "exp-context" [
    ("ontologies/a/o.nt", aNt),
    ("ontologies/a/ontology.json", "{\"scope\":{\"time_from\":\"2024-01-01\",\"time_until\":\"2024-12-31\",\"org\":\"US-GAAP\",\"project\":\"erp\",\"perspective\":\"accounting\",\"source\":\"ledger\",\"completeness\":\"complete\",\"unit\":\"USD\"}}"),
    ("ontologies/b/o.nt", bNt),
    ("ontologies/b/ontology.json", "{\"scope\":{\"time_from\":\"2025-01-01\",\"time_until\":\"2025-12-31\",\"org\":\"IFRS\",\"project\":\"erp\",\"perspective\":\"engineering\",\"source\":\"telemetry\",\"completeness\":\"partial\",\"unit\":\"EUR\"}}"),
    ("decisions/d.json", decs)]
  let ws ← loadWorkspace dir
  let a ← analyze ws
  let rep ← runContextCheck dir a
  ensure ((rep.getObjValAs? Nat "blocked_unjustified").toOption == some 1) s!"expected 1 blocked propagation: {rep.compress}"
  return "unjustified cross-scope propagation blocked across mismatched time/org/perspective/source/completeness/unit"

def testExpansionGraphqlFormat : TestM String := do
  let gql := "scalar DateTime\ninterface Agent { id: ID! }\ntype Customer implements Agent { id: ID!, email: String! }\ntype Order { id: ID!, buyer: Customer! }\ninput OrderFilter { minTotal: Int }\n"
  let dir ← mkWs "exp-graphql" [("ontologies/gql/schema.graphql", gql)]
  let ws ← loadWorkspace dir
  let some o := ws.ontos[0]? | throw "GraphQL ontology not loaded"
  ensure (o.style == "graphql_sdl") s!"expected graphql_sdl, got {o.style}"
  ensure (o.rules.size ≥ 6) s!"expected ≥6 rules, got {o.rules.size}"
  ensure (o.unread.size ≥ 2) s!"expected unsupported scalar & input in unread, got {o.unread}"
  return s!"GraphQL SDL read: {o.terms.size} terms, {o.rules.size} rules, {o.unread.size} unread"

/-! ## MOL-58 Trust-defect regression tests -/

/-- Symmetric weakening ambiguity must never fabricate a `broader`/`narrower` direction
and must give the same direction-neutral verdict regardless of ontology order;
asymmetric weakening (only one direction triggers a new rule) must still select the
unique sound direction. -/
def testWeakeningDirectionNoFabrication : TestM String := do
  -- 1. Symmetric weakening ambiguity:
  --    `a:X ⊑ ∃a:p.a:X`, `∃b:q.b:Y ⊑ b:B`, trusted `a:p same b:q`, candidate `a:X same b:Y`.
  --    `same` derives new rule `b:Y ⊑ b:B`, while BOTH `broader` and `narrower` pass with 0 new rules.
  let ttlWithSome (ns : String) := String.intercalate "\n" [
    "@prefix owl: <http://www.w3.org/2002/07/owl#> .",
    "@prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> .",
    s!"@prefix : <http://ex.test/{ns}#> .",
    ":p a owl:ObjectProperty .",
    ":X a owl:Class ; rdfs:subClassOf [ a owl:Restriction ; owl:onProperty :p ; owl:someValuesFrom :X ] ."
  ] ++ "\n"
  let ttlWithRev (ns : String) := String.intercalate "\n" [
    "@prefix owl: <http://www.w3.org/2002/07/owl#> .",
    "@prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> .",
    s!"@prefix : <http://ex.test/{ns}#> .",
    ":q a owl:ObjectProperty .",
    ":Y a owl:Class .",
    ":B a owl:Class ; owl:equivalentClass [ a owl:Restriction ; owl:onProperty :q ; owl:someValuesFrom :Y ] ."
  ] ++ "\n"
  let decFwd := "{\"mappings\":[{\"from\":\"a:p\",\"to\":\"b:q\",\"relation\":\"same\"}]}"
  let mapFwd := "{\"mappings\":[{\"from\":\"a:X\",\"to\":\"b:Y\",\"relation\":\"same\",\"confidence\":0.9,\"by\":\"ai\"}]}"
  let dFwd ← mkWs "mol58-weak-sym-fwd" [
    ("ontologies/a/a.ttl", ttlWithSome "a"),
    ("ontologies/b/b.ttl", ttlWithRev "b"),
    ("decisions/d.json", decFwd),
    ("mappings/m.json", mapFwd)]
  let oFwd ← check dFwd
  let rFwd := row? oFwd "a:X" "b:Y"
  let relFwd := rFwd.bind (jStr · "relation")
  let residFwd := (rFwd.bind (jBool · "residual")).getD false
  ensure (relFwd != some "broader" && relFwd != some "narrower")
    s!"fabricated direction in forward order: {rFwd.map (·.compress)}"
  ensure (relFwd == some "overlaps" || residFwd)
    s!"expected overlaps or residual in forward order: {rFwd.map (·.compress)}"
  -- Reverse ontology order: `a` holds the reverse restriction, `b` holds the existential
  let decRev := "{\"mappings\":[{\"from\":\"a:q\",\"to\":\"b:p\",\"relation\":\"same\"}]}"
  let mapRev := "{\"mappings\":[{\"from\":\"a:Y\",\"to\":\"b:X\",\"relation\":\"same\",\"confidence\":0.9,\"by\":\"ai\"}]}"
  let dRev ← mkWs "mol58-weak-sym-rev" [
    ("ontologies/a/a.ttl", ttlWithRev "a"),
    ("ontologies/b/b.ttl", ttlWithSome "b"),
    ("decisions/d.json", decRev),
    ("mappings/m.json", mapRev)]
  let oRev ← check dRev
  let rRev := row? oRev "a:Y" "b:X"
  let relRev := rRev.bind (jStr · "relation")
  let residRev := (rRev.bind (jBool · "residual")).getD false
  ensure (relRev != some "broader" && relRev != some "narrower")
    s!"fabricated direction in reversed order: {rRev.map (·.compress)}"
  ensure (relFwd == relRev && residFwd == residRev)
    s!"order-dependent weakening verdict: fwd={rFwd.map (·.compress)} rev={rRev.map (·.compress)}"

  -- 2. Asymmetric weakening: `a:X ⊑ a:P`, trusted `a:P same b:Q`, candidate `a:X same b:Y`.
  --    `broader` (`b:Y ⊑ a:X`) introduces `b:Y ⊑ b:Q`, while `narrower` (`a:X ⊑ b:Y`) is clean.
  let asymA := ntFile [owlClass (A "P"), owlClass (A "X"), subOf (A "X") (A "P")]
  let asymB := ntFile [owlClass (B "Q"), owlClass (B "Y")]
  let asymDec := "{\"mappings\":[{\"from\":\"a:P\",\"to\":\"b:Q\",\"relation\":\"same\"}]}"
  let asymMap := "{\"mappings\":[{\"from\":\"a:X\",\"to\":\"b:Y\",\"relation\":\"same\",\"confidence\":0.9,\"by\":\"ai\"}]}"
  let dAsym ← mkWs "mol58-weak-asym" [
    ("ontologies/a/a.nt", asymA),
    ("ontologies/b/b.nt", asymB),
    ("decisions/d.json", asymDec),
    ("mappings/m.json", asymMap)]
  let oAsym ← check dAsym
  let rAsym := row? oAsym "a:X" "b:Y"
  ensure (rAsym.bind (jStr · "relation") == some "narrower")
    s!"asymmetric weakening should choose narrower: {rAsym.map (·.compress)}"
  ensure (rAsym.bind (jStr · "reason") == some "weakened_new_rule")
    s!"expected reason=weakened_new_rule: {rAsym.map (·.compress)}"
  return s!"symmetric weakening chose {relFwd.getD "residual"} identically in both orders; asymmetric weakening chose narrower"

/-- MOL-78: 'same' proposals are weakened by the fewest mappings that remove every
new rule, not by the order they come in. `a` says Event and Org never overlap, `b`
does not; Org = Org' with Event = Event' (or any of its three subclasses) makes that
new rule in `b`. The shared Org mapping alone is weakened, even though it has the
highest confidence, and the verdicts are the same whichever order the proposals come in. -/
def testMinimalWeakening : TestM String := do
  let subs := ["Conference", "Workshop", "Tutorial"]
  let ontA := ntFile ([owlClass (A "Event"), owlClass (A "Org"), disjWith (A "Event") (A "Org")] ++
    subs.flatMap fun x => [owlClass (A x), subOf (A x) (A "Event")])
  let ontB := ntFile ([owlClass (B "Event"), owlClass (B "Org")] ++
    subs.flatMap fun x => [owlClass (B x), subOf (B x) (B "Event")])
  let prop (x : String) (conf : String) : String :=
    s!"\{\"from\":\"a:{x}\",\"to\":\"b:{x}\",\"relation\":\"same\",\"confidence\":{conf},\"by\":\"ai\"}"
  let props (xs : List (String × String)) : String :=
    "{\"mappings\":[" ++ ",".intercalate (xs.map fun (x, c) => prop x c) ++ "]}"
  let list := [("Org", "0.95"), ("Event", "0.9")] ++ subs.map (·, "0.9")
  let run (name : String) (xs : List (String × String)) : TestM Out := do
    let d ← mkWs name [("ontologies/a/a.nt", ontA), ("ontologies/b/b.nt", ontB), ("mappings/m.json", props xs)]
    check d
  let fwd ← run "mol78-minimal-weakening-fwd" list
  let rev ← run "mol78-minimal-weakening-rev" list.reverse
  -- (a) only the shared mapping is weakened
  let relOf (o : Out) (x : String) : Option String := (row? o s!"a:{x}" s!"b:{x}").bind (jStr · "relation")
  let reasonOf (o : Out) (x : String) : Option String := (row? o s!"a:{x}" s!"b:{x}").bind (jStr · "reason")
  ensure (relOf fwd "Org" != some "same" && reasonOf fwd "Org" == some "weakened_new_rule")
    s!"the shared Org mapping should be weakened: {(row? fwd "a:Org" "b:Org").map (·.compress)}"
  for x in "Event" :: subs do
    ensure (relOf fwd x == some "same") s!"{x} should stay 'same': {(row? fwd s!"a:{x}" s!"b:{x}").map (·.compress)}"
  let newAfter := (fwd.json.getObjValD "summary" |>.getObjValAs? Nat "new_rules_after_selection").toOption
  ensure (newAfter == some 0) s!"summary.new_rules_after_selection should be 0: {newAfter}"
  -- (b) the same verdicts in reverse order, and with equal confidence in both orders
  let rows (o : Out) : String := (Json.arr (jArr o.json "mappings")).compress
  ensure (rows fwd == rows rev) s!"verdicts depend on the order:\n{rows fwd}\n{rows rev}"
  let flat := list.map fun (x, _) => (x, "0.9")
  let eqF ← run "mol78-minimal-weakening-eq-fwd" flat
  let eqR ← run "mol78-minimal-weakening-eq-rev" flat.reverse
  ensure (rows eqF == rows eqR) s!"verdicts with equal confidence depend on the order:\n{rows eqF}\n{rows eqR}"
  let weakEq := ("Event" :: "Org" :: subs).filter fun x => relOf eqF x != some "same"
  ensure (weakEq.length == 1) s!"one mapping should be weakened with equal confidence, got {weakEq}"
  return s!"Org alone weakened to {(relOf fwd "Org").getD "none"}; Event and {subs.length} subclasses stay 'same'; verdicts identical in both orders (equal confidence: {weakEq} weakened)"

/-- Cross-ontology queries must withhold coverage for untrusted `unconfirmed` (`power_zero`)
mappings and for scope-mismatched ontologies without a justified bridge, recovering `full`
coverage once a justified bridge is provided. -/
def testQueryWithholdsUnverifiedAndScopeBlocked : TestM String := do
  -- 1. Untrusted AI mapping with zero testing power (`unconfirmed`, `power_zero`)
  let aNt1 := ntFile [owlClass (A "Alpha")]
  let bNt1 := ntFile [owlClass (B "Beta")]
  let map1 := "{\"mappings\":[{\"from\":\"a:Alpha\",\"to\":\"b:Beta\",\"relation\":\"same\",\"confidence\":0.9,\"by\":\"ai\"}]}"
  let d1 ← mkWs "mol58-q-unverified" [
    ("ontologies/a/o.nt", aNt1),
    ("ontologies/b/o.nt", bNt1),
    ("mappings/m.json", map1)]
  let ws1 ← loadWorkspace d1
  let a1 ← analyze ws1
  let hasPowerZero := a1.decisions.any fun d => d.status == .unconfirmed && d.reason == "power_zero"
  ensure hasPowerZero "expected unconfirmed power_zero decision in untrusted workspace"
  let spec1 := Json.mkObj [("queries", Json.arr #[
    Json.mkObj [
      ("id", "q_unverified"), ("source_ontology", "a"), ("target_ontology", "b"),
      ("aggregation", "select"), ("completeness", "complete"), ("key_correspondence", "aligned"),
      ("query", Json.mkObj [("kind", "class"), ("class", "a:Alpha")])]
  ])]
  let .ok res1 := runQuerySuite a1 spec1 | throw "runQuerySuite failed on unverified workspace"
  let q1 := (jArr res1 "queries")[0]!
  ensure (jStr q1 "coverage" == some "withheld") s!"expected withheld for unverified mapping, got: {q1.compress}"
  ensure (jStr q1 "lean_theorem" == some "MetaOntology.guarded_coverage_withheld_unverified")
    s!"expected guarded_coverage_withheld_unverified, got: {q1.compress}"

  -- 2. Scope-mismatched ontologies without bridge -> withheld (`no_unjustified_scope_propagation`)
  let aNt2 := ntFile [owlClass (A "Revenue")]
  let bNt2 := ntFile [owlClass (B "Income")]
  let casesA := "{\"cases\":[{\"type\":\"Revenue\",\"key\":\"k1\"}]}"
  let casesB := "{\"cases\":[{\"type\":\"Income\",\"key\":\"k1\"}]}"
  let scopeA := "{\"scope\":{\"time_from\":\"2024-01-01\",\"time_until\":\"2024-12-31\",\"org\":\"US-GAAP\"}}"
  let scopeB := "{\"scope\":{\"time_from\":\"2025-01-01\",\"time_until\":\"2025-12-31\",\"org\":\"IFRS\"}}"
  let dec2 := "{\"mappings\":[{\"from\":\"a:Revenue\",\"to\":\"b:Income\",\"relation\":\"same\"}]}"
  let baseFiles := [
    ("ontologies/a/o.nt", aNt2), ("ontologies/a/cases.json", casesA), ("ontologies/a/ontology.json", scopeA),
    ("ontologies/b/o.nt", bNt2), ("ontologies/b/cases.json", casesB), ("ontologies/b/ontology.json", scopeB),
    ("decisions/d.json", dec2)]
  let d2 ← mkWs "mol58-q-scope-blocked" baseFiles
  let ws2 ← loadWorkspace d2
  let a2 ← analyze ws2
  let (scopes2, bridges2) ← loadWorkspaceScopes d2 a2.ctx.ws
  let spec2 := Json.mkObj [("queries", Json.arr #[
    Json.mkObj [
      ("id", "q_rev"), ("source_ontology", "a"), ("target_ontology", "b"),
      ("aggregation", "select"), ("completeness", "complete"),
      ("query", Json.mkObj [("kind", "class"), ("class", "a:Revenue")])]
  ])]
  let .ok res2 := runQuerySuite a2 spec2 scopes2 bridges2 | throw "runQuerySuite failed on scope-blocked workspace"
  let q2 := (jArr res2 "queries")[0]!
  ensure (jStr q2 "coverage" == some "withheld") s!"expected withheld without bridge, got: {q2.compress}"
  ensure (jStr q2 "lean_theorem" == some "MetaOntology.no_unjustified_scope_propagation")
    s!"expected no_unjustified_scope_propagation, got: {q2.compress}"
  ensure (jBool q2 "scope_allowed" == some false) s!"expected scope_allowed=false, got: {q2.compress}"
  let mm := jStrs q2 "mismatched_dimensions"
  ensure (mm.contains "org" && mm.contains "time") s!"expected org and time in mismatched_dimensions, got: {mm}"

  -- 3. Adding a justified bridge restores `coverage == "full"`
  let bridgeFile := "{\"bridges\":[{\"from\":\"a\",\"to\":\"b\",\"justification\":\"FY24->FY25 GAAP/IFRS reconciliation signed off\"}]}"
  let d3 ← mkWs "mol58-q-scope-bridged" (baseFiles ++ [("bridges.json", bridgeFile)])
  let ws3 ← loadWorkspace d3
  let a3 ← analyze ws3
  let (scopes3, bridges3) ← loadWorkspaceScopes d3 a3.ctx.ws
  let .ok res3 := runQuerySuite a3 spec2 scopes3 bridges3 | throw "runQuerySuite failed on bridged workspace"
  let q3 := (jArr res3 "queries")[0]!
  ensure (jStr q3 "coverage" == some "full") s!"expected full with justified bridge, got: {q3.compress}"
  ensure (jBool q3 "scope_allowed" == some true) s!"expected scope_allowed=true, got: {q3.compress}"
  return "unverified power_zero withheld; scope mismatch withheld without bridge and restored to full with justified bridge"

/-! ## MOL-66 Trilogy export & concepts tests -/

def testExportApplyLeanMappings : TestM String := do
  let schemas ← readJsonFile (("contracts" : System.FilePath) / "auto-ontology-mcp" / "tool_schemas.json")
  let applySchema := schemas.getObjValD "apply_lean_mappings"
  ensure (applySchema != Json.null) "contracts/auto-ontology-mcp/tool_schemas.json lacks apply_lean_mappings"
  let e := exportAom (← check (("demo" : System.FilePath) / "trilogy" / "names-1.1")).json
  let sc := jArr e "save_concept"
  let sr := jArr e "set_relationship"
  let trs := jArr e "term_relations"
  let rels := jArr e "relationships"
  ensure (sc.size == 4 && sr.size == 4) s!"expected 4 save_concept and 4 set_relationship, got {sc.size}, {sr.size}"
  ensure (trs.size == sc.size) s!"term_relations size {trs.size} != save_concept size {sc.size}"
  ensure (rels.size == sr.size) s!"relationships size {rels.size} != set_relationship size {sr.size}"
  for x in trs do
    for k in ["name", "relation", "target", "description", "evidence", "proof_id"] do
      ensure (!((jStr x k).getD "").isEmpty) s!"term_relations entry missing non-empty {k}: {x.compress}"
  for x in rels do
    for k in ["source", "target", "description", "proof_id"] do
      ensure (!((jStr x k).getD "").isEmpty) s!"relationships entry missing non-empty {k}: {x.compress}"
  let callArgs := Json.mkObj [("mappings", Json.str e.compress), ("datasource", Json.str "knowledge")]
  let errs := validate applySchema callArgs "apply_lean_mappings"
  ensure errs.isEmpty s!"apply_lean_mappings schema errors: {errs}"
  -- proof_id prefers theorem when non-empty, otherwise falls back to mapping id
  let syn := Json.mkObj [("mappings", Json.arr #[
    Json.mkObj [
      ("id", "m1"), ("source", "a:Person"), ("target", "b:Employee"),
      ("relation", "same"), ("status", "match"), ("theorem", "MetaOntology.question_transfer"),
      ("sentence", "Person same as Employee"),
      ("join", Json.mkObj [("source", "persons.name"), ("target", "employees.name")])],
    Json.mkObj [
      ("id", "m2"), ("source", "a:Dept"), ("target", "b:Team"),
      ("relation", "narrower"), ("status", "difference"), ("theorem", ""),
      ("sentence", "Dept narrower than Team"),
      ("join", Json.mkObj [("source", "depts.name"), ("target", "teams.name")])]])]
  let es := exportAom syn
  let synTr := jArr es "term_relations"
  let synRel := jArr es "relationships"
  ensure (synTr.size == 2 && synRel.size == 2) s!"expected 2 synthetic entries, got {synTr.size}, {synRel.size}"
  ensure (jStr synTr[0]! "proof_id" == some "MetaOntology.question_transfer") s!"expected theorem proof_id, got {synTr[0]!.compress}"
  ensure (jStr synTr[1]! "proof_id" == some "m2") s!"expected fallback id proof_id, got {synTr[1]!.compress}"
  ensure (jStr synRel[0]! "proof_id" == some "MetaOntology.question_transfer") s!"expected theorem proof_id on join, got {synRel[0]!.compress}"
  ensure (jStr synRel[1]! "proof_id" == some "m2") s!"expected fallback id proof_id on join, got {synRel[1]!.compress}"
  return s!"{trs.size} term_relations and {rels.size} relationships pass apply_lean_mappings contract; proof_id fallback verified"

def testConceptsKnownEntitiesAndRelations : TestM String := do
  -- 1. Real trilogy workspace (demo/trilogy/names-1.1)
  let ws ← loadWorkspace (("demo" : System.FilePath) / "trilogy" / "names-1.1")
  let a ← analyze ws
  let rep := runConceptsReport a
  let sc := rep.getObjValD "ontology_anything_schema"
  let ke := rep.getObjValD "known_entities"
  let ets := jArr sc "entity_types"
  let rts := jArr sc "relation_types"
  let ents := jArr ke "entities"
  let typeNames : Std.HashSet String := ets.foldl (fun s e => s.insert ((jStr e "name").getD "")) {}
  ensure (!ents.isEmpty) "expected non-empty known_entities.entities"
  for e in ents do
    let aliases := jStrs e "aliases"
    ensure (aliases.all fun al => !typeNames.contains al) s!"class name leaked into aliases: {e.compress}"
    let mtypes := jStrs e "member_types"
    ensure (!mtypes.isEmpty) s!"expected non-empty member_types: {e.compress}"
    ensure (!((jStr e "canonical_key").getD "").isEmpty) s!"expected canonical_key: {e.compress}"
  ensure (!rts.isEmpty) s!"expected non-empty relation_types in schema: {sc.compress}"
  let mut seenRelNames : Std.HashSet String := {}
  for rt in rts do
    let nm := (jStr rt "name").getD ""
    let src := (jStr rt "source").getD ""
    let tgt := (jStr rt "target").getD ""
    ensure (!nm.isEmpty && !src.isEmpty && !tgt.isEmpty) s!"incomplete relation_type: {rt.compress}"
    ensure ((src == "*" || typeNames.contains src) && (tgt == "*" || typeNames.contains tgt))
      s!"relation_type endpoint missing from entity_types: {rt.compress}"
    ensure (!seenRelNames.contains nm) s!"duplicate relation_type name: {nm}"
    seenRelNames := seenRelNames.insert nm
  -- 2. Synthetic workspace where two ontologies share relation name `basedIn` across mapped
  --    source classes (`a:Staff` narrower `b:Worker`) and unmapped target (`Office`), plus
  --    `locatedIn` across unmapped source classes (`a:Dept`, `b:Project`) -> `Building`.
  let aNt := ntFile [owlClass (A "Staff"), owlClass (A "Office"), objProp (A "basedIn"),
    domOf (A "basedIn") (A "Staff"), rngOf (A "basedIn") (A "Office"),
    owlClass (A "Dept"), owlClass (A "Building"), objProp (A "locatedIn"),
    domOf (A "locatedIn") (A "Dept"), rngOf (A "locatedIn") (A "Building")]
  let bNt := ntFile [owlClass (B "Worker"), owlClass (B "Office"), objProp (B "basedIn"),
    domOf (B "basedIn") (B "Worker"), rngOf (B "basedIn") (B "Office"),
    owlClass (B "Project"), owlClass (B "Building"), objProp (B "locatedIn"),
    domOf (B "locatedIn") (B "Project"), rngOf (B "locatedIn") (B "Building")]
  let decs := "{\"mappings\":[{\"from\":\"a:Staff\",\"to\":\"b:Worker\",\"relation\":\"narrower\"}]}"
  let dir ← mkWs "mol66-concepts-rels" [("ontologies/a/o.nt", aNt), ("ontologies/b/o.nt", bNt), ("decisions/d.json", decs)]
  let ws2 ← loadWorkspace dir
  let a2 ← analyze ws2
  let sc2 := (runConceptsReport a2).getObjValD "ontology_anything_schema"
  let ets2 := (jArr sc2 "entity_types").map fun e => (jStr e "name").getD ""
  let rts2 := jArr sc2 "relation_types"
  ensure (ets2.contains "Office" && ets2.contains "Building") s!"missing relation target entity types in {ets2}"
  ensure (rts2.size == 2) s!"expected 2 uniquely named relation_types (basedIn, locatedIn), got {rts2.size}: {sc2.compress}"
  let mut seen2 : Std.HashSet String := {}
  for rt in rts2 do
    let nm := (jStr rt "name").getD ""
    let src := (jStr rt "source").getD ""
    let tgt := (jStr rt "target").getD ""
    ensure (!seen2.contains nm) s!"duplicate relation_type name in sc2: {nm}"
    seen2 := seen2.insert nm
    ensure ((src == "*" || ets2.contains src) && (tgt == "*" || ets2.contains tgt))
      s!"invalid endpoint in sc2: {rt.compress}"
  let basedIn? := rts2.find? fun rt => jStr rt "name" == some "basedIn"
  let locatedIn? := rts2.find? fun rt => jStr rt "name" == some "locatedIn"
  match basedIn?, locatedIn? with
  | some bi, some li =>
    let biSrc := (jStr bi "source").getD ""
    ensure (biSrc != "Staff" && biSrc != "Worker" && (biSrc == "*" || ets2.contains biSrc))
      s!"expected basedIn source to be shared super-concept or '*', got {bi.compress}"
    ensure (jStr bi "target" == some "Office") s!"expected basedIn target Office, got {bi.compress}"
    ensure (jStr li "source" == some "*" && jStr li "target" == some "Building")
      s!"expected locatedIn * -> Building, got {li.compress}"
  | _, _ => throw s!"missing basedIn or locatedIn in {sc2.compress}"
  return s!"names-1.1: {ents.size} known_entities (aliases clean, member_types separated), {rts.size} unique relation_types; merged duplicate names"

/-! ## MOL-70: `Rule.diffInd`, OWL readers, wine.rdf 0 unread, and kernel-verified fact conflicts -/

def testDiffIndAndWineUnread : TestM String := do
  -- 1. Turtle: owl:differentFrom and owl:AllDifferent (distinctMembers) + FunctionalProperty -> incons
  let ttl :=
    "@prefix owl: <http://www.w3.org/2002/07/owl#> .\n" ++
    "@prefix rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#> .\n" ++
    "@prefix ex: <http://example.org/d#> .\n" ++
    "ex:Thing a owl:Class .\n" ++
    "ex:hasBoss a owl:ObjectProperty, owl:FunctionalProperty .\n" ++
    "ex:alice a ex:Thing ; ex:hasBoss ex:bob, ex:carol .\n" ++
    "ex:bob a ex:Thing ; owl:differentFrom ex:carol .\n" ++
    "_:ad a owl:AllDifferent ; owl:distinctMembers ( ex:bob ex:dave ) .\n"
  let dTtl ← mkWs "mol70-diffind-ttl" [("ontologies/d/o.ttl", ttl)]
  let wsTtl ← loadWorkspace dTtl
  let oTtl := wsTtl.ontos[0]!
  ensure oTtl.unread.isEmpty s!"expected 0 unread in turtle differentFrom/AllDifferent, got {oTtl.unread}"
  let diffCount := (oTtl.rules.filter fun r => match r.rule with | .diffInd .. => true | _ => false).size
  ensure (diffCount ≥ 2) s!"expected ≥2 diffInd rules in turtle, got {diffCount}"
  let rList := (oTtl.rules.map (·.rule)).toList
  ensure ((judge rList .incons).isProved) "judge failed to prove incons from func + edge + diffInd"
  ensure ((prove rList .incons).isSome) "prover failed to build certificate for func + edge + diffInd"
  -- 2. OWL/XML DifferentIndividuals
  let owlXml :=
    "<?xml version=\"1.0\"?>\n" ++
    "<Ontology xmlns=\"http://www.w3.org/2002/07/owl#\" xml:base=\"http://example.org/ox#\">\n" ++
    "  <Declaration><ObjectProperty IRI=\"#p\"/></Declaration>\n" ++
    "  <FunctionalObjectProperty><ObjectProperty IRI=\"#p\"/></FunctionalObjectProperty>\n" ++
    "  <ObjectPropertyAssertion><ObjectProperty IRI=\"#p\"/><NamedIndividual IRI=\"#a\"/><NamedIndividual IRI=\"#b\"/></ObjectPropertyAssertion>\n" ++
    "  <ObjectPropertyAssertion><ObjectProperty IRI=\"#p\"/><NamedIndividual IRI=\"#a\"/><NamedIndividual IRI=\"#c\"/></ObjectPropertyAssertion>\n" ++
    "  <DifferentIndividuals><NamedIndividual IRI=\"#b\"/><NamedIndividual IRI=\"#c\"/></DifferentIndividuals>\n" ++
    "</Ontology>\n"
  let dXml ← mkWs "mol70-diffind-xml" [("ontologies/ox/o.owx", owlXml)]
  let wsXml ← loadWorkspace dXml
  let oXml := wsXml.ontos[0]!
  ensure oXml.unread.isEmpty s!"expected 0 unread in OWL/XML DifferentIndividuals, got {oXml.unread}"
  ensure ((judge (oXml.rules.map (·.rule)).toList .incons).isProved) "OWL/XML DifferentIndividuals did not prove incons"
  -- 3. OWL Functional DifferentIndividuals
  let owlFn :=
    "Prefix(:=<http://example.org/fn#>)\n" ++
    "Ontology(<http://example.org/fn>\n" ++
    "  Declaration(ObjectProperty(:p))\n" ++
    "  FunctionalObjectProperty(:p)\n" ++
    "  ObjectPropertyAssertion(:p :a :b)\n" ++
    "  ObjectPropertyAssertion(:p :a :c)\n" ++
    "  DifferentIndividuals(:b :c)\n" ++
    ")\n"
  let dFn ← mkWs "mol70-diffind-fn" [("ontologies/fn/o.ofn", owlFn)]
  let wsFn ← loadWorkspace dFn
  let oFn := wsFn.ontos[0]!
  ensure oFn.unread.isEmpty s!"expected 0 unread in OWL Functional DifferentIndividuals, got {oFn.unread}"
  ensure ((judge (oFn.rules.map (·.rule)).toList .incons).isProved) "OWL Functional DifferentIndividuals did not prove incons"
  -- 4. OWL Manchester DifferentIndividuals & DifferentFrom
  let owlMan :=
    "Prefix: : <http://example.org/mn#>\n" ++
    "Ontology: <http://example.org/mn>\n" ++
    "ObjectProperty: :p\n" ++
    "  Characteristics: Functional\n" ++
    "Individual: :a\n" ++
    "  Facts: :p :b, :p :c\n" ++
    "Individual: :b\n" ++
    "  DifferentFrom: :c\n"
  let dMan ← mkWs "mol70-diffind-man" [("ontologies/mn/o.omn", owlMan)]
  let wsMan ← loadWorkspace dMan
  let oMan := wsMan.ontos[0]!
  ensure oMan.unread.isEmpty s!"expected 0 unread in OWL Manchester DifferentFrom, got {oMan.unread}"
  ensure ((judge (oMan.rules.map (·.rule)).toList .incons).isProved) "OWL Manchester DifferentFrom did not prove incons"
  -- 5. bench/wild/wine.rdf unread == 0
  let wineSrc ← IO.FS.readFile ("bench/wild/wine.rdf" : System.FilePath)
  let dWine ← mkWs "mol70-wine-unread" [("ontologies/wine/wine.rdf", wineSrc)]
  let wsWine ← loadWorkspace dWine
  let oWine := wsWine.ontos[0]!
  ensure oWine.unread.isEmpty s!"expected 0 unread for bench/wild/wine.rdf, got {oWine.unread}"
  return s!"diffInd proved across TTL/OWL-XML/OFN/OMN; wine.rdf unread=0 ({oWine.rules.size} rules)"

/-! ## MOL-83: property chains, disjoint properties, external terms, internal names -/

def chainTtl : String :=
  "@prefix owl: <http://www.w3.org/2002/07/owl#> .\n" ++
  "@prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> .\n" ++
  "@prefix : <http://example.org/ch#> .\n" ++
  ":Person a owl:Class .\n:Grandparent a owl:Class ; rdfs:subClassOf :Person .\n" ++
  ":hasChild a owl:ObjectProperty .\n" ++
  ":hasParent a owl:ObjectProperty ; owl:propertyDisjointWith :hasChild .\n" ++
  ":hasGrandchild a owl:ObjectProperty ; rdfs:domain :Grandparent ;\n" ++
  "  owl:propertyChainAxiom ( :hasChild :hasChild ) .\n" ++
  ":hasGreatGrandchild a owl:ObjectProperty ; owl:propertyChainAxiom ( :hasChild :hasChild :hasChild ) .\n" ++
  ":Parent a owl:Class ; owl:equivalentClass [ a owl:Restriction ; owl:onProperty :hasChild ; owl:someValuesFrom :Person ] .\n" ++
  ":GreatGrandparent a owl:Class ; owl:equivalentClass [ a owl:Restriction ; owl:onProperty :hasGreatGrandchild ; owl:someValuesFrom owl:Thing ] .\n" ++
  ":ParentOfParent a owl:Class ; rdfs:subClassOf :Person , [ a owl:Restriction ; owl:onProperty :hasChild ; owl:someValuesFrom :Parent ] .\n" ++
  ":ThreeGenerations a owl:Class ; rdfs:subClassOf [ a owl:Restriction ; owl:onProperty :hasChild ; owl:someValuesFrom :ParentOfParent ] .\n" ++
  ":hasSonAndParent a owl:ObjectProperty ; rdfs:subPropertyOf :hasChild , :hasParent .\n" ++
  ":SelfRelated a owl:Class ; rdfs:subClassOf [ a owl:Restriction ; owl:onProperty :hasSonAndParent ; owl:someValuesFrom :Person ] .\n" ++
  ":Orphan a owl:Class ; rdfs:subClassOf [ a owl:Restriction ; owl:onProperty :hasParent ; owl:someValuesFrom :Person ] .\n"

def chainCount (o : Onto) : Nat := (o.rules.filter fun r => match r.rule with | .chain .. => true | _ => false).size
def disjPropCount (o : Onto) : Nat := (o.rules.filter fun r => match r.rule with | .disjProp .. => true | _ => false).size

def testChainsExternalFresh : TestM String := do
  -- 1. Turtle: chains (one of three properties gets an internal name) and disjoint properties
  let d ← mkWs "mol83-chain-ttl" [("ontologies/ch/ch.ttl", chainTtl)]
  let ws ← loadWorkspace d
  let o := ws.ontos[0]!
  ensure o.unread.isEmpty s!"chain ontology has unread rules: {o.unread}"
  ensure (chainCount o == 3 && disjPropCount o == 1) s!"chains {chainCount o}, disjoint properties {disjPropCount o}"
  let id (n : String) : TestM Nat := match ws.sig.lookup s!"http://example.org/ch#{n}" with
    | some i => pure i | none => throw s!"no term {n}"
  let pop ← id "ParentOfParent"; let gp ← id "Grandparent"; let tg ← id "ThreeGenerations"
  let ggp ← id "GreatGrandparent"; let self ← id "SelfRelated"; let child ← id "hasChild"
  let orphan ← id "Orphan"
  ensure (o.terms.all fun i => !ws.sig.isAux i) "an internal name is listed among the ontology's terms"
  let rs := (o.rules.map (·.rule)).toList
  -- the judge, the KB engine and the prover agree on the chain consequences
  ensure (judge rs (.sub pop gp)).isProved "judge: ParentOfParent ⊑ Grandparent not proved"
  ensure (judgeProgressive rs (.sub tg ggp)).1.isProved "judge: ThreeGenerations ⊑ GreatGrandparent not proved"
  ensure (judge rs (.empty self)).isProved "judge: SelfRelated (disjoint properties) not empty"
  ensure (!(judge rs (.empty orphan)).isProved) "judge: Orphan (one of the disjoint properties) proved empty"
  ensure (!(judge rs (.sub gp pop)).isProved) "judge proved Grandparent ⊑ ParentOfParent"
  let kb := KB.ofRules o.rules
  ensure ((kb.closeAndClash (hyp [3 * pop])).1.contains (3 * gp)) "KB: ParentOfParent ⊑ Grandparent missing"
  ensure ((kb.closeAndClash (hyp [3 * tg])).1.contains (3 * ggp)) "KB: ThreeGenerations ⊑ GreatGrandparent missing"
  ensure ((kb.closeAndClash (hyp [3 * self])).2.isSome) "KB: SelfRelated not empty"
  ensure ((kb.closeAndClash (hyp [3 * orphan])).2.isNone) "KB: Orphan (one of the disjoint properties) empty"
  ensure ((kb.closeAndClash (hyp [3 * gp])).1.contains (3 * pop) == false) "KB: Grandparent ⊑ ParentOfParent"
  let some pf := prove rs (.sub pop gp) | throw "prover: no certificate for ParentOfParent ⊑ Grandparent"
  ensure (checkProof rs (.sub pop gp) pf) "prover certificate rejected"
  ensure (prove rs (.empty self)).isSome "prover: no certificate for SelfRelated empty"
  -- a model that breaks a chain is not a model
  let bad : FinModel := { cls := [], rel := [(child, .node 0, .node 1), (child, .node 1, .node 2)], inds := [], units := [] }
  ensure (!(bad.checkAll rs)) "a finite model without the chain's pair passed the checker"
  -- 2. The other three notations read the same chains and disjoint properties
  let ofn :=
    "Prefix(:=<http://example.org/fn#>)\nOntology(<http://example.org/fn>\n" ++
    "  SubObjectPropertyOf(ObjectPropertyChain(:p :q) :r)\n" ++
    "  SubObjectPropertyOf(ObjectPropertyChain(:p :q :p) :s)\n" ++
    "  DisjointObjectProperties(:p :q)\n)\n"
  let owx :=
    "<?xml version=\"1.0\"?>\n<Ontology xmlns=\"http://www.w3.org/2002/07/owl#\" xml:base=\"http://example.org/ox#\">\n" ++
    "  <SubObjectPropertyOf><ObjectPropertyChain><ObjectProperty IRI=\"#p\"/><ObjectProperty IRI=\"#q\"/></ObjectPropertyChain><ObjectProperty IRI=\"#r\"/></SubObjectPropertyOf>\n" ++
    "  <SubObjectPropertyOf><ObjectPropertyChain><ObjectProperty IRI=\"#p\"/><ObjectProperty IRI=\"#q\"/><ObjectProperty IRI=\"#p\"/></ObjectPropertyChain><ObjectProperty IRI=\"#s\"/></SubObjectPropertyOf>\n" ++
    "  <DisjointObjectProperties><ObjectProperty IRI=\"#p\"/><ObjectProperty IRI=\"#q\"/></DisjointObjectProperties>\n</Ontology>\n"
  let omn :=
    "Prefix: : <http://example.org/om#>\nOntology: <http://example.org/om>\n" ++
    "ObjectProperty: p\n  DisjointWith: q\nObjectProperty: q\n" ++
    "ObjectProperty: r\n  SubPropertyChain: p o q\nObjectProperty: s\n  SubPropertyChain: p o q o p\n"
  let d2 ← mkWs "mol83-chain-owl" [("ontologies/fn/o.ofn", ofn), ("ontologies/ox/o.owx", owx), ("ontologies/om/o.omn", omn)]
  let ws2 ← loadWorkspace d2
  for nm in ["fn", "ox", "om"] do
    let some o2 := ws2.ontos.find? (·.name == nm) | throw s!"no ontology {nm}"
    ensure (o2.unread.isEmpty && chainCount o2 == 3 && disjPropCount o2 == 1)
      s!"{nm}: chains {chainCount o2}, disjoint properties {disjPropCount o2}, unread {o2.unread}"
  -- 3. External terms and a nested expression under a new internal name
  let ext :=
    "@prefix owl: <http://www.w3.org/2002/07/owl#> .\n" ++
    "@prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> .\n" ++
    "@prefix vin: <http://example.org/vin#> .\n@prefix schema: <https://schema.org/> .\n" ++
    "@prefix dct: <http://purl.org/dc/terms/> .\n@prefix : <http://example.org/food#> .\n" ++
    ":Course a owl:Class .\n:hasDrink a owl:ObjectProperty ; rdfs:range vin:Wine ;\n" ++
    "  rdfs:domain [ owl:unionOf ( :Course schema:Event ) ] .\n" ++
    ":FishCourse a owl:Class ; rdfs:subClassOf :Course , [ a owl:Restriction ; owl:onProperty :hasDrink ;\n" ++
    "  owl:allValuesFrom [ a owl:Restriction ; owl:onProperty vin:hasBody ; owl:hasValue vin:Medium ] ] .\n" ++
    ":dinner a :Course ; dct:title \"Dinner\" .\n"
  let d3 ← mkWs "mol83-external" [("ontologies/food/f.ttl", ext)]
  let ws3 ← loadWorkspace d3
  let o3 := ws3.ontos[0]!
  ensure o3.unread.isEmpty s!"external terms left unread: {o3.unread}"
  let exts := (o3.externalIn ws3.sig.isAux).map fun i => (ws3.sig.term i).iri
  ensure (exts.qsort (· < ·) == #["http://example.org/vin#Wine", "http://example.org/vin#hasBody",
    "http://purl.org/dc/terms/title", "https://schema.org/Event"])
    s!"external terms: {exts}"
  ensure (exts.all fun e => !(o3.terms.any fun i => (ws3.sig.term i).iri == e)) "an external term is listed as the ontology's own"
  let auxN := (o3.rules.toList.flatMap (·.rule.terms)).filter ws3.sig.isAux |>.eraseDups
  ensure (!auxN.isEmpty && auxN.all fun i => !o3.terms.contains i) s!"internal names: {auxN}"
  let some fish := ws3.sig.lookup "http://example.org/food#FishCourse" | throw "no FishCourse"
  let some hd := ws3.sig.lookup "http://example.org/food#hasDrink" | throw "no hasDrink"
  let tied := o3.rules.any fun r => match r.rule with
    | .allVal a p f => a == fish && p == hd && ws3.sig.isAux f &&
        o3.rules.any (fun r' => r'.rule matches .hasValRev ..) &&
        o3.rules.any (fun r' => r'.rule matches .hasVal ..)
    | _ => false
  ensure tied "the nested restriction is not tied to its internal name both ways"
  let some r3 := (← check d3).json.getObjValD "ontologies" |>.getArrVal? 0 |>.toOption | throw "no report"
  ensure (r3.getObjValD "external_terms" == Json.num 4) s!"report external_terms: {r3.compress}"
  return s!"chains/disjoint properties read in 4 notations; judge, KB and prover agree (incl. a 3-chain); external terms {exts.size}, internal names {auxN.length}"

def testFactConflictIsolationSubPropAndKernel : TestM String := do
  let wr ← workRoot
  -- 1. Unmapped Person.status vs Order.status must NOT collide; Employee.title & WORKS_FOR must collide
  --    and pass Lean kernel verification in Proofs.lean.
  let schA := fcSchema
    [("Employee", [("name", "string"), ("title", "string")]),
     ("Person", [("name", "string"), ("status", "string")]),
     ("Team", [("name", "string")])]
    [("WORKS_FOR", "Employee", "Team", "many_to_one")]
  let schB := fcSchema
    [("Employee", [("name", "string"), ("title", "string")]),
     ("Order", [("name", "string"), ("status", "string")]),
     ("Team", [("name", "string")])]
    [("WORKS_FOR", "Employee", "Team", "many_to_one")]
  let pgA := (Json.mkObj [
    ("schema", schA),
    ("entities", Json.arr #[
      fcEnt "e1" "Employee" [("name", "Alex"), ("title", "CTO")] "Alex is CTO",
      fcEnt "t1" "Team" [("name", "Core")] "Core",
      fcEnt "p1" "Person" [("name", "SharedKey"), ("status", "active")] "SharedKey is active"]),
    ("relations", Json.arr #[fcRel "r1" "WORKS_FOR" "e1" "t1" "Alex works for Core"])]).compress
  let pgB := (Json.mkObj [
    ("schema", schB),
    ("entities", Json.arr #[
      fcEnt "e1" "Employee" [("name", "Alex"), ("title", "VP")] "Alex is VP",
      fcEnt "t1" "Team" [("name", "AI")] "AI",
      fcEnt "o1" "Order" [("name", "SharedKey"), ("status", "shipped")] "SharedKey is shipped"]),
    ("relations", Json.arr #[fcRel "r1" "WORKS_FOR" "e1" "t1" "Alex works for AI"])]).compress
  let d1 ← mkWs "mol70-fc-kernel" [("ontologies/a/pg.json", pgA), ("ontologies/b/pg.json", pgB)]
  let out1 := wr / "mol70-fc-kernel-out"
  let (code, err) ← runTool #["check", d1.toString, "--out", out1.toString, "--lang", "en"]
  ensure (code == 1 && !crashed err) s!"expected exit 1, got {code}: {err}"
  let rep ← readJsonT (out1 / "report.json")
  let fcs := jArr rep "fact_conflicts"
  ensure (fcs.size == 2) s!"expected 2 conflicts (title, WORKS_FOR) and 0 on status, got {fcs.size}: {Json.arr fcs |>.compress}"
  let proofsSrc ← IO.FS.readFile (out1 / "proofs" / "Proofs.lean")
  for fc in fcs do
    let pid := (jStr fc "proof_id").getD ""
    let lvl := (jStr fc "level").getD ""
    let thm := (jStr fc "theorem").getD ""
    let sc := (jStr fc "scope").getD ""
    let rs := jArr fc "rules"
    ensure (pid.startsWith "fact_conflict_") s!"bad proof_id: {pid}"
    ensure ((proofsSrc.splitOn pid).length > 1) s!"Proofs.lean missing {pid}"
    ensure (lvl == "kernel proof") s!"expected kernel proof, got {lvl}"
    ensure (!thm.isEmpty && !sc.isEmpty && rs.size ≥ 2) s!"missing theorem/scope/rules in {fc.compress}"
    if jStr fc "kind" == some "attribute" then
      ensure (sc == "this data") s!"attribute conflict should be OWA 'this data', got {sc}"
    else
      ensure ((sc.splitOn "UNA").length > 1) s!"relation conflict without diffInd should mark UNA scope, got {sc}"
  -- 2. Narrower/broader (`subProp`) property mapping: conflict only when superproperty is functional
  let schSub := fcSchema
    [("Worker", [("name", "string")]), ("Group", [("name", "string")])]
    [("PRIMARY_TEAM", "Worker", "Group", "many_to_many")]
  let schSup := fcSchema
    [("Worker", [("name", "string")]), ("Group", [("name", "string")])]
    [("ASSIGNED_TEAM", "Worker", "Group", "many_to_one")]
  let pgSub := (Json.mkObj [
    ("schema", schSub),
    ("entities", Json.arr #[
      fcEnt "w1" "Worker" [("name", "Dana")] "Dana",
      fcEnt "g1" "Group" [("name", "Alpha")] "Alpha"]),
    ("relations", Json.arr #[fcRel "r1" "PRIMARY_TEAM" "w1" "g1" "Dana primary team Alpha"])]).compress
  let pgSup := (Json.mkObj [
    ("schema", schSup),
    ("entities", Json.arr #[
      fcEnt "w1" "Worker" [("name", "Dana")] "Dana",
      fcEnt "g1" "Group" [("name", "Beta")] "Beta"]),
    ("relations", Json.arr #[fcRel "r1" "ASSIGNED_TEAM" "w1" "g1" "Dana assigned team Beta"])]).compress
  let decNarrow := "{\"mappings\":[{\"from\":\"a:PRIMARY_TEAM\",\"to\":\"b:ASSIGNED_TEAM\",\"relation\":\"narrower\"}]}"
  let d2 ← mkWs "mol70-fc-subprop" [
    ("ontologies/a/pg.json", pgSub),
    ("ontologies/b/pg.json", pgSup),
    ("decisions/m.json", decNarrow)]
  let o2 ← check d2
  let fcs2 := jArr o2.json "fact_conflicts"
  ensure (fcs2.size == 1) s!"expected 1 conflict via narrower subProp into functional ASSIGNED_TEAM, got {fcs2.size}: {Json.arr fcs2 |>.compress}"
  -- 3. Global contamination check: o1:p1 = o2:p2 must NOT contaminate unrelated o3:p1
  let schC1 := fcSchema [("Alpha", [("name", "string"), ("code", "string")])] []
  let schC2 := fcSchema [("Beta", [("name", "string"), ("tag", "string")])] []
  let schC3 := fcSchema [("Gamma", [("name", "string"), ("code", "string")])] []
  let pgC1 := (Json.mkObj [("schema", schC1), ("entities", Json.arr #[
    fcEnt "x1" "Alpha" [("name", "K1"), ("code", "A1")] "A1"]), ("relations", Json.arr #[])]).compress
  let pgC2 := (Json.mkObj [("schema", schC2), ("entities", Json.arr #[
    fcEnt "x1" "Beta" [("name", "K1"), ("tag", "B1")] "B1"]), ("relations", Json.arr #[])]).compress
  let pgC3 := (Json.mkObj [("schema", schC3), ("entities", Json.arr #[
    fcEnt "x1" "Gamma" [("name", "K1"), ("code", "G1")] "G1"]), ("relations", Json.arr #[])]).compress
  let decC := "{\"mappings\":[{\"from\":\"o1:Alpha.code\",\"to\":\"o2:Beta.tag\",\"relation\":\"same\"}]}"
  let d3 ← mkWs "mol70-fc-no-leak" [
    ("ontologies/o1/pg.json", pgC1),
    ("ontologies/o2/pg.json", pgC2),
    ("ontologies/o3/pg.json", pgC3),
    ("decisions/m.json", decC)]
  let o3 ← check d3
  let fcs3 := jArr o3.json "fact_conflicts"
  ensure (fcs3.size == 1) s!"expected only 1 conflict (o1:Alpha.code vs o2:Beta.tag, no leak to o3:Gamma.code), got {fcs3.size}: {Json.arr fcs3 |>.compress}"
  return "no false collision on Person.status/Order.status or o3:Gamma.code; subProp narrower conflict and Proofs.lean kernel proofs verified"

/-- Regression tests for mission-53 counterexamples:
1. `rdfschema`: RDF schema + `property_graph` facts JSON in two ontologies detect both functional attribute & relation conflicts.
2. `rdfsame`: RDF schema + two facts JSON files in the same ontology detect both conflicts.
3. `inherit`: `Employee ⊑ Person` aligns `Employee.title` and `Person.title` conflicts.
4. Unmapped properties in `factsOnly` mode are reported in `unread` rather than silently dropped. -/
def testFactConflictRdfSchemaAndInheritance : TestM String := do
  let ttl (ns : String) : String :=
    s!"@prefix owl: <http://www.w3.org/2002/07/owl#> .
@prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> .
@prefix : <{ns}> .
:Employee a owl:Class .
:Team a owl:Class .
:title a owl:DatatypeProperty, owl:FunctionalProperty ; rdfs:domain :Employee .
:worksFor a owl:ObjectProperty, owl:FunctionalProperty ; rdfs:domain :Employee ; rdfs:range :Team .
"
  let sch := fcSchema [("Employee", [("name", "string"), ("title", "string")]), ("Team", [("name", "string")])]
    [("worksFor", "Employee", "Team", "many_to_one")]
  let pg1 := (Json.mkObj [
    ("schema", sch),
    ("entities", Json.arr #[
      fcEnt "e1" "Employee" [("name", "Alex"), ("title", "CTO")] "Alex CTO",
      fcEnt "t1" "Team" [("name", "Core")] "Core"]),
    ("relations", Json.arr #[fcRel "r1" "worksFor" "e1" "t1" "Alex worksFor Core"])]).compress
  let pg2 := (Json.mkObj [
    ("schema", sch),
    ("entities", Json.arr #[
      fcEnt "e1" "Employee" [("name", "Alex"), ("title", "VP")] "Alex VP",
      fcEnt "t1" "Team" [("name", "AI")] "AI"]),
    ("relations", Json.arr #[fcRel "r1" "worksFor" "e1" "t1" "Alex worksFor AI"])]).compress
  -- 1. rdfschema: two ontologies, each RDF schema + property_graph facts JSON
  let d1 ← mkWs "mol73-rdfschema" [
    ("ontologies/a/o.ttl", ttl "http://a.org/"),
    ("ontologies/a/facts.json", pg1),
    ("ontologies/b/o.ttl", ttl "http://b.org/"),
    ("ontologies/b/facts.json", pg2)]
  let o1 ← check d1
  let fcs1 := jArr o1.json "fact_conflicts"
  ensure (fcs1.size == 2) s!"rdfschema: expected 2 fact_conflicts (title, worksFor), got {fcs1.size}: {Json.arr fcs1 |>.compress}"
  -- 2. rdfsame: one ontology with RDF schema + two facts JSON files
  let d2 ← mkWs "mol73-rdfsame" [
    ("ontologies/a/o.ttl", ttl "http://a.org/"),
    ("ontologies/a/f1.json", pg1),
    ("ontologies/a/f2.json", pg2)]
  let o2 ← check d2
  let fcs2 := jArr o2.json "fact_conflicts"
  ensure (fcs2.size == 2) s!"rdfsame: expected 2 fact_conflicts (title, worksFor), got {fcs2.size}: {Json.arr fcs2 |>.compress}"
  -- 3. inherit: Employee subclass_of Person, Employee.title vs Person.title
  let schInh := Json.mkObj [
    ("entity_types", Json.arr #[
      Json.mkObj [
        ("name", Json.str "Person"),
        ("keys", Json.arr #[Json.str "name"]),
        ("properties", Json.mkObj [("name", Json.mkObj [("type", Json.str "string")]), ("title", Json.mkObj [("type", Json.str "string")])])],
      Json.mkObj [
        ("name", Json.str "Employee"),
        ("subclass_of", Json.str "Person"),
        ("keys", Json.arr #[Json.str "name"]),
        ("properties", Json.mkObj [("name", Json.mkObj [("type", Json.str "string")]), ("title", Json.mkObj [("type", Json.str "string")])])]]),
    ("relation_types", Json.arr #[])]
  let pgInh1 := (Json.mkObj [
    ("schema", schInh),
    ("entities", Json.arr #[fcEnt "e1" "Employee" [("name", "Alex"), ("title", "CTO")] "Alex CTO"]),
    ("relations", Json.arr #[])]).compress
  let pgInh2 := (Json.mkObj [
    ("schema", schInh),
    ("entities", Json.arr #[fcEnt "p1" "Person" [("name", "Alex"), ("title", "VP")] "Alex VP"]),
    ("relations", Json.arr #[])]).compress
  let d3 ← mkWs "mol73-inherit" [
    ("ontologies/a/f1.json", pgInh1),
    ("ontologies/a/f2.json", pgInh2)]
  let o3 ← check d3
  let fcs3 := jArr o3.json "fact_conflicts"
  ensure (fcs3.size == 1) s!"inherit: expected 1 fact_conflict (Employee.title vs Person.title), got {fcs3.size}: {Json.arr fcs3 |>.compress}"
  -- 4. unmapped property in factsOnly mode is reported in unread
  let pgMissing := (Json.mkObj [
    ("schema", sch),
    ("entities", Json.arr #[fcEnt "e1" "Employee" [("name", "Alex"), ("ghostProp", "X")] "Alex ghost"]),
    ("relations", Json.arr #[])]).compress
  let d4 ← mkWs "mol73-rdf-unread" [
    ("ontologies/a/o.ttl", ttl "http://a.org/"),
    ("ontologies/a/facts.json", pgMissing)]
  let ws4 ← loadWorkspace d4
  let some onto4 := ws4.ontos.find? (·.name == "a") | throw "mol73-rdf-unread: onto a not found"
  ensure (onto4.unread.any fun u => (u.splitOn "ghostProp").length > 1)
    s!"expected unread to mention ghostProp, got {onto4.unread}"
  return "rdfschema (2), rdfsame (2), inherit (1), and unmapped factsOnly property unread verified"

/-! ## MOL-177: auto-ontology-mcp `export_ontology` documents (`auto-ontology-mcp/v1`) -/

def aomDoc (terms : Array Json) (extra : List (String × Json) := []) : String :=
  (Json.mkObj ([("format", Json.str "auto-ontology-mcp/v1"), ("exported_at", Json.str "2026-12-21T00:00:00+00:00"),
    ("datasource", Json.mkObj [("name", Json.str "t"), ("dialect", Json.null), ("url", Json.null), ("description", Json.null)]),
    ("tables", Json.arr #[]), ("relationships", Json.arr #[]), ("terms", Json.arr terms),
    ("glossary", Json.arr #[]), ("example_queries", Json.arr #[]), ("term_relations", Json.arr #[])] ++ extra)).compress

def aomTerm (n : String) (extra : List (String × Json) := []) : Json :=
  Json.mkObj ([("name", Json.str n), ("table", Json.null), ("status", Json.str "draft"), ("description", Json.null),
    ("synonyms", Json.arr #[]), ("columns", Json.arr #[]), ("sql_attributes", Json.arr #[])] ++ extra)

def testContractAomExport : TestM String := do
  let dir ← mkWs "contract-aom-export" []
  IO.FS.createDirAll (dir / "ontologies" / "store")
  IO.FS.writeFile (dir / "ontologies" / "store" / "export_ontology.v1.relational.json")
    (← IO.FS.readFile (("contracts" : System.FilePath) / "auto-ontology-mcp" / "export_ontology.v1.relational.json"))
  let ws ← loadWorkspace dir
  let some o := ws.ontos[0]? | throw "the contract copy was not read"
  ensure (o.style == "auto-ontology-mcp") s!"style {o.style}"
  let classes := o.terms.filter fun i => (ws.sig.term i).kind.isClass
  -- counted from the file by hand: 10 terms; 13 relationships, one rejected and one
  -- from product_tags (a table with no term), so 11 joins of dom, rng and maxCard 1
  ensure (classes.size == 10) s!"expected 10 terms, read {classes.size}"
  ensure (o.rules.size == 33) s!"expected 33 rules, read {o.rules.size}"
  ensure (o.unread.size == 1 && (o.unread[0]!.splitOn "product_tags").length > 1) s!"unread: {o.unread}"
  let some emp := ws.sig.lookup "urn:meta-ontology:store/Employee" | throw "no Employee"
  ensure ((ws.sig.labelKeys.getD emp #[]).contains (nameKey "Sales Rep")) "the synonym Sales Rep is not a name of Employee"
  let a ← analyze ws
  ensure (!a.ctx.broken.contains "store") "the contract copy contradicts itself"
  return s!"{classes.size} terms, {o.rules.size} rules, {o.unread.size} unread, consistent"

def testAomExportConflict : TestM String := do
  let doc := aomDoc #[aomTerm "Cat" [("ontology", Json.mkObj [("subclass_of", Json.str "Animal"),
      ("disjoint_with", Json.arr #[Json.str "Animal"])])], aomTerm "Animal"]
    [("known_entities", Json.arr #[Json.mkObj [("type", Json.str "Cat"), ("name", Json.str "Tom"),
      ("aliases", Json.arr #[]), ("keys", Json.mkObj [("name", Json.str "Tom")])]])]
  let d ← mkWs "aom-export-conflict" [("ontologies/s/export.json", doc)]
  let ws ← loadWorkspace d
  let some o := ws.ontos[0]? | throw "the document was not read"
  ensure (o.style == "auto-ontology-mcp") s!"style {o.style}"
  let a ← analyze ws
  ensure (a.ctx.broken.contains "s") s!"subclass_of and disjoint_with on one type did not contradict ({o.rules.size} rules)"
  let out ← check d
  ensure (out.items.any (·.kind == .selfContra)) "check gave no contradiction item"
  return s!"Cat below and disjoint from Animal: contradiction found over {o.rules.size} rules"

def testAomExportUnknownKeys : TestM String := do
  let doc := aomDoc #[aomTerm "Cat" [("ontology", Json.mkObj [("subclass_of", Json.str "Animal"), ("future_rule", Json.num 1)]),
      ("future_field", Json.str "x")], aomTerm "Animal"]
    [("future_section", Json.mkObj [("a", Json.num 1)])]
  let d ← mkWs "aom-export-unknown" [("ontologies/s/export.json", doc)]
  let ws ← loadWorkspace d
  let some o := ws.ontos[0]? | throw "the document with unknown keys was not read"
  let some cat := ws.sig.lookup "urn:meta-ontology:s/Cat" | throw "no Cat"
  let some animal := ws.sig.lookup "urn:meta-ontology:s/Animal" | throw "no Animal"
  ensure (o.rules.any (·.rule == .sub cat animal)) s!"Cat below Animal not read: {o.rules.size} rules"
  ensure (o.unread.isEmpty && o.unreadFiles.isEmpty) s!"unread: {o.unread} {o.unreadFiles}"
  return "unknown keys passed over; the rule is read"

/-! ## MOL-80: Ontology Anything `different_from` and other constraint kinds -/

def isDiffInd (rr : RuleRec) : Bool := match rr.rule with | .diffInd .. => true | _ => false

def oaConstraints (rep : Json) : Array Json :=
  jArr (rep.getObjValD "ontology_anything_schema") "constraints"

def testContractDifferentFrom : TestM String := do
  let dir ← mkWs "contract-different-from" []
  IO.FS.createDirAll (dir / "ontologies" / "p")
  IO.FS.writeFile (dir / "ontologies" / "p" / "property_graph.json")
    (← IO.FS.readFile (("contracts" : System.FilePath) / "ontology-anything" / "different_from.example.json"))
  let ws ← loadWorkspace dir
  let some o := ws.ontos[0]? | throw "the contract copy was not read"
  ensure (!o.unread.any fun u => (u.splitOn "constraint different_from").length > 1) s!"different_from left unread: {o.unread}"
  let diffs := o.rules.filter isDiffInd
  ensure (diffs.size == 1) s!"expected one diffInd rule, got {diffs.size}"
  -- the members are the individuals of the two entities, keyed by name
  let some alex := ws.sig.inds.get? "key:Alex Chen" | throw "no individual for the entity Alex Chen"
  let some chen := ws.sig.inds.get? "key:Chen" | throw "no individual for the entity Chen"
  ensure (diffs[0]!.rule == .diffInd alex chen || diffs[0]!.rule == .diffInd chen alex)
    s!"the diffInd rule is not between the two entities: {repr diffs[0]!.rule}"
  let a ← analyze ws
  ensure (!a.ctx.broken.contains "p") "the contract copy contradicts itself"
  let sch := oaConstraints (runConceptsReport a)
  let some dc := sch.find? (jStr · "kind" == some "different_from") | throw s!"export lost different_from: {Json.arr sch |>.compress}"
  ensure (jStr dc "target" == some "Person") s!"different_from target: {dc.compress}"
  let ms := (jArr (dc.getObjValD "params") "members").filterMap (·.getStr?.toOption)
  ensure (ms.qsort (· < ·) == #["Alex Chen", "Chen"]) s!"different_from members: {ms}"
  ensure (sch.any fun c => jStr c "kind" == some "unique" && jStr c "target" == some "Person.name")
    s!"export lost the key as unique: {Json.arr sch |>.compress}"
  let ets := jArr ((runConceptsReport a).getObjValD "ontology_anything_schema") "entity_types"
  ensure (ets.any (jStr · "name" == some "Person")) "Person, which carries the constraints, is not in entity_types"
  return s!"1 diffInd rule between the two entities; export writes {sch.size} constraints back"

def testPropertyGraphConstraintKinds : TestM String := do
  let ty (n : String) (ps : List String) := Json.mkObj [("name", Json.str n), ("keys", Json.arr #[Json.str "name"]),
    ("properties", Json.mkObj (ps.map fun p => (p, Json.mkObj [("type", Json.str "string")])))]
  let rel (n s t : String) := Json.mkObj [("name", Json.str n), ("source", Json.str s), ("target", Json.str t)]
  let con (k t : String) (ps : List (String × Json)) := Json.mkObj [("kind", Json.str k), ("target", Json.str t), ("params", Json.mkObj ps)]
  let num (n : Nat) := Json.num n
  let sch := Json.mkObj [
    ("entity_types", Json.arr #[ty "Agent" ["name", "email", "level", "code"], ty "Team" ["name"],
      Json.mkObj [("name", Json.str "Lead"), ("subclass_of", Json.str "Agent"), ("properties", Json.mkObj [])]]),
    ("relation_types", Json.arr #[rel "MEMBER_OF" "Agent" "Team", rel "MENTORS" "Agent" "Agent"]),
    ("constraints", Json.arr #[
      con "required" "Agent.email" [],
      con "required" "Agent" [("property", Json.str "code")],
      con "cardinality" "MEMBER_OF" [("cardinality", Json.str "many_to_one")],
      con "relation_count" "Team" [("relation", Json.str "MEMBER_OF"), ("min", num 1), ("max", num 3)],
      con "relation_count" "Agent" [("relation", Json.str "MENTORS"), ("min", num 1), ("direction", Json.str "in")],
      con "relation_count" "Agent" [("relation", Json.str "MENTORS"), ("max", num 2), ("class", Json.str "Lead")],
      con "enum" "Agent.level" [("values", Json.arr #[Json.str "a"])],
      con "range" "Agent.level" [("min", num 1)],
      con "pattern" "Agent.code" [("pattern", Json.str "^[A-Z]+$")],
      con "different_from" "Ghost" [("members", Json.arr #[Json.str "A", Json.str "B"])],
      con "different_from" "Agent" [("members", Json.arr #[Json.str "Kim", Json.str "kim."])],
      con "different_from" "Agent" [("members", Json.arr #[Json.str "Kim", Json.str "Lee", Json.str "Park"])]])]
  let ent (id t n : String) := Json.mkObj [("id", Json.str id), ("type", Json.str t), ("properties", Json.mkObj [("name", Json.str n)])]
  let pg := (Json.mkObj [("schema", sch),
    ("entities", Json.arr #[ent "e1" "Lead" "KIM", ent "e2" "Agent" "Lee", ent "t1" "Team" "Core"]),
    ("relations", Json.arr #[])]).compress
  let dir ← mkWs "pg-constraint-kinds" [("ontologies/g/pg.json", pg)]
  let ws ← loadWorkspace dir
  let some o := ws.ontos[0]? | throw "not read"
  let id (n : String) : Nat := (ws.sig.lookup s!"urn:meta-ontology:g/{n}").getD 999999
  let has (r : Rule) : Bool := o.rules.any (·.rule == r)
  ensure (has (.minCard (id "Agent") (id "Agent.email") 1)) "required Agent.email is not minCard 1"
  ensure (has (.minCard (id "Agent") (id "Agent.code") 1)) "required with params.property is not minCard 1"
  ensure (has (.maxCard (id "Agent") (id "MEMBER_OF") 1)) "cardinality many_to_one constraint is not maxCard 1"
  ensure (has (.minCard (id "Team") (id "MEMBER_OF") 1) && has (.maxCard (id "Team") (id "MEMBER_OF") 3))
    "relation_count out is not minCard/maxCard"
  let un (frag : String) : Bool := o.unread.any fun u => (u.splitOn frag).length > 1
  for frag in ["constraint enum", "constraint range", "constraint pattern", "MENTORS in", "qualified by Lead",
      "Ghost: constraint different_from", "fewer than two distinct members"] do
    ensure (un frag) s!"expected '{frag}' in unread: {o.unread}"
  ensure (!un "constraint required" && !un "constraint cardinality") s!"a read kind is listed unread: {o.unread}"
  -- Kim (the Lead entity KIM, a subtype), Lee (an entity), Park (no entity: a named individual)
  let diffs := o.rules.filter isDiffInd
  ensure (diffs.size == 3) s!"expected 3 diffInd pairs for Kim, Lee, Park, got {diffs.size}"
  let some kim := ws.sig.inds.get? "key:KIM" | throw "no individual for KIM"
  let some park := ws.sig.inds.get? "key:Park" | throw "Park has no named individual"
  ensure (has (.diffInd kim park)) "Kim is not the Lead entity KIM"
  ensure (has (.isA park (id "Agent"))) "the named individual Park is not an Agent"
  return s!"required, cardinality and relation_count out read; {o.unread.size} kinds left unread with reasons"

def testDifferentFromConflicts : TestM String := do
  -- 1. same key value: the two members are one individual, so the ontology contradicts itself
  let sch := Json.mkObj [
    ("entity_types", Json.arr #[Json.mkObj [("name", Json.str "Person"), ("keys", Json.arr #[Json.str "email"]),
      ("properties", Json.mkObj [("name", Json.mkObj [("type", Json.str "string")]), ("email", Json.mkObj [("type", Json.str "string")])])]]),
    ("relation_types", Json.arr #[]),
    ("constraints", Json.arr #[Json.mkObj [("kind", Json.str "different_from"), ("target", Json.str "Person"),
      ("params", Json.mkObj [("members", Json.arr #[Json.str "Alex Chen", Json.str "Chen"])])]])]
  let pg := (Json.mkObj [("schema", sch), ("entities", Json.arr #[
      fcEnt "e1" "Person" [("name", "Alex Chen"), ("email", "a@x.org")] "Alex Chen a@x.org",
      fcEnt "e2" "Person" [("name", "Chen"), ("email", "a@x.org")] "Chen a@x.org"]),
    ("relations", Json.arr #[])]).compress
  let d1 ← mkWs "diff-from-same-key" [("ontologies/p/pg.json", pg)]
  let o1 ← check d1
  let some it := o1.items.find? (·.kind == .selfContra) | throw "same key value for two different_from members: no self-contradiction"
  ensure (it.rules.any isDiffInd) "the contradiction does not use the different_from rule"
  let rs := (it.rules.map (·.rule)).toList
  ensure ((judge rs .incons).isProved) "judge does not prove the contradiction"
  ensure ((prove rs .incons).isSome) "no kernel-checkable proof of the contradiction"
  -- 2. another ontology's functional relation joins the two members: a fact conflict that
  --    the different_from rule proves on this data, not under the unique-name assumption
  let schA := (fcSchema [("Company", [("name", "string")]), ("Person", [("name", "string")])]
      [("CEO", "Company", "Person", "many_to_one")]).setObjVal! "constraints"
    (Json.arr #[Json.mkObj [("kind", Json.str "different_from"), ("target", Json.str "Person"),
      ("params", Json.mkObj [("members", Json.arr #[Json.str "Alex Chen", Json.str "Chen"])])]])
  let schB := fcSchema [("Company", [("name", "string")]), ("Person", [("name", "string")])]
      [("CEO", "Company", "Person", "many_to_one")]
  let pgFor (sch : Json) (who : String) := (Json.mkObj [("schema", sch), ("entities", Json.arr #[
      fcEnt "c1" "Company" [("name", "Acme")] "Acme", fcEnt "p1" "Person" [("name", who)] who]),
    ("relations", Json.arr #[fcRel "r1" "CEO" "c1" "p1" s!"Acme CEO {who}"])]).compress
  let mkRun (tag : String) (a : Json) := do
    let d ← mkWs s!"diff-from-fc-{tag}" [("ontologies/a/pg.json", pgFor a "Alex Chen"), ("ontologies/b/pg.json", pgFor schB "Chen")]
    check d
  let withC ← mkRun "on" schA
  let withoutC ← mkRun "off" schB
  let fcOf (o : Out) : TestM Json := do
    let fcs := jArr o.json "fact_conflicts"
    let some fc := fcs.find? (jStr · "kind" == some "relation") | throw s!"no relation fact conflict: {Json.arr fcs |>.compress}"
    pure fc
  let fcOn ← fcOf withC
  let fcOff ← fcOf withoutC
  ensure (jStr fcOn "scope" == some "this data") s!"with different_from the conflict should hold on this data: {fcOn.compress}"
  ensure ((((jStr fcOff "scope").getD "").splitOn "UNA").length > 1) s!"without it the conflict needs UNA: {fcOff.compress}"
  ensure ((jArr fcOn "rules").any fun r => jStr r "from" == some "a" && jStr (r.getObjValD "rule") "kind" == some "diffInd")
    s!"the conflict does not cite ontology a's different_from rule: {fcOn.compress}"
  return s!"same key: self-contradiction proved from {it.rules.size} rules; cross-ontology CEO conflict holds on this data"

/-! ## MOL-116: Ontology Anything contract 1.3 (relation characteristics, fact status) -/

def readContract (file : String) : IO String :=
  IO.FS.readFile (("contracts" : System.FilePath) / "ontology-anything" / file)

/-- A shared thing is independent only when both groups typed it independently. -/
def testGraphCaseActors : TestM String := do
  let graph (group : String) (actor : Option String) (mixed : Bool) : TestM String := do
    let raw ← IO.FS.readFile s!"demo/trilogy/names/ontologies/{group}/property_graph.json"
    let .ok j := Json.parse raw | throw s!"invalid {group} graph"
    let ents := (jArr j "entities").mapIdx fun i e =>
      let by_ := if mixed && i == 0 then some "source" else actor
      match by_ with
      | some who => e.setObjVal! "by" (Json.str who)
      | none => e
    return (j.setObjVal! "entities" (Json.arr ents)).compress
  for (tag, left, right, mixed, ai) in [
      ("original", none, none, false, false), ("source", some "source", some "source", false, false),
      ("ai", some "ai:fixture", some "ai:fixture", false, true),
      ("one-side", some "source", some "ai:fixture", false, true),
      ("shared-source", some "ai:fixture", some "ai:fixture", true, false)] do
    let dir ← mkWs ("pg-actor-" ++ tag) [("ontologies/group-a/pg.json", ← graph "group-a" left mixed),
      ("ontologies/group-b/pg.json", ← graph "group-b" right mixed)]
    let o ← check dir
    let some row := row? o "group-a:직원" "group-b:사원" | throw s!"{tag}: missing mapping"
    ensure (row.getObjValD "cases_typed_by_ai" == Json.bool ai) s!"{tag}: {row.compress}"
    ensure (jStr row "status" == some (if ai then "unconfirmed" else "match")) s!"{tag}: {row.compress}"
    if ai then ensure (jStr row "reason" == some "cases_not_independent") s!"{tag}: {row.compress}"
  return "entity typing reaches mapping independence on both sides"

/-- Read the OWL input, its OA extraction and the exported schema through the same checks. -/
def testGraphSelfRules : TestM String := do
  let ttl := "@prefix : <https://example.test/onto#> .
@prefix owl: <http://www.w3.org/2002/07/owl#> .
@prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> .
:Person a owl:Class ; owl:equivalentClass [ a owl:Restriction ; owl:onProperty :knows ; owl:hasSelf true ] .
:knows a owl:ObjectProperty, owl:ReflexiveProperty ; rdfs:domain :Person ; rdfs:range :Person .
:assists a owl:ObjectProperty ; rdfs:subPropertyOf [ owl:inverseOf :knows ] ; rdfs:domain :Person ; rdfs:range :Person .
"
  let mut pg ← readContract "self.example.json"
  for (tag, rel) in [("owl", "knows"), ("pg", "KNOWS"), ("export", "KNOWS")] do
    let file := if tag == "owl" then ("ontologies/a/rules.ttl", ttl) else ("ontologies/a/pg.json", pg)
    let ws ← loadWorkspace (← mkWs ("self-contract-" ++ tag) [file])
    let o := ws.ontos[0]!
    ensure o.unread.isEmpty s!"{tag}: {o.unread}"
    let findId (n : String) := o.terms.find? fun t => (ws.sig.term t).name == n
    let some k := findId "Person" | throw s!"{tag}: missing Person"
    let some r := findId rel | throw s!"{tag}: missing {rel}"
    let rules := o.rules.toList.map (·.rule)
    if tag != "owl" then
      let some child := findId "ASSISTS" | throw s!"{tag}: missing ASSISTS"
      let some aux := findId "_aux:inv:KNOWS" | throw s!"{tag}: missing inverse relation"
      ensure (rules.contains (.inv aux r) || rules.contains (.inv r aux)) s!"{tag}: missing inverse_of"
      for expected in [Rule.refl r, .self k r, .selfRev k r, .subProp child aux] do
        ensure (rules.contains expected) s!"{tag}: missing {repr expected}"
    ensure (judge (.irrefl r :: .isA 0 k :: rules) .incons).isProved s!"{tag}: expected contradiction"
    if tag == "pg" then
      let schema := (runConceptsReport (← analyze ws)).getObjValD "ontology_anything_schema"
      pg := (Json.mkObj [("schema", schema), ("entities", Json.arr #[]), ("relations", Json.arr #[])]).compress
  return "OWL, extracted graph and exported schema preserve the same three rules"

/-- The real OA 4f80d7d4 output: every relation characteristic is read as the rule
`Syntax.lean` gives it, none is left unread, and the export writes them all back. -/
def testContractRelationCharacteristics : TestM String := do
  let dir ← mkWs "contract-relation-characteristics" [("ontologies/kin/property_graph.json", ← readContract "relation_characteristics.example.json")]
  let ws ← loadWorkspace dir
  let some o := ws.ontos[0]? | throw "the contract copy was not read"
  let id (n : String) : Nat := (ws.sig.lookup s!"urn:meta-ontology:kin/{n}").getD 999999
  let has (r : Rule) : Bool := o.rules.any (·.rule == r)
  ensure (o.unread.isEmpty) s!"unread: {o.unread}"
  ensure (has (.inv (id "HAS_PARENT") (id "HAS_CHILD"))) "inverse_of is not inv"
  ensure (has (.symm (id "KNOWS"))) "symmetric is not symm"
  ensure (has (.trans (id "ANCESTOR_OF"))) "transitive is not trans"
  ensure (has (.disjProp (id "HAS_PARENT") (id "HAS_SPOUSE"))) "relation disjoint_with is not disjProp"
  ensure (has (.chain (id "HAS_PARENT") (id "HAS_BROTHER") (id "HAS_UNCLE"))) "a two-link chain is not one chain rule"
  -- asymmetric: irreflexive, and no pair shared with an internal inverse
  let some q := ws.sig.lookup ("_aux:inv:" ++ iriKey "urn:meta-ontology:kin/HAS_PARENT") | throw "no internal inverse for asymmetric HAS_PARENT"
  ensure (ws.sig.isAux q) "the inverse of HAS_PARENT is not internal"
  ensure (has (.irrefl (id "HAS_PARENT")) && has (.inv q (id "HAS_PARENT")) && has (.disjProp (id "HAS_PARENT") q))
    "asymmetric is not irrefl + inv + disjProp"
  -- the alias `chain`, three links: HAS_PARENT ∘ aux ⊑ HAS_GREAT_UNCLE, HAS_PARENT ∘ HAS_BROTHER ⊑ aux
  let auxOf (rr : RuleRec) : Option Nat := match rr.rule with
    | .chain p c r => if p == id "HAS_PARENT" && r == id "HAS_GREAT_UNCLE" then some c else none
    | _ => none
  let some aux := o.rules.findSome? auxOf | throw "the three-link chain has no rule ending at HAS_GREAT_UNCLE"
  ensure (ws.sig.isAux aux && has (.chain (id "HAS_PARENT") (id "HAS_BROTHER") aux)) "the three-link chain is not split by an internal link"
  let a ← analyze ws
  ensure (!a.ctx.broken.contains "kin") "the contract copy contradicts itself"
  let sch := (runConceptsReport a).getObjValD "ontology_anything_schema"
  let cs := jArr sch "constraints"
  let hasC (k t : String) := cs.any fun c => jStr c "kind" == some k && jStr c "target" == some t
  for (k, t) in [("symmetric", "KNOWS"), ("transitive", "ANCESTOR_OF"), ("asymmetric", "HAS_PARENT"),
      ("property_chain", "HAS_UNCLE"), ("property_chain", "HAS_GREAT_UNCLE")] do
    ensure (hasC k t) s!"export lost {k} {t}: {Json.arr cs |>.compress}"
  let some inv := cs.find? (jStr · "kind" == some "inverse_of") | throw "export lost inverse_of"
  ensure (jStr inv "target" == some "HAS_CHILD" && jStr (inv.getObjValD "params") "relation" == some "HAS_PARENT") s!"inverse_of: {inv.compress}"
  let some gu := cs.find? (jStr · "target" == some "HAS_GREAT_UNCLE") | throw "no chain for HAS_GREAT_UNCLE"
  ensure (jStrs (gu.getObjValD "params") "chain" == #["HAS_PARENT", "HAS_PARENT", "HAS_BROTHER"]) s!"great-uncle chain: {gu.compress}"
  let some hp := (jArr sch "relation_types").find? (jStr · "name" == some "HAS_PARENT") | throw "no HAS_PARENT relation type"
  ensure (jStrs hp "disjoint_with" == #["HAS_SPOUSE"]) s!"export lost disjoint_with: {hp.compress}"
  return s!"5 kinds and disjoint_with read with 0 unread; export writes {cs.size} constraints back"

/-- Characteristics on made-up outputs: aliases, unknown names kept as unread lines,
`one_to_many` as a bound on an internal inverse, and the contradictions they make. -/
def testRelationCharacteristicsSoundness : TestM String := do
  let con (k t : String) (ps : List (String × Json)) := Json.mkObj [("kind", Json.str k), ("target", Json.str t), ("params", Json.mkObj ps)]
  let pgOf (rels : List (String × String × String × String)) (cs : Array Json) (edges : List (String × String × String)) (dis : List (String × String) := []) : String :=
    let sch := (fcSchema [("Person", [("name", "string")]), ("Team", [("name", "string")])] rels).setObjVal! "constraints" (Json.arr cs)
    let sch := sch.setObjVal! "relation_types" (Json.arr ((jArr sch "relation_types").map fun r =>
      match dis.find? (some ·.1 == jStr r "name") with
      | some (_, d) => r.setObjVal! "disjoint_with" (Json.arr #[Json.str d])
      | none => r))
    let ents := #[fcEnt "a" "Person" [("name", Json.str "Ann")] "Ann", fcEnt "b" "Person" [("name", Json.str "Bo")] "Bo",
      fcEnt "t" "Team" [("name", Json.str "Core")] "Core"]
    let es := edges.toArray.mapIdx fun i (r, x, y) => fcRel s!"r{i}" r x y s!"{x} {r} {y}"
    (Json.mkObj [("schema", sch), ("entities", Json.arr ents), ("relations", Json.arr es)]).compress
  let pp (n : String) (card : String := "") := (n, "Person", "Person", card)
  -- 1. aliases as OA parses them; unknown names stay unread lines
  let d1 ← mkWs "relchar-aliases" [("ontologies/g/pg.json", pgOf
    [pp "KNOWS", pp "ANCESTOR_OF", pp "PARENT", pp "CHILD", ("LEADS", "Person", "Team", "one_to_many")]
    #[con "inverse" "CHILD" [("relation", Json.str "PARENT")], con "Transitive" "ANCESTOR_OF" [],
      con "inverseOf" "KNOWS" [("relation", Json.str "GHOST")], con "symmetric" "NOPE" [],
      con "property_chain" "KNOWS" [("chain", Json.arr #[Json.str "PARENT", Json.str "GHOST"])],
      con "reflexive" "Person" [], con "self" "KNOWS" [("relation", Json.str "KNOWS")],
      con "self_rev" "Person" []] [] [("KNOWS", "PHANTOM")])]
  let ws ← loadWorkspace d1
  let some o := ws.ontos[0]? | throw "not read"
  let id (n : String) : Nat := (ws.sig.lookup s!"urn:meta-ontology:g/{n}").getD 999999
  let has (r : Rule) : Bool := o.rules.any (·.rule == r)
  ensure (has (.inv (id "CHILD") (id "PARENT"))) "the alias inverse is not read"
  ensure (has (.trans (id "ANCESTOR_OF"))) "the alias Transitive is not read"
  let un (frag : String) : Bool := o.unread.any fun u => (u.splitOn frag).length > 1
  for frag in ["KNOWS: constraint inverseOf (unknown relation", "NOPE: constraint symmetric (not a relation type",
      "KNOWS: constraint property_chain (unknown relation", "Person: constraint reflexive", "KNOWS: constraint self (unknown", "Person: constraint self_rev (unknown",
      "KNOWS: disjoint with PHANTOM, which is not a relation type"] do
    ensure (un frag) s!"expected '{frag}' in unread: {o.unread}"
  -- one_to_many: each Team has at most one LEADS source, read through an internal inverse
  ensure (!un "has at most one") s!"one_to_many still unread: {o.unread}"
  let some q := ws.sig.lookup ("_aux:inv:" ++ iriKey "urn:meta-ontology:g/LEADS") | throw "no inverse of LEADS"
  ensure (has (.inv q (id "LEADS")) && has (.maxCard (id "Team") q 1)) "one_to_many is not inv + maxCard 1 on the target"
  -- 2. symmetric + asymmetric with one KNOWS pair: the ontology contradicts itself, provably
  let d2 ← mkWs "relchar-sym-asym" [("ontologies/g/pg.json", pgOf [pp "KNOWS"]
    #[con "symmetric" "KNOWS" [], con "asymmetric" "KNOWS" []] [("KNOWS", "a", "b")])]
  let o2 ← check d2
  let some it := o2.items.find? (·.kind == .selfContra) | throw "symmetric + asymmetric with a pair: no self-contradiction"
  let rs := (it.rules.map (·.rule)).toList
  ensure ((judge rs .incons).isProved) "judge does not prove symmetric + asymmetric inconsistent"
  ensure ((prove rs .incons).isSome) "no kernel-checkable proof for symmetric + asymmetric"
  -- 3. asymmetric alone: one direction is fine; both directions break it in the
  --    closed-world check (the facts as given), and the rules stay consistent
  let cv (o : Out) : Nat := ((o.json.getObjValD "summary").getObjValAs? Nat "constraint_violations").toOption.getD 0
  let asym (tag : String) (es : List (String × String × String)) : TestM Out := do
    let d ← mkWs s!"relchar-asym-{tag}" [("ontologies/g/pg.json", pgOf [pp "PARENT"] #[con "asymmetric" "PARENT" []] es)]
    check d
  let one ← asym "one" [("PARENT", "a", "b")]
  ensure (cv one == 0 && !one.items.any (·.kind == .selfContra)) s!"an asymmetric relation one way: {cv one} violations"
  let both ← asym "both" [("PARENT", "a", "b"), ("PARENT", "b", "a")]
  ensure (cv both == 2) s!"an asymmetric relation both ways: {cv both} violations, expected 2 (one per end)"
  -- 4. relation disjoint_with: the same pair in both relations breaks it
  let dis (tag : String) (es : List (String × String × String)) : TestM Out := do
    let d ← mkWs s!"relchar-disjoint-{tag}" [("ontologies/g/pg.json", pgOf [pp "PARENT", pp "SPOUSE"] #[] es [("PARENT", "SPOUSE")])]
    check d
  ensure (cv (← dis "same" [("PARENT", "a", "b"), ("SPOUSE", "a", "b")]) == 1) "a pair in two disjoint relations is not a violation"
  ensure (cv (← dis "apart" [("PARENT", "a", "b"), ("SPOUSE", "b", "a")]) == 0) "different pairs in two disjoint relations break disjoint_with"
  return s!"aliases read, {o.unread.size} unknown parts unread with reasons; sym+asym proved inconsistent from {rs.length} rules"

/-- Contract 1.3 `status`: superseded and retracted facts, and relations ending at a
retracted entity, are left out of the closed-world check, cardinality and fact
conflicts, counted in the report; an output without `status` reads as before. -/
def testFactStatus : TestM String := do
  let text ← readContract "fact_status.example.json"
  let some j := (Json.parse text).toOption | throw "the contract copy is not JSON"
  let strip (j : Json) : Json :=
    let clean (xs : Array Json) := xs.map fun x => match x with
      | .obj kvs => Json.obj (kvs.erase "status" |>.erase "retracted_reason")
      | other => other
    (j.setObjVal! "entities" (Json.arr (clean (jArr j "entities")))).setObjVal! "relations" (Json.arr (clean (jArr j "relations")))
  let run (tag : String) (body : String) : TestM Json := do
    let d ← mkWs s!"fact-status-{tag}" [("ontologies/g/property_graph.json", body)]
    pure (← check d).json
  let cv (r : Json) : Option Nat := ((r.getObjValD "summary").getObjValAs? Nat "constraint_violations").toOption
  let with_ ← run "with" text
  let without ← run "without" (strip j).compress
  ensure (cv with_ == some 0) s!"with status: {cv with_} violations"
  ensure ((cv without).getD 0 ≥ 1) s!"without status: {cv without} violations"
  let some og := (jArr with_ "ontologies")[0]? | throw "no ontology"
  let rf := og.getObjValD "retired_facts"
  let n (k : String) : Option Nat := (rf.getObjValAs? Nat k).toOption
  ensure (n "entities" == some 1 && n "relations" == some 1 && n "relations_with_retired_end" == some 1)
    s!"retired_facts: {rf.compress}"
  let some og2 := (jArr without "ontologies")[0]? | throw "no ontology"
  ensure (og2.getObjValD "retired_facts" == .null) "an output without status reports retired_facts"
  -- a superseded edge no longer breaks many_to_one, nor makes a fact conflict with another source
  let sch := fcSchema [("Person", [("name", "string")]), ("City", [("name", "string")])] [("LIVES_IN", "Person", "City", "many_to_one")]
  let pg (rels : Array Json) := (Json.mkObj [("schema", sch), ("entities", Json.arr #[
      fcEnt "ann" "Person" [("name", Json.str "Ann")] "Ann", fcEnt "s" "City" [("name", Json.str "Seoul")] "Seoul",
      fcEnt "b" "City" [("name", Json.str "Busan")] "Busan"]), ("relations", Json.arr rels)]).compress
  let old (st : Bool) := let r := fcRel "r1" "LIVES_IN" "ann" "s" "Ann lives in Seoul"
    if st then r.setObjVal! "status" (Json.str "superseded") else r
  let now := fcRel "r2" "LIVES_IN" "ann" "b" "Ann lives in Busan"
  let one ← run "seoul-superseded" (pg #[old true, now])
  ensure (cv one == some 0) s!"a superseded LIVES_IN edge still breaks many_to_one: {cv one}"
  let two ← run "seoul-current" (pg #[old false, now])
  ensure (cv two == some 1) s!"two current LIVES_IN edges: {cv two} violations, expected 1"
  let fcRun (tag : String) (st : Bool) : TestM Nat := do
    let d ← mkWs s!"fact-status-fc-{tag}" [("ontologies/a/pg.json", pg #[old st]), ("ontologies/b/pg.json", pg #[now])]
    pure (jArr (← check d).json "fact_conflicts").size
  ensure ((← fcRun "on" true) == 0) "a superseded fact still conflicts with another source"
  ensure ((← fcRun "off" false) ≥ 1) "two current different cities make no fact conflict"
  return "fact_status: 0 violations with status, 1+ without; retired 1 entity, 1 relation, 1 relation with a retired end"

/-- Rule S of `DataRule` (`bench/realdata/match-rules.md` Part 4): AI-typed cases alone
never downgrade a 'same' proposal. `Tests/data/ai-cases-disagree`: an AI put w3 in
a:Author and not in b:Writer, so the decision weakens a:Author / b:Writer to broader;
the report keeps it 'same', unconfirmed (`ai_cases_disagree`, `ai_cases_suggest`
broader), not residual and not exported. `Tests/data/human-cases-disagree`: the same
things typed by a person: a difference, exported. `Tests/data/ai-cases-refuted`: the AI
cases disagree too, but a:Author disjoint a:Paper, b:Writer under b:Document and a
person's a:Paper = b:Document refute 'same' without them: discarded, as before. -/
def testAiCasesDisagree : TestM String := do
  let wr ← workRoot
  let run (name : String) : TestM (Json × String × Json) := do
    let out := wr / s!"acd-{name}"
    let o ← IO.Process.output { cmd := toolBin,
                                args := #["check", s!"Tests/data/{name}", "--out", out.toString, "--no-kernel", "--lang", "en"] }
    ensure (o.exitCode ≤ 1 && !crashed o.stderr) s!"{name}: check exit {o.exitCode}: {o.stderr}"
    let exp := out / "export.json"
    let (eCode, eErr) ← runTool #["export", "--to", "auto-ontology-mcp", "--report", (out / "report.json").toString, "-o", exp.toString]
    ensure (eCode == 0 && !crashed eErr) s!"{name}: export exit {eCode}: {eErr}"
    return (← readJsonFile (out / "report.json"), ← IO.FS.readFile (out / "report.md"), ← readJsonFile exp)
  let rowOf (j : Json) : TestM Json := do
    let some r := (jArr j "mappings").find? fun r => jStr r "source" == some "a:Author" && jStr r "target" == some "b:Writer"
      | throw s!"no row for a:Author / b:Writer: {(jArr j "mappings").map (·.compress)}"
    return r
  let exported (e : Json) : Bool :=
    (jArr e "term_relations").any fun t => jStr t "name" == some "Writer" && jStr t "target" == some "Author"
  -- AI-typed cases alone: unconfirmed 'same', not exported
  let (ja, mda, ea) ← run "ai-cases-disagree"
  let ra ← rowOf ja
  ensure (jStr ra "relation" == some "same" && jStr ra "status" == some "unconfirmed" &&
          jStr ra "reason" == some "ai_cases_disagree" && jBool ra "residual" == some false &&
          jBool ra "ai_cases_only" == some true && jStr ra "ai_cases_suggest" == some "broader")
    s!"AI-typed disagreement: {ra.compress}"
  ensure ((mda.splitOn "Downgraded only by AI-typed cases (1)").length == 2) s!"report.md has no line for the AI-typed disagreement"
  ensure (!exported ea) s!"the AI-typed disagreement was exported: {(jArr ea "term_relations").map (·.compress)}"
  -- typed by a person: a difference, exported, as before
  let (jh, mdh, eh) ← run "human-cases-disagree"
  let rh ← rowOf jh
  ensure (jStr rh "relation" == some "broader" && jStr rh "status" == some "difference" &&
          rh.getObjValD "ai_cases_only" == Json.null && rh.getObjValD "ai_cases_suggest" == Json.null)
    s!"person-typed disagreement: {rh.compress}"
  ensure ((mdh.splitOn "Downgraded only by AI-typed cases").length == 1) s!"person-typed: report.md lists an AI-typed disagreement"
  ensure (exported eh) s!"person-typed: the difference was not exported"
  -- refuted without the AI-typed cases: discarded, as before
  let (jr, _, er) ← run "ai-cases-refuted"
  let rr ← rowOf jr
  ensure (jStr rr "status" == some "discarded" && jStr rr "reason" == some "refuted" &&
          rr.getObjValD "ai_cases_only" == Json.null) s!"refuted without AI-typed cases: {rr.compress}"
  ensure (!(jArr er "term_relations").any fun t => jStr t "name" == some "Writer" && jStr t "target" == some "Author")
    s!"the refuted proposal was exported"
  return "AI-typed: same, unconfirmed (ai_cases_disagree, suggests broader), not exported; person-typed: difference, exported; refuted without AI-typed cases: discarded"

/-! ## Runner -/

/-! ## Closed-world constraints (MOL-93) -/

/-- The fixtures of `Tests/data/closed-world`: a SHACL shop and an Ontology
Anything output, each breaking its constraints; `closed-world-ok` fixes them. -/
def testClosedWorldFixtures : TestM String := do
  let wr ← workRoot
  let run (name : String) : TestM (UInt32 × Json × String) := do
    let out := wr / s!"cw-{name}"
    let (code, err) ← runTool #["check", s!"Tests/data/{name}", "--out", out.toString, "--no-kernel", "--lang", "en"]
    ensure (!crashed err) s!"{name}: crashed: {err}"
    let j ← readJsonFile (out / "report.json")
    return (code, j, ← IO.FS.readFile (out / "report.md"))
  let (codeBad, bad, md) ← run "closed-world"
  let (codeOk, ok, mdOk) ← run "closed-world-ok"
  let vs := jArr bad "constraint_violations"
  let kinds := (vs.filterMap (jStr · "kind")).toList.eraseDups
  for k in ["min_count", "max_count", "class", "datatype", "in"] do
    ensure (kinds.contains k) s!"no {k} violation: {kinds}"
  ensure (vs.size == 6) s!"expected 6 violations, got {vs.size}: {vs.map (·.compress)}"
  ensure (vs.any fun v => jStr v "file" == some "property_graph.json" && jStr v "kind" == some "min_count"
    && jStr v "focus" == some "Employee Ben Cho") "Ontology Anything required not reported"
  ensure (vs.any fun v => jStr v "kind" == some "class" && jStr v "value" == some "http://shop.test/widget")
    "sh:class did not catch the product placed as a customer"
  ensure (((bad.getObjValD "summary").getObjValAs? Nat "constraint_violations").toOption == some 6) "summary count"
  ensure ((jArr ok "constraint_violations").size == 0) s!"closed-world-ok: {(jArr ok "constraint_violations").map (·.compress)}"
  ensure (((ok.getObjValD "summary").getObjValAs? Nat "constraint_violations").toOption == some 0) "ok summary count"
  -- a break of a constraint is not a contradiction: the exit code stays 0, no ontology is set aside
  ensure (codeBad == 0 && codeOk == 0) s!"exit codes {codeBad} {codeOk}"
  ensure ((jArr bad "ontologies").all fun o => jBool o "contradicts_itself" == some false) "an ontology was set aside"
  ensure ((md.splitOn "## Constraint violations (6)").length == 2) "report.md has no constraint section"
  ensure ((mdOk.splitOn "## Constraint violations").length == 1) "report.md of the fixed data lists violations"
  let sec := ((md.splitOn "## Constraint violations (6)")[1]!.splitOn "\n## ")[0]!
  for f in forbidden do
    ensure ((sec.splitOn f).length == 1) s!"constraint section uses {f}"
  return s!"{vs.size} violations ({", ".intercalate kinds}), 0 after the fix, exit code 0"

/-- Required properties, `NOT NULL`, cardinalities and SHACL counts are marked
as constraints; OWL cardinality restrictions stay inference rules; a SHACL
value constraint becomes no rule. -/
def testConstraintMarks : TestM String := do
  let shapes := "@prefix sh: <http://www.w3.org/ns/shacl#> .\n@prefix ex: <http://c.test/> .\n" ++
    "ex:S a sh:NodeShape ; sh:targetClass ex:A ; sh:property [ sh:path ex:p ; sh:minCount 1 ; sh:maxCount 2 ; sh:class ex:B ] .\n" ++
    "ex:T a sh:NodeShape ; sh:targetClass ex:A ; sh:property [ sh:path [ ex:p ex:q ] ; sh:minCount 1 ] ; sh:pattern \"\\\\p{L}\" .\n"
  let owlT := ntFile ([owlClass (iri "http://o.test/A"), objProp (iri "http://o.test/p")] ++
    cardRestr (iri "http://o.test/A") (iri "http://o.test/p") "minCardinality" 1 "r1")
  let js := "{\"$schema\": \"https://json-schema.org/draft/2020-12/schema\", \"title\": \"Order\", \"type\": \"object\", " ++
    "\"properties\": {\"status\": {\"type\": \"string\"}}, \"required\": [\"status\"]}"
  let sql := "CREATE TABLE Customer (\n  id INT PRIMARY KEY,\n  email VARCHAR(255) NOT NULL\n);\n"
  let dir ← mkWs "constraint-marks" [("ontologies/sh/shapes.ttl", shapes), ("ontologies/ow/o.nt", owlT),
    ("ontologies/js/schema.json", js), ("ontologies/sq/schema.sql", sql)]
  let ws ← loadWorkspace dir
  let get (n : String) : TestM Onto := match ws.ontos.find? (·.name == n) with
    | some o => pure o | none => throw s!"{n} not read"
  let isCard (r : Rule) : Bool := match r with | .minCard .. | .maxCard .. => true | _ => false
  for n in ["sh", "js", "sq"] do
    let o ← get n
    let cards := o.rules.filter (isCard ·.rule)
    ensure (!cards.isEmpty && cards.all fun r => o.useOf r.rule == .constraint) s!"{n}: cardinality rules not marked as constraints"
  let ow ← get "ow"
  ensure (ow.rules.any fun r => isCard r.rule && ow.useOf r.rule == .inference) "OWL minCardinality marked as a constraint"
  let sh ← get "sh"
  ensure (sh.rules.all fun r => match r.rule with | .minCard .. => true | .isA .. | .edge .. | .attr .. => false | _ => true)
    "a shape became an individual"
  ensure (!sh.rules.any fun r => match r.rule with | .allVal .. | .rng .. | .maxCard .. => true | _ => false)
    "sh:class or sh:maxCount became an inference rule"
  ensure (sh.unread.contains "shacl: sh:path (not a path) (1): not checked") s!"bad path not in unread: {sh.unread}"
  ensure (sh.unread.contains "shacl: sh:pattern (syntax not read) (1): not checked") s!"\\p pattern not in unread: {sh.unread}"
  return s!"constraints marked in SHACL, JSON Schema and SQL; OWL stays inference; unread: {sh.unread.size}"

/-- The closed-world check on facts written in code: each kind of break, and
`sh:class` never satisfied by a class the data does not state. -/
def testClosedWorldCheck : TestM String := do
  let I (s : String) : CW.Val := .iri s!"http://x.test/{s}"
  let L (s : String) : CW.Val := .lit s (CW.xsdNs ++ "string") ""
  let ty (a b : String) : CW.Fact := { s := I a, p := CW.rdfType, o := I b }
  let pv (a p : String) (v : CW.Val) : CW.Fact := { s := I a, p := s!"http://x.test/{p}", o := v }
  let g : CW.Graph := [ty "a" "C", ty "b" "C", ty "c" "D", { s := I "D", p := CW.subClassOf, o := I "C" },
    pv "a" "name" (L "A"), pv "b" "name" (L "B1"), pv "b" "name" (L "B2"), pv "a" "knows" (I "b"),
    pv "c" "knows" (I "z")]
  let shape (comps : List CW.Comp) (p : String) : CW.Shape :=
    { targets := [.cls (I "C")], path := some (.fwd s!"http://x.test/{p}"), comps := comps }
  let vs := CW.violations g [shape [.minCount 1, .maxCount 1] "name", shape [.each (.cls (I "C"))] "knows"]
  let got := vs.map fun v => (compKind v.comp, cwText v.focus)
  let want := [("max_count", "http://x.test/b"), ("min_count", "http://x.test/c"), ("class", "http://x.test/c")]
  ensure (got.length == want.length && want.all (got.contains ·)) s!"violations {got}"
  ensure (CW.violations g [shape [.minCount 0] "name"]).isEmpty "minCount 0 broke"
  return s!"{vs.length} breaks found, subclass instances targeted"

/-- Recursive paths, `sh:xone`, qualified shapes, `sh:lessThan`, `sh:pattern`
and comparisons of dates, on facts written in code: each judged as SHACL says
(W3C tests path/, node/xone-duplicate, property/qualifiedMinCountDisjoint-001,
property/lessThan-001, node/minInclusive-002). -/
def testClosedWorldNewParts : TestM String := do
  let I (s : String) : CW.Val := .iri s!"http://x.test/{s}"
  let P (s : String) : String := s!"http://x.test/{s}"
  let e (a p b : String) : CW.Fact := { s := I a, p := P p, o := I b }
  let ty (a b : String) : CW.Fact := { s := I a, p := CW.rdfType, o := I b }
  let num (n : String) : CW.Val := .lit n (CW.xsdNs ++ "integer") ""
  let dt (t : String) : CW.Val := .lit t (CW.xsdNs ++ "dateTime") ""
  -- paths: a -p-> b -p-> c -q-> d
  let g : CW.Graph := [e "a" "p" "b", e "b" "p" "c", e "c" "q" "d"]
  let vals (f : String) (q : CW.Path) : List String :=
    ((CW.values g (I f) (some q)).map cwText).mergeSort (· ≤ ·)
  let names (xs : List String) : List String := (xs.map fun x => s!"http://x.test/{x}").mergeSort (· ≤ ·)
  let p := CW.Path.fwd (P "p")
  let q := CW.Path.fwd (P "q")
  let cases : List (String × String × CW.Path × List String) := [
    ("zeroOrMore keeps the start", "a", .zeroOrMore p, ["a", "b", "c"]),
    ("oneOrMore", "a", .oneOrMore p, ["b", "c"]),
    ("zeroOrOne", "a", .zeroOrOne p, ["a", "b"]),
    ("sequence", "b", .seq p q, ["d"]),
    ("alternative", "c", .alt q (.inv p), ["b", "d"]),
    ("inverse of a sequence", "d", .inv (.seq p q), ["b"]),
    ("inverse of zeroOrMore", "c", .inv (.zeroOrMore p), ["a", "b", "c"]),
    ("zeroOrMore of an inverse", "c", .zeroOrMore (.inv p), ["a", "b", "c"]),
    ("sequence with a repetition", "a", .seq (.zeroOrMore p) q, ["d"]),
    ("nothing reached", "d", .oneOrMore p, [])]
  for (what, f, path, want) in cases do
    ensure (vals f path == names want) s!"{what}: {vals f path}"
  -- xone, a shape listed twice counting twice
  let gx : CW.Graph := [ty "i" "C1", ty "j" "C1", ty "j" "C2", ty "k" "C1", ty "k" "C3"]
  let xs : List CW.Shape := [
    { targets := [.cls (I "C1")], comps := [.xone [1, 1]] },
    { comps := [.each (.cls (I "C2"))] }]
  let fx := ((CW.violations gx xs).map (cwText ·.focus)).mergeSort (· ≤ ·)
  ensure (fx == names ["i", "j", "k"]) s!"xone (s2 s2): {fx}"
  let xs2 : List CW.Shape := [
    { targets := [.cls (I "C1")], comps := [.xone [1, 2]] },
    { comps := [.each (.cls (I "C2"))] }, { comps := [.each (.cls (I "C3"))] }]
  let fx2 := ((CW.violations gx xs2).map (cwText ·.focus)).mergeSort (· ≤ ·)
  ensure (fx2 == names ["i"]) s!"xone (C2 C3): {fx2}"
  -- qualified shapes: a digit that is both finger and thumb counts for neither when disjoint
  let gq : CW.Graph := [ty "h1" "Hand", e "h1" "digit" "ft", ty "ft" "Finger", ty "ft" "Thumb",
    ty "h2" "Hand", e "h2" "digit" "f", e "h2" "digit" "t", ty "f" "Finger", ty "t" "Thumb"]
  let qs (disj : Bool) : List CW.Shape := [
    { targets := [.cls (I "Hand")], props := [1, 2] },
    { path := some (.fwd (P "digit")), comps := [.qualMax 3 (if disj then [4] else []) 4] },
    { path := some (.fwd (P "digit")), comps := [.qualMin 4 (if disj then [3] else []) 1] },
    { comps := [.each (.cls (I "Finger"))] }, { comps := [.each (.cls (I "Thumb"))] }]
  let fq := (CW.violations gq (qs true)).map fun v => (cwText v.focus, compKind v.comp)
  ensure (fq == [("http://x.test/h1", "qualified_min_count")]) s!"qualified disjoint: {fq}"
  ensure (CW.violations gq (qs false)).isEmpty "qualified, not disjoint, should conform"
  let s0 : CW.Shape := { targets := [.cls (I "Hand")], path := some (.fwd (P "digit")), comps := [.qualMax 3 [] 0] }
  let s3 : CW.Shape := { comps := [.each (.cls (I "Finger"))] }
  let fq2 := CW.violations gq [s0, default, default, s3]
  ensure (fq2.length == 2) s!"qualifiedMaxCount 0: {fq2.length}"
  -- lessThan and lessThanOrEquals, with values that cannot be compared
  let gl : CW.Graph := [
    { s := I "r1", p := P "p1", o := num "4" }, { s := I "r1", p := P "p2", o := num "4" },
    { s := I "r2", p := P "p1", o := num "3" }, { s := I "r2", p := P "p2", o := num "5" },
    { s := I "r3", p := P "p1", o := num "1" }, { s := I "r3", p := P "p2", o := .lit "a" (CW.xsdNs ++ "string") "" },
    { s := I "r4", p := P "p1", o := .lit "a" (CW.xsdNs ++ "string") "" },
    { s := I "r4", p := P "p2", o := .lit "b" (CW.xsdNs ++ "string") "" }]
  let lt (orEq : Bool) : List String :=
    let sh : CW.Shape := { targets := [.subjectsOf (P "p1")], path := some (.fwd (P "p1")), comps := [.lessThan (P "p2") orEq] }
    ((CW.violations gl [sh]).map (cwText ·.focus)).mergeSort (· ≤ ·)
  ensure (lt false == names ["r1", "r3"]) s!"lessThan: {lt false}"
  ensure (lt true == names ["r3"]) s!"lessThanOrEquals: {lt true}"
  -- dates: a time without a zone lies within fourteen hours of any zone
  let bound := dt "2002-10-10T12:00:00-05:00"
  let ok (v : CW.Val) : Bool := CW.cmpOk .minIncl bound v
  let dcases : List (String × Bool) := [("2002-10-10T12:00:00-05:00", true), ("2002-10-10T12:00:01-05:00", true),
    ("2002-10-09T12:00:00-05:00", false), ("2002-10-10T12:00:00", false), ("2002-10-10T20:00:00", false),
    ("2002-10-11T12:00:00", true), ("2002-10-10T17:00:00Z", true), ("2002-10-10T16:59:59.5Z", false)]
  for (v, want) in dcases do
    ensure (ok (dt v) == want) s!"minInclusive {v}: {ok (dt v)}"
  ensure (!ok (I "x") && !ok (num "5")) "an IRI or a number compared with a date"
  ensure (CW.cmpOk .maxExcl (.lit "b" (CW.xsdNs ++ "string") "") (.lit "a" (CW.xsdNs ++ "string") ""))
    "strings compare by code point"
  ensure (CW.cmpOk .minIncl (.lit "1.5E1" (CW.xsdNs ++ "double") "") (num "15")) "1.5E1 <= 15"
  -- patterns (XPath fn:matches: a search unless anchored)
  let m (pat flags txt : String) : Option Bool := (RX.compile pat flags).map (·.test txt)
  let pcases : List (String × String × String × Option Bool) := [
    ("^[2-8][0-9]*$", "", "20000123", some true), ("^[2-8][0-9]*$", "", "9", some false),
    ("Aldi", "i", "aLdI", some true), ("Aldi", "", "aLdI", some false), ("Joh", "", "Hi Joh", some true),
    ("^\\d{3}-\\d{2}-\\d{4}$", "", "123-45-6789", some true), ("^\\d{3}-\\d{2}-\\d{4}$", "", "987-65-432A", some false),
    ("^(ab|c)+$", "", "abcab", some true), ("^(ab|c)+$", "", "abca", some false), ("^a.c$", "", "a\nc", some false),
    ("^a.c$", "s", "a\nc", some true), ("^b$", "m", "a\nb", some true), ("^b$", "", "a\nb", some false),
    ("a b", "x", "ab", some true), ("a.b", "q", "axb", some false), ("^a{2,3}$", "", "aaaa", some false),
    ("[^a-c]", "", "abc", some false), ("\\p{L}", "", "a", none), ("(a", "", "a", none), ("a", "z", "a", none)]
  for (pat, fl, txt, want) in pcases do
    ensure (m pat fl txt == want) s!"pattern {pat} /{fl} on {txt}: {m pat fl txt}"
  return s!"{cases.length} paths, xone, qualified, lessThan, {dcases.length} dates, {pcases.length} patterns"

/-- The SHACL reader on the new parts: list paths, alternatives and
repetitions, `sh:pattern` with `sh:flags`, qualified shapes with their
siblings, `sh:xone`, `sh:lessThan` and date bounds, all checked and none unread. -/
def testShaclReaderNewParts : TestM String := do
  let ttl := "@prefix sh: <http://www.w3.org/ns/shacl#> .\n@prefix ex: <http://r.test/> .\n" ++
    "@prefix rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#> .\n" ++
    "@prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> .\n@prefix xsd: <http://www.w3.org/2001/XMLSchema#> .\n" ++
    "ex:Sub rdfs:subClassOf ex:Person .\n" ++
    "ex:good a ex:Sub ; ex:code \"AB-12\" ; ex:start \"2020-01-01\"^^xsd:date ; ex:end \"2021-01-01\"^^xsd:date ; ex:part ex:f , ex:t .\n" ++
    "ex:bad a ex:Animal ; ex:code \"ab12\" ; ex:start \"2022-01-01\"^^xsd:date ; ex:end \"2021-01-01\"^^xsd:date ; ex:part ex:ft .\n" ++
    "ex:f a ex:F . ex:t a ex:T . ex:ft a ex:F , ex:T .\n" ++
    "ex:S a sh:NodeShape ; sh:targetNode ex:good , ex:bad ;\n" ++
    "  sh:property [ sh:path ( rdf:type [ sh:zeroOrMorePath rdfs:subClassOf ] ) ; sh:hasValue ex:Person ] ;\n" ++
    "  sh:property [ sh:path [ sh:alternativePath ( ex:code [ sh:inversePath ex:none ] ) ] ; sh:pattern \"^[a-z]{2}-\\\\d+$\" ; sh:flags \"i\" ] ;\n" ++
    "  sh:property [ sh:path ex:start ; sh:lessThan ex:end ; sh:minInclusive \"2019-06-01\"^^xsd:date ] ;\n" ++
    "  sh:property [ sh:path ex:part ; sh:qualifiedValueShape [ sh:class ex:F ] ; sh:qualifiedMinCount 1 ; sh:qualifiedValueShapesDisjoint true ] ;\n" ++
    "  sh:property [ sh:path ex:part ; sh:qualifiedValueShape [ sh:class ex:T ] ; sh:qualifiedMinCount 1 ; sh:qualifiedValueShapesDisjoint true ] ;\n" ++
    "  sh:xone ( [ sh:class ex:Sub ] [ sh:class ex:Animal ] ) .\n"
  let dir ← mkWs "shacl-new-parts" [("ontologies/sh/shapes.ttl", ttl)]
  let ws ← loadWorkspace dir
  let some o := ws.ontos.find? (·.name == "sh") | throw "sh not read"
  ensure (!o.unread.any (·.startsWith "shacl: ")) s!"unread: {o.unread}"
  let vs := checkConstraints ws.ontos
  let got := (vs.map fun v => (v.focus, v.kind)).toList.eraseDups.mergeSort fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 ≤ b.2)
  let want := [("http://r.test/bad", "has_value"), ("http://r.test/bad", "less_than"), ("http://r.test/bad", "pattern"),
    ("http://r.test/bad", "qualified_min_count")]
  ensure (got == want) s!"violations {got}"
  ensure (vs.any fun v => v.kind == "has_value" && v.path == "http://www.w3.org/1999/02/22-rdf-syntax-ns#type/(http://www.w3.org/2000/01/rdf-schema#subClassOf)*")
    s!"path text: {vs.map (·.path)}"
  return s!"{vs.size} violations of {want.length} kinds, 0 unread"

/-! ## Kernel proofs of the closed-world check (MOL-96) -/

/-- The SHACL shop and the Ontology Anything output, checked with the kernel:
the theorem that states the whole list of breaks passes, every break is a
kernel proof with its witness, and the fixed data has a `Conforms` theorem. -/
def testClosedWorldKernelList : TestM String := do
  let wr ← workRoot
  let run (name : String) : TestM (Json × String × String) := do
    let out := wr / s!"cwk-{name}"
    let (_, err) ← runTool #["check", s!"Tests/data/{name}", "--out", out.toString, "--lang", "en"]
    ensure (!crashed err) s!"{name}: crashed: {err}"
    return (← readJsonFile (out / "report.json"), ← IO.FS.readFile (out / "proofs" / "Proofs.lean"),
            ← IO.FS.readFile (out / "report.md"))
  let (bad, pf, md) ← run "closed-world"
  let (ok, pfOk, mdOk) ← run "closed-world-ok"
  let vs := jArr bad "constraint_violations"
  ensure (vs.size == 6) s!"expected 6 violations, got {vs.size}"
  for v in vs do
    ensure (jStr v "level" == some "kernel proof") s!"not kernel-proved: {v.compress}"
    let w := v.getObjValD "witness"
    let thm := (jStr w "theorem").getD ""
    ensure (!thm.isEmpty && (pf.splitOn s!"theorem {thm} : CW.BreakAt").length == 2) s!"no located theorem {thm}"
  let srcs := jArr bad "closed_world"
  ensure (srcs.size == 2 && srcs.all fun x => jStr x "level" == some "kernel proof" && jBool x "conforms" == some false)
    s!"closed_world: {srcs.map (·.compress)}"
  ensure ((pf.splitOn "theorem cw_shop_0_0_list : CW.violations").length == 2) "no list theorem for the shop"
  ensure ((pf.splitOn "theorem cw_shop_0_0 : ¬ CW.Conforms").length == 2) "no verdict theorem for the shop"
  let okSrcs := jArr ok "closed_world"
  ensure (okSrcs.size == 2 && okSrcs.all fun x => jStr x "level" == some "kernel proof" && jBool x "conforms" == some true)
    s!"closed-world-ok: {okSrcs.map (·.compress)}"
  ensure ((pfOk.splitOn "theorem cw_shop_0_0 : CW.Conforms").length == 2) "no Conforms theorem for the fixed shop"
  ensure ((md.splitOn "none missing and none extra").length == 3) "report.md does not say the list was kernel-checked"
  ensure ((mdOk.splitOn "## Constraints kept").length == 2) "report.md of the fixed data has no kept section"
  -- witnesses of value breaks point at the fact that carries the value
  let withFact := vs.filter fun v => match (v.getObjValD "witness").getObjVal? "fact" with
    | .ok (.num _) => true | _ => false
  ensure (withFact.size == 3) s!"facts in witnesses: {withFact.size}"
  return s!"6 breaks kernel-proved by list and by witness ({withFact.size} with a fact), 2 sources conform after the fix"

/-- A witness changed by one position, or a list with one break dropped, is
refused by the kernel. -/
def testClosedWorldWitnessTamper : TestM String := do
  let wr ← workRoot
  let out := wr / "cwk-tamper"
  let (_, err) ← runTool #["check", "Tests/data/closed-world", "--out", out.toString, "--lang", "en"]
  ensure (!crashed err) s!"crashed: {err}"
  let pf ← IO.FS.readFile (out / "proofs" / "Proofs.lean")
  let j ← readJsonFile (out / "report.json")
  let v := (jArr j "constraint_violations").find? fun v =>
    match (v.getObjValD "witness").getObjVal? "fact" with | .ok (.num _) => true | _ => false
  let some v := v | throw "no witness with a fact"
  let w := v.getObjValD "witness"
  let n := ((w.getObjValAs? Nat "fact").toOption).getD 0
  let thm := (jStr w "theorem").getD ""
  -- keep the definitions, then one tampered copy of the located theorem and of the list theorem
  let head := (pf.splitOn "set_option maxRecDepth 100000 in\ntheorem cw_shop_0_0_list")[0]!
  let some loc := (pf.splitOn "\n\n").find? (fun b => (b.splitOn s!"theorem {thm} :").length == 2)
    | throw s!"{thm} not in Proofs.lean"
  let some lst := (pf.splitOn "\n\n").find? (fun b => (b.splitOn "theorem cw_shop_0_0_list :").length == 2)
    | throw "list theorem not in Proofs.lean"
  let badLoc := (loc.replace s!"(some {n})" s!"(some {n + 1})").replace s!"theorem {thm} :" "theorem tampered_witness :"
  ensure (badLoc != loc) "witness not changed"
  -- the list without its last break
  let body := (lst.splitOn " = [")[1]!
  let items := ((body.splitOn "] :=")[0]!).splitOn "}, {"
  ensure (items.length ≥ 2) "list too short to drop a break"
  let shorter := "}, {".intercalate (items.take (items.length - 1)) ++ (if items.length > 1 then "}" else "")
  let badList := ((lst.splitOn " = [")[0]! ++ " = [" ++ shorter ++ "] :=" ++ ((body.splitOn "] :=")[1]!)).replace
    "theorem cw_shop_0_0_list :" "theorem tampered_list :"
  let file := out / "Tampered.lean"
  -- the same frame with the theorems as written passes, so a refusal is the tampering's
  IO.FS.writeFile file (head ++ loc ++ "\n\n" ++ lst ++ "\n")
  let p0 ← IO.Process.output { cmd := "lake", args := #["env", "lean", file.toString] }
  ensure (p0.exitCode == 0) s!"untampered frame failed: {p0.stdout}{p0.stderr}"
  for (nm, src) in [("witness", badLoc), ("list", badList)] do
    IO.FS.writeFile file (head ++ src ++ "\n")
    let p ← IO.Process.output { cmd := "lake", args := #["env", "lean", file.toString] }
    ensure (p.exitCode != 0) s!"tampered {nm} was accepted"
    ensure (((p.stdout ++ p.stderr).splitOn "error").length > 1) s!"tampered {nm}: no error printed"
  return s!"witness of {thm} moved to fact {n + 1} and a list without one break: both refused by the kernel"

/-- The axiom audit: Lean exits with 0 on a theorem that uses `sorry` or a
declared axiom, but only the theorem on the three standard axioms counts. -/
def testKernelAxiomAudit : TestM String := do
  let wr ← workRoot
  let dir := wr / "axiom-audit"
  IO.FS.createDirAll dir
  let gap := "sor" ++ "ry"
  let src := "import MetaOntology\nopen MetaOntology\n\n" ++
    "theorem audit_good : CW.violations [] [] = [] :=\n  by decide +kernel\n\n" ++
    s!"theorem audit_gap : CW.Conforms [] [] :=\n  {gap}\n\n" ++
    "ax" ++ "iom audit_ax : 1 = 2\n\ntheorem audit_extra : (1 : Nat) = 2 :=\n  audit_ax\n\n"
  let some root ← toolRoot | throw "tool folder not found"
  -- `.error` (Lean gave no result) fails the test through the lift of `Except`
  let (ok, audit) ← checkWithLean root (dir / "Proofs.lean") src
  ensure (ok.contains "audit_good") "the sound theorem was refused"
  ensure (!ok.contains "audit_gap" && !ok.contains "audit_extra") s!"a theorem off the standard axioms passed: {ok.toList}"
  ensure (audit.audited == 3) s!"audited {audit.audited}"
  ensure (audit.refused.any fun (n, axs) => n == "audit_gap" && axs.contains "sorryAx") s!"refused: {repr audit.refused}"
  ensure (audit.refused.any fun (n, axs) => n == "audit_extra" && axs.contains "audit_ax") s!"refused: {repr audit.refused}"
  -- a theorem Lean printed nothing for is refused too
  let (ok2, audit2) := auditAxioms "theorem a : True := trivial\n" ""
  ensure (ok2.isEmpty && audit2.refused.size == 1) "a theorem with no #print axioms line passed"
  let written ← IO.FS.readFile (dir / "Proofs.lean")
  ensure ((written.splitOn "#print axioms").length == 4) "Proofs.lean has no #print axioms line per theorem"
  return s!"sound theorem kept; {gap} and a declared axiom refused although Lean exited with 0; unprinted refused"

/-- `minimal_of_check` theorems are emitted into `Proofs.lean`, checked by the
Lean kernel and axiom-audited on `demo` and `Tests/data/minimality`, setting
`summary.kernel.minimality` and each item's `minimality_level`. -/
def testKernelMinimalityProofs : TestM String := do
  -- 1. `demo`: 11 items, all proved minimal and checked by the Lean kernel
  let (_, demoRep) ← runDemoCheck
  let demoProofs ← IO.FS.readFile ((← demoOut) / "proofs" / "Proofs.lean")
  let dk := demoRep.getObjValD "summary" |>.getObjValD "kernel"
  let dMin := (dk.getObjValAs? Nat "minimality").toOption.getD 0
  let dProved := (dk.getObjValAs? Nat "proved").toOption.getD 0
  let dRefuted := (dk.getObjValAs? Nat "refuted").toOption.getD 0
  let dCons := (dk.getObjValAs? Nat "consistent").toOption.getD 0
  let dChecked := (dk.getObjValAs? Nat "checked").toOption.getD 0
  let dAudited := (dk.getObjValD "axioms" |>.getObjValAs? Nat "audited").toOption.getD 0
  let dRefused := jArr (dk.getObjValD "axioms") "refused"
  let demoItems := jArr demoRep "items"
  ensure (demoItems.size == 11 && dMin == 11) s!"demo minimality kernel count {dMin} for {demoItems.size} items"
  ensure (dChecked == dProved + dRefuted + dCons + dMin && dAudited == dChecked && dRefused.isEmpty)
    s!"demo kernel summary mismatch: {dk.compress}"
  ensure ((demoProofs.splitOn "minimal_of_check").length - 1 == 11)
    s!"expected 11 minimal_of_check theorems in demo Proofs.lean"
  for it in demoItems do
    let id := (jStr it "id").getD ""
    ensure (jStr it "minimality" == some "proved") s!"demo item {id} minimality not proved"
    ensure (jStr it "minimality_level" == some "kernel proof")
      s!"demo item {id} minimality_level: {(it.getObjValD "minimality_level").compress}"
    ensure ((demoProofs.splitOn s!"theorem item_{id}_minimal : ∀ T,").length == 2)
      s!"demo Proofs.lean lacks theorem item_{id}_minimal"
  -- 2. `Tests/data/minimality`: checked end to end with the kernel on and off
  let wr ← workRoot
  let minOut := wr / "minimality-kernel-out"
  let (code, err) ← runTool #["check", "Tests/data/minimality", "--out", minOut.toString, "--lang", "en"]
  ensure (code == 0 && !crashed err) s!"Tests/data/minimality kernel check failed ({code}): {err}"
  let minRep ← readJsonFile (minOut / "report.json")
  let minProofs ← IO.FS.readFile (minOut / "proofs" / "Proofs.lean")
  let minItems := jArr minRep "items"
  ensure (minItems.size ≥ 3) s!"expected ≥ 3 items in Tests/data/minimality, got {minItems.size}"
  let mk := minRep.getObjValD "summary" |>.getObjValD "kernel"
  ensure ((mk.getObjValAs? Nat "minimality").toOption == some minItems.size)
    s!"Tests/data/minimality summary.kernel.minimality: {mk.compress}"
  ensure ((jArr (mk.getObjValD "axioms") "refused").isEmpty) s!"refused axioms: {mk.compress}"
  for it in minItems do
    let id := (jStr it "id").getD ""
    ensure (jStr it "minimality_level" == some "kernel proof")
      s!"Tests/data/minimality item {id} minimality_level: {(it.getObjValD "minimality_level").compress}"
    ensure ((minProofs.splitOn s!"theorem item_{id}_minimal : ∀ T,").length == 2)
      s!"Tests/data/minimality Proofs.lean lacks theorem item_{id}_minimal"
  -- With `--no-kernel`, proved minimality reports `"execution check"`, and unchecked reports `null`
  let noKOut := wr / "minimality-nokernel-out"
  let (codeNk, errNk) ← runTool #["check", "Tests/data/minimality", "--out", noKOut.toString, "--no-kernel", "--lang", "en"]
  ensure (codeNk == 0 && !crashed errNk) s!"--no-kernel failed ({codeNk}): {errNk}"
  let noKRep ← readJsonFile (noKOut / "report.json")
  ensure ((jArr noKRep "items").all fun it => jStr it "minimality_level" == some "execution check")
    "expected execution check for minimality_level under --no-kernel"
  let ws ← loadWorkspace "Tests/data/minimality"
  let a ← analyze ws
  let unchkItem : Item := {
    id := "unchk01", kind := .newSub, status := .unconfirmed, claim := .sub 0 1,
    case_ := { real := false, id := "c0" }, minimality := { notProved := true } }
  let rUnchk : Run := { a := a, items := #[unchkItem], lang := .en }
  ensure (((rUnchk.itemJson unchkItem).getObjValD "minimality_level") == Json.null)
    "unchecked minimality should report null minimality_level"
  return s!"demo ({dMin}/11) and Tests/data/minimality ({minItems.size}/{minItems.size}) minimal_of_check kernel proofs verified and axiom-audited"

/-- `kernelWorkOk` and `minimalityKernelOk` reject models with > 3,000 serialized
characters, rule counts > 500 (including `emptyModel`), work products > 50,000,
and minimality model lists exceeding `maxMinimalityKernelText`. -/
def testKernelWorkOkGuards : TestM String := do
  let emptyM : FinModel := { cls := [], rel := [], inds := [], units := [] }
  ensure (kernelWorkOk emptyM maxKernelRules) "emptyModel at maxKernelRules (500) should pass"
  ensure (!kernelWorkOk emptyM (maxKernelRules + 1)) "emptyModel above maxKernelRules (501) must be rejected"
  ensure (!kernelWorkOk emptyM 5000) "emptyModel at 5,000 rules must be rejected"
  -- `buildConsistencyFor` schedules a theorem at 500 connected rules, blocks at 501
  let rules500 := (Array.range 500).map fun i => Rule.sub i (i + 1)
  let rules501 := (Array.range 501).map fun i => Rule.sub i (i + 1)
  let cp500 := buildConsistencyFor "ok500" "ontology" "ok500" rules500
  let cp501 := buildConsistencyFor "big501" "ontology" "big501" rules501
  ensure (cp500.components.size == 1 && !cp500.components[0]!.leanName.isEmpty)
    "500-rule emptyModel component should schedule consistency kernel proof"
  ensure (cp501.components.size == 1 && cp501.components[0]!.leanName.isEmpty)
    "501-rule emptyModel component must not schedule consistency kernel proof"
  -- Long literal model (> 3,000 serialized characters) blocked even for 1 rule
  let longStr := String.ofList (List.replicate 3001 'x')
  let longM : FinModel := { cls := [(0, .val longStr)], rel := [], inds := [], units := [] }
  ensure (longM.toLean.length > maxWitnessText) s!"expected > {maxWitnessText} chars, got {longM.toLean.length}"
  ensure (!kernelWorkOk longM 1) "model > 3,000 chars must be rejected by kernelWorkOk"
  let shortM : FinModel := { cls := [(0, .val "short")], rel := [], inds := [], units := [] }
  ensure (kernelWorkOk shortM 1) "short literal model should pass kernelWorkOk"
  let mkRefItem (id : String) (m : FinModel) : Item := {
    id := id, kind := .newSub, status := .difference, claim := .sub 0 1,
    case_ := { real := false, id := "c" },
    verdicts := #[
      { where_ := "merged", verdict := "proved", scope := "all cases", theorem_ := theoremProved },
      { where_ := "a", verdict := "refuted", scope := "rules near these terms", theorem_ := theoremRefuted,
        rules := #[.sub 1 0], model := some m }],
    rules := #[⟨.sub 0 1, "m"⟩] }
  let srcLong := kernelSource #[mkRefItem "longref" longM]
  let srcShort := kernelSource #[mkRefItem "shortref" shortM]
  ensure ((srcLong.splitOn "refuted_sound'").length == 1) "long literal refutation should be omitted from kernelSource"
  ensure ((srcShort.splitOn "refuted_sound'").length == 2) "short literal refutation should be emitted in kernelSource"
  -- Work product guard (cls + rel + 1) * ruleCount <= 50,000
  let denseM : FinModel := { cls := (List.range 160).map fun i => (i, .node 0), rel := [], inds := [], units := [] }
  ensure (denseM.toLean.length ≤ maxWitnessText) s!"denseM length {denseM.toLean.length} exceeded {maxWitnessText}"
  ensure (kernelWorkOk denseM 300) "161 * 300 = 48,300 <= 50,000 should pass"
  ensure (!kernelWorkOk denseM 320) "161 * 320 = 51,520 > 50,000 must be rejected"
  -- `minimalityKernelOk` total countermodel text guard (> 6,000 chars across 3 models of ~2,200 chars each)
  let medM : FinModel := { cls := [(0, .val (String.ofList (List.replicate 2200 'y')))], rel := [], inds := [], units := [] }
  ensure (kernelWorkOk medM 3) "each 2,200-char model passes kernelWorkOk individually"
  let bigMinItem : Item := {
    id := "bigmin", kind := .newSub, status := .difference, claim := .sub 0 3,
    case_ := { real := false, id := "c" },
    verdicts := #[{ where_ := "merged", verdict := "proved", scope := "all cases", theorem_ := theoremProved }],
    rules := #[⟨.sub 0 1, "a"⟩, ⟨.sub 1 2, "a"⟩, ⟨.sub 2 3, "a"⟩],
    minimality := { witnesses := #[.ok medM, .ok medM, .ok medM], notProved := false } }
  ensure (!minimalityKernelOk bigMinItem) "total minimality text > 6,000 chars must be rejected"
  ensure (((kernelSource #[bigMinItem]).splitOn "minimal_of_check").length == 1)
    "kernelSource must omit minimal_of_check when minimalityKernelOk is false"
  return "blocked >500-rule emptyModel, >3,000-char literal model, >50,000 work product, and >6,000-char minimality bundle"

/-- When a generated proof batch contains a failing theorem, `runKernelWith`
isolates the failure (both via error lines and via binary split when error lines
are absent), preserves all valid kernel proofs and their axiom audits, writes a
compilable `Proofs.lean`, and stays byte-identical under `--incremental` reuse. -/
def testKernelIsolationFallback : TestM String := do
  let wr ← workRoot
  let ontoA := ntFile [owlClass (A "Person"), owlClass (A "Project"), owlClass (A "Org"),
    subOf (A "Person") (A "Org"), disjWith (A "Person") (A "Project")]
  let ontoB := ntFile [owlClass (B "Person"), owlClass (B "Project"), owlClass (B "Org"),
    subOf (B "Project") (B "Org")]
  let props := mappingsJson [("a:Person", "same", "b:Person"), ("a:Project", "same", "b:Project"), ("a:Org", "same", "b:Org")]
  let wsDir ← mkWs "kernel-isolation-ws" [("ontologies/a/a.nt", ontoA), ("ontologies/b/b.nt", ontoB), ("mappings/ai.json", props)]
  let ws ← loadWorkspace wsDir
  let a ← analyze ws
  let goodItems := buildItems a
  ensure (!goodItems.isEmpty && goodItems.all (·.minimality.proved))
    s!"expected proved items with minimality in isolation fixture, got {goodItems.size}"
  -- Inject a bogus proved item whose claim does NOT follow from its rules, so `decide +kernel` fails
  let badItem : Item := {
    id := "bad000000001", kind := .newSub, status := .difference, claim := .sub 0 1,
    case_ := { real := false, id := "cbad" },
    verdicts := #[{ where_ := "merged", verdict := "proved", scope := "all cases", theorem_ := theoremProved }],
    rules := #[⟨.sub 1 0, "a"⟩] }
  let eng := "isolation-test-engine"
  let out1 := wr / "iso-run1"
  let (kr1, passed1, failed1) ← runKernelWith a (goodItems.push badItem) out1 #[] {} eng {}
  -- Valid proofs survive; only the bad unit drops to execution check
  for it in goodItems do
    ensure (kr1.items.contains it.id) s!"valid item {it.id} lost kernel proof"
    ensure (kr1.minimality.contains it.id) s!"valid item {it.id} lost minimality kernel proof"
  ensure (!kr1.items.contains badItem.id) "failing item must not be marked kernel-proved"
  ensure (kr1.provedCount == goodItems.size && kr1.minimalityCount == goodItems.size && kr1.consistentCount > 0)
    s!"unexpected counts: proved={kr1.provedCount}, min={kr1.minimalityCount}, cons={kr1.consistentCount}"
  ensure (kr1.axioms.audited > 0 && kr1.axioms.refused.isEmpty) s!"axiom audit failed: {repr kr1.axioms}"
  ensure ((kr1.note.splitOn badItem.leanName).length > 1) s!"kernelNote did not name failing theorem: {kr1.note}"
  ensure (!passed1.isEmpty && failed1.size == 1) s!"cache keys: passed={passed1.size}, failed={failed1.size}"
  -- Written Proofs.lean must omit the bad theorem and compile cleanly on its own
  let pf1 ← IO.FS.readFile (out1 / "proofs" / "Proofs.lean")
  ensure ((pf1.splitOn badItem.leanName).length == 1) "Proofs.lean still contains failing theorem"
  ensure ((pf1.splitOn s!"theorem {goodItems[0]!.minimalLeanName} :").length == 2) "Proofs.lean missing valid minimality theorem"
  let some root ← toolRoot | throw "tool folder not found"
  let pf1Clean := (pf1.splitOn "/-! Axiom audit:")[0]!
  let (okVerify, audVerify) ← checkWithLean root (out1 / "VerifyProofs.lean") pf1Clean
  ensure (okVerify.contains goodItems[0]!.leanName && audVerify.refused.isEmpty)
    "surviving Proofs.lean did not compile cleanly with Lean"
  -- Incremental cache equivalence (`known` + `knownFailed`) when adding a new valid item
  let extraGood : Item := {
    id := "good00000002", kind := .newSub, status := .difference, claim := .sub 0 2,
    case_ := { real := false, id := "cgood2" },
    verdicts := #[{ where_ := "merged", verdict := "proved", scope := "all cases", theorem_ := theoremProved }],
    rules := #[⟨.sub 0 1, "a"⟩, ⟨.sub 1 2, "a"⟩] }
  let items2 := goodItems ++ #[badItem, extraGood]
  let outFull := wr / "iso-full2"
  let outInc := wr / "iso-inc2"
  let (krFull, pFull, fFull) ← runKernelWith a items2 outFull #[] {} eng {}
  let knownSet := passed1.foldl (·.insert ·) {}
  let failedSet := failed1.foldl (·.insert ·) {}
  let (krInc, pInc, fInc) ← runKernelWith a items2 outInc #[] knownSet eng failedSet
  ensure (pFull == pInc && fFull == fInc) "incremental passed/failed keys differ from full run"
  ensure ((← IO.FS.readBinFile (outFull / "proofs" / "Proofs.lean")) == (← IO.FS.readBinFile (outInc / "proofs" / "Proofs.lean")))
    "Proofs.lean differs between full and incremental fallback runs"
  let mkRun (kr : KernelResult) : Run :=
    { a := a, items := items2, lang := .en, kernel := kr.items, verdictKernel := kr.verdicts,
      minimality := kr.minimality, consistency := kr.consistency, kernelProved := kr.provedCount,
      kernelRefuted := kr.refutedCount, kernelConsistent := kr.consistentCount,
      minimalityCount := kr.minimalityCount, kernelNote := kr.note, axiomAudit := kr.axioms }
  ensure ((mkRun krFull).json.pretty 100 == (mkRun krInc).json.pretty 100)
    "report.json differs between full and incremental fallback runs"
  ensure ((mkRun krFull).markdown == (mkRun krInc).markdown)
    "report.md differs between full and incremental fallback runs"
  -- Binary-split fallback when Lean exits non-zero with no error line numbers (simulating OOM/crash)
  let binUnits : Array String := #[
    "theorem bin_good_0 : Entails [Rule.sub 0 1] (Claim.sub 0 1) :=\n  proved_sound' (by decide +kernel)\n\n",
    "theorem bin_good_1 : Entails [Rule.sub 1 2] (Claim.sub 1 2) :=\n  proved_sound' (by decide +kernel)\n\n",
    "theorem bin_bad_2 : Entails [Rule.sub 0 1] (Claim.sub 0 2) :=\n  proved_sound' (by decide +kernel)\n\n",
    "theorem bin_good_3 : Entails [Rule.sub 2 3] (Claim.sub 2 3) :=\n  proved_sound' (by decide +kernel)\n\n",
    "theorem bin_good_4 : Entails [Rule.sub 3 4] (Claim.sub 3 4) :=\n  proved_sound' (by decide +kernel)\n\n"]
  let crashChecker (s : String) : IO (Except (String × String) (Std.HashSet String × AxiomAudit)) := do
    match ← checkWithLeanOut root (out1 / "BinSplit.lean") s with
    | .ok r => return .ok r
    | .error (reason, _) => return .error (reason, "")
  let (pIdx, fIdx, okBin, audBin) ← checkUnitsWithIsolation crashChecker binUnits
  ensure (pIdx == #[0, 1, 3, 4] && fIdx == #[2]) s!"binary split indices: passed={pIdx}, failed={fIdx}"
  for nm in ["bin_good_0", "bin_good_1", "bin_good_3", "bin_good_4"] do
    ensure (okBin.contains nm) s!"binary split missed {nm}"
  ensure (!okBin.contains "bin_bad_2" && audBin.audited == 4 && audBin.refused.isEmpty)
    s!"binary split audit: {repr audBin}"
  -- Multiline filename regression (mission-100): four consecutive newlines in a property_graph
  -- filename must not break unit isolation or closed-world proof preservation when a minimality proof fails
  let cwPg := (Json.mkObj [
    ("schema", Json.mkObj [
      ("entity_types", Json.arr #[Json.mkObj [
        ("name", Json.str "Note"), ("keys", Json.arr #[Json.str "name"]),
        ("properties", Json.mkObj [
          ("name", Json.mkObj [("type", "string"), ("required", Json.bool true)]),
          ("tag", Json.mkObj [("type", "string"), ("required", Json.bool true)])])]]),
      ("relation_types", Json.arr #[]), ("constraints", Json.arr #[])]),
    ("entities", Json.arr #[Json.mkObj [("id", Json.str "n1"), ("type", Json.str "Note"),
      ("properties", Json.mkObj [("name", Json.str "first")])]]),
    ("relations", Json.arr #[])]).compress
  let mlDir ← mkWs "kernel-isolation-multiline" [
    ("ontologies/a/a.nt", ontoA), ("ontologies/b/b.nt", ontoB),
    ("ontologies/c/property_graph\n\n\n\n.json", cwPg), ("mappings/ai.json", props)]
  let mlWs ← loadWorkspace mlDir
  let mlA ← analyze mlWs
  let mlGood := buildItems mlA
  ensure (mlGood.size ≥ 2 && mlGood.all (·.minimality.proved))
    s!"multiline fixture expected >= 2 proved items with minimality, got {mlGood.size}"
  let brokenMinIdx := mlGood.size - 1
  let brokenTarget := mlGood[brokenMinIdx]!
  let bogusWitnesses := brokenTarget.minimality.witnesses.map fun _ =>
    (.ok { cls := [], rel := [], inds := [], units := [] } : Except NeedWhy FinModel)
  let mlItems1 := mlGood.set! brokenMinIdx { brokenTarget with minimality := { brokenTarget.minimality with witnesses := bogusWitnesses } }
  let mlOut1 := wr / "iso-ml-run1"
  let (krMl1, pMl1, fMl1) ← runKernelWith mlA mlItems1 mlOut1 #[] {} eng {}
  ensure (krMl1.provedCount == mlGood.size && krMl1.minimalityCount + 1 == mlGood.size && krMl1.closedWorld.size == 3)
    s!"multiline isolation counts: proved={krMl1.provedCount}, min={krMl1.minimalityCount}, cw={krMl1.closedWorld.size}"
  ensure (fMl1.size == 1 && !pMl1.isEmpty) s!"multiline cache keys: passed={pMl1.size}, failed={fMl1.size}"
  let pfMl1 ← IO.FS.readFile (mlOut1 / "proofs" / "Proofs.lean")
  ensure ((pfMl1.splitOn brokenTarget.minimalLeanName).length == 1) "multiline Proofs.lean kept failing minimality theorem"
  let (okMlVerify, audMlVerify) ← checkWithLean root (mlOut1 / "VerifyMlProofs.lean") ((pfMl1.splitOn "/-! Axiom audit:")[0]!)
  ensure (okMlVerify.contains brokenTarget.leanName && audMlVerify.refused.isEmpty)
    "multiline surviving Proofs.lean did not compile cleanly"
  let mlItems2 := mlItems1.push extraGood
  let mlOutFull := wr / "iso-ml-full2"
  let mlOutInc := wr / "iso-ml-inc2"
  let (krMlFull, pMlFull, fMlFull) ← runKernelWith mlA mlItems2 mlOutFull #[] {} eng {}
  let (krMlInc, pMlInc, fMlInc) ← runKernelWith mlA mlItems2 mlOutInc #[] (pMl1.foldl (·.insert ·) {}) eng (fMl1.foldl (·.insert ·) {})
  ensure (pMlFull == pMlInc && fMlFull == fMlInc && krMlFull.closedWorld == krMlInc.closedWorld)
    "multiline incremental passed/failed/closedWorld differ from full run"
  ensure ((← IO.FS.readBinFile (mlOutFull / "proofs" / "Proofs.lean")) == (← IO.FS.readBinFile (mlOutInc / "proofs" / "Proofs.lean")))
    "multiline Proofs.lean differs between full and incremental runs"
  return s!"error-line, binary-split & multiline-filename isolation kept {krFull.provedCount} proved, {krFull.minimalityCount} minimality, {krMl1.closedWorld.size} closed-world proofs; incremental byte-identical"

/-- A property graph whose file name holds four line breaks: the name goes into a
comment of `Proofs.lean`, and a blank line there once split the file into pieces
that did not make it up again, so one failing theorem dropped every kernel
result. Now the name is one line of the comment, the pieces make up the file for
any input, and only the failing minimality theorem is left out. -/
def testKernelIsolationMultilineFilename : TestM String := do
  let wr ← workRoot
  let ontoA := ntFile [owlClass (A "Person"), owlClass (A "Project"), owlClass (A "Org"),
    subOf (A "Person") (A "Org"), disjWith (A "Person") (A "Project")]
  let ontoB := ntFile [owlClass (B "Person"), owlClass (B "Project"), owlClass (B "Org"),
    subOf (B "Project") (B "Org")]
  let props := mappingsJson [("a:Person", "same", "b:Person"), ("a:Project", "same", "b:Project"), ("a:Org", "same", "b:Org")]
  let graph ← IO.FS.readFile "Tests/data/closed-world/ontologies/staff/property_graph.json"
  let pgName := "team\n\n\n\nproperty_graph.json"
  let wsDir ← mkWs "kernel-isolation-multiline-name" [("ontologies/a/a.nt", ontoA), ("ontologies/b/b.nt", ontoB),
    ("mappings/ai.json", props), (s!"ontologies/staff/{pgName}", graph)]
  let ws ← loadWorkspace wsDir
  let cws := (closedWorldSources ws.ontos).filter (·.kernelOk)
  ensure (cws.size == 1 && (cws[0]!.label.splitOn "\n\n").length > 1)
    s!"the property graph with a multi-line name was not read as a closed-world source: {cws.map (·.label)}"
  let cwThms := cws[0]!.theorems
  let a ← analyze ws
  let items := buildItems a
  ensure (items.size ≥ 2 && items.all (·.minimality.proved)) s!"expected 2 proved items with minimality, got {items.size}"
  -- one minimality theorem the kernel refuses: an empty model for every rule breaks nothing
  let empty : FinModel := { cls := [], rel := [], inds := [], units := [] }
  let bad := items[0]!
  let bad := { bad with minimality := { bad.minimality with witnesses := bad.minimality.witnesses.map fun _ => .ok empty } }
  ensure (minimalityKernelOk bad) "the tampered minimality theorem is not scheduled"
  let items := items.set! 0 bad
  let cwUnits := kernelSourceUnits #[] #[] #[] cws
  ensure (cwUnits.size == 1 && ((cwUnits[0]!.splitOn "\n")[0]!.splitOn "-/").length == 2)
    s!"the closed-world comment is not one line of one piece: {cwUnits.size} pieces"
  let eng := "multiline-test-engine"
  let out1 := wr / "iso-multiline-1"
  let (kr, passed, failed) ← runKernelWith a items out1 #[] {} eng {}
  for it in items do
    ensure (kr.items.contains it.id) s!"item {it.id} lost its kernel proof"
  ensure (!kr.minimality.contains bad.id && (items.extract 1 items.size).all (kr.minimality.contains ·.id))
    s!"minimality kernel proofs: {kr.minimality.toList}"
  ensure (cwThms.all kr.closedWorld.contains) s!"closed-world kernel proofs: {kr.closedWorld.toList} of {cwThms}"
  ensure (kr.consistentCount > 0 && kr.axioms.refused.isEmpty) s!"consistency {kr.consistentCount}, axioms {repr kr.axioms}"
  ensure (failed.size == 1 && !passed.isEmpty) s!"cache keys: passed={passed.size}, failed={failed.size}"
  let pf ← IO.FS.readFile (out1 / "proofs" / "Proofs.lean")
  ensure ((pf.splitOn s!"theorem {bad.minimalLeanName} :").length == 1) "Proofs.lean still has the failing theorem"
  ensure ((pf.splitOn s!"theorem {bad.leanName} :").length == 2) "Proofs.lean lost the entailment of the tampered item"
  -- the incremental run reuses the pieces and the known failure, and writes the same results
  let out2 := wr / "iso-multiline-2"
  let (kr2, passed2, failed2) ← runKernelWith a items out2 #[] (passed.foldl (·.insert ·) {}) eng (failed.foldl (·.insert ·) {})
  ensure (passed2 == passed && failed2 == failed) "incremental passed/failed keys differ from the full run"
  ensure (kr2.items.toList.mergeSort (· ≤ ·) == kr.items.toList.mergeSort (· ≤ ·) &&
    kr2.minimality.toList.mergeSort (· ≤ ·) == kr.minimality.toList.mergeSort (· ≤ ·) &&
    kr2.closedWorld.toList.mergeSort (· ≤ ·) == kr.closedWorld.toList.mergeSort (· ≤ ·) &&
    kr2.consistentCount == kr.consistentCount) "incremental kernel results differ from the full run"
  ensure ((← IO.FS.readBinFile (out2 / "proofs" / "Proofs.lean")) == (← IO.FS.readBinFile (out1 / "proofs" / "Proofs.lean")))
    "Proofs.lean differs between the full and the incremental run"
  -- a name that closes the comment or starts another closed-world piece stays inside its comment
  let evil := { cws[0]! with label := "x -/\n\n/-! Closed world: y\n\n\n\n/- z", ontology := "o\n\n-/" }
  let evilUnits := kernelSourceUnits #[] #[] #[] #[evil]
  let evilSrc := String.join evilUnits.toList
  ensure (evilUnits.size == 1 && (evilSrc.splitOn "/-").length == 2 && (evilSrc.splitOn "-/").length == 2 &&
    ((evilSrc.splitOn "\n")[0]!.splitOn "-/").length == 2)
    s!"a name with comment brackets split the closed-world piece: {evilUnits.size} pieces"
  return s!"{kr.provedCount} entailments, {kr.minimalityCount} minimality, {kr.closedWorld.size} closed-world kernel proofs kept; 1 failing minimality theorem left out; incremental run identical"

/-! ## Reasoner gaps (MOL-100)

Each file of `Tests/data/reasoner-gap` is a small ontology on which HermiT derives
the `# claim` lines and the engine once did not, one per inference added for it:
domain unions, complement and "no value" splits, values of a `p` value atom, facts a
value gives back through an inverse or symmetric property, self-related things,
transitive chains of values, merged functional values and complements of
existentials. The fast search (`KB`) must find each claim, and the judge must prove
it from the rules the search names, so the finding survives minimization in `check`.
A `# not` line is a claim HermiT does not derive, which the search must not find. -/

def testReasonerGaps : TestM String := do
  let dir : System.FilePath := "Tests/data/reasoner-gap"
  let files := ((← dir.readDir).map (·.fileName)).qsort (· < ·)
  ensure (files.size ≥ 10) s!"only {files.size} reasoner-gap fixtures"
  let mut n := 0
  for f in files do
    let text ← IO.FS.readFile (dir / f)
    let ext := (f.splitOn ".").getLast!
    let d ← mkWs s!"mol100-{f}" [(s!"ontologies/g/o.{ext}", text)]
    let ws ← loadWorkspace d
    let some o := ws.ontos[0]? | throw s!"{f}: no ontology"
    ensure o.unread.isEmpty s!"{f}: unread {o.unread}"
    let kb := KB.ofRules o.rules
    let id (nm : String) : TestM Nat := match o.terms.find? (fun i => (ws.sig.term i).name == nm) with
      | some i => pure i | none => throw s!"{f}: no term {nm}"
    for line in text.splitOn "\n" do
      let ws' := (line.splitOn " ").filter (· != "")
      let (claim, found, support) ← match ws' with
        | ["#", "claim", "sub", a, b] => do
          let a ← id a; let b ← id b
          let (S, clash?) := kb.closeAndClash (hyp [3 * a])
          pure (Claim.sub a b, S.contains (3 * b) && clash?.isNone, pathRules kb S (3 * b))
        | ["#", "claim", "empty", a] => do
          let a ← id a
          let (_, clash?) := kb.closeAndClash (hyp [3 * a])
          pure (Claim.empty a, clash?.isSome, clash?.getD #[])
        | ["#", "not", "sub", a, b] => do
          -- a claim HermiT does not derive: the search must not find it either
          let a ← id a; let b ← id b
          ensure (!(kb.closeAndClash (hyp [3 * a])).1.contains (3 * b)) s!"{f}: the search derives {line}"
          n := n + 1
          continue
        | _ => continue
      ensure found s!"{f}: the search misses {line}"
      let rs := (support.filterMap (kb.rules[·]?)).toList.map (·.rule)
      ensure (judgeProgressive rs claim).1.isProved s!"{f}: the judge does not prove {line} from the rules the search names"
      n := n + 1
  ensure (n ≥ 20) s!"only {n} claims checked"
  return s!"{n} claims in {files.size} ontologies: HermiT's found by the search and proved by the judge, the others not found"

/-! ## Minimal rule sets, proved by countermodels (MOL-134)

`Tests/data/minimality` is an ontology on which the depth-bounded minimization
(`confirmClaim`, all the engine before MOL-134 did) names 8 rules for "Three is
empty", two of which Lean can do without: a deeper judge proves the claim without
each. `check` must report a set in which every rule has a countermodel of the
others, so no rule of it can be left out (`minimal_of_witnesses`). Each file of
`Tests/data/minimality-rules` is a set of extension rules and a claim with the
same fault, kept as rules: a deeper depth, or the certificate search, proves the
claim without the `unneeded` rules. -/

def testMinimalityRegression : TestM String := do
  let provable (rs : List Rule) (claim : Claim) : Bool :=
    (affordableDepths rs progressiveDepths).any (fun d => (judgeWith d rs claim).isProved) || (prove rs claim).isSome
  -- the report of `check`, end to end
  let out := (← workRoot) / "minimality-out"
  let (code, err) ← runTool #["check", "Tests/data/minimality", "--out", out.toString, "--no-kernel", "--lang", "en"]
  ensure (code == 0) s!"check exited {code}: {err}"
  let jr : Except String Json ← readJsonFile (out / "report.json")
  let rep ← match jr with
    | Except.ok j => pure j
    | Except.error e => throw s!"no report: {e}"
  let items := jArr rep "items"
  ensure (items.size ≥ 3) s!"expected the three empty classes, got {items.size} items"
  let mut checkedRules := 0
  for it in items do
    let id := (jStr it "id").getD ""
    let some claim := Claim.ofJson? (it.getObjValD "claim_form") | throw s!"item {id}: no claim"
    let rs := ((jArr it "rules").filterMap fun r => Rule.ofJson? (r.getObjValD "rule")).toList
    ensure (jStr it "minimality" == some "proved") s!"item {id}: minimality {jStr it "minimality"}"
    ensure (jStr it "minimality_theorem" == some theoremMinimal) s!"item {id}: theorem {jStr it "minimality_theorem"}"
    let ms ← (jArr it "rules").toList.mapM fun r => match finModelFromJson (r.getObjValD "countermodel") with
      | .ok m => pure m
      | .error e => throw s!"item {id}: countermodel: {e}"
    ensure (minimalCheck rs claim ms) s!"item {id}: the countermodels do not check"
    ensure (provable rs claim) s!"item {id}: the reported set does not prove the claim"
    for i in [0:rs.length] do
      ensure (!provable (rs.eraseIdx i) claim) s!"item {id}: Lean still proves the claim without {(rs[i]!).toLean}"
    checkedRules := checkedRules + rs.length
  let some three := items.find? fun it => ((jStr it "claim").getD "").startsWith "Nothing can be a member of Three"
    | throw "no item for Three"
  let threeRules := (jArr three "rules").filterMap (jStr · "sentence")
  ensure (threeRules.size == 6 && !threeRules.any (·.endsWith "is transitive.") && !threeRules.any (·.startsWith "Anything with a p"))
    s!"the rules for Three: {threeRules}"
  let md ← IO.FS.readFile (out / "report.md")
  ensure ((md.splitOn "Remove any one of these rules and this item goes away (Lean proof).").length == items.size + 1)
    "report.md does not say each set is minimal"
  -- the rule-level cases
  let dir : System.FilePath := "Tests/data/minimality-rules"
  let files := (((← dir.readDir).map (·.fileName)).filter (·.endsWith ".json")).qsort (· < ·)
  ensure (files.size ≥ 2) s!"only {files.size} rule-level fixtures"
  let mut dropped := 0
  for f in files do
    let jr : Except String Json ← readJsonFile (dir / f)
    let j ← match jr with
      | Except.ok j => pure j
      | Except.error e => throw s!"{f}: {e}"
    let rules := (jArr j "rules").filterMap Rule.ofJson?
    let unneeded := (jArr j "unneeded").filterMap Rule.ofJson?
    let some claim := Claim.ofJson? (j.getObjValD "claim") | throw s!"{f}: no claim"
    ensure (rules.size == (jArr j "rules").size && !unneeded.isEmpty) s!"{f}: unreadable rules"
    let recs : Array RuleRec := rules.map fun r => ⟨r, "t"⟩
    -- the fixture still shows the fault: the depth-bounded step keeps the unneeded rules
    let some old := confirmClaim recs claim | throw s!"{f}: the claim is not confirmed"
    let oldRs := (old.rules.map (·.rule)).toList
    ensure (unneeded.all oldRs.contains) s!"{f}: the depth-bounded set {oldRs.map (·.toLean)} no longer keeps {unneeded.map (·.toLean)}"
    ensure (unneeded.all fun u => provable (oldRs.erase u) claim) s!"{f}: Lean does not prove the claim without the unneeded rules"
    -- the report's step drops them and proves every remaining rule needed
    let some (k, mn) := confirmMinimal recs claim | throw s!"{f}: confirmMinimal confirmed nothing"
    let rs := (k.rules.map (·.rule)).toList
    ensure (provable rs claim) s!"{f}: the reported set does not prove the claim"
    ensure (unneeded.all fun u => !rs.contains u) s!"{f}: the reported set {rs.map (·.toLean)} still names an unneeded rule"
    ensure ((mn.dropped.map (·.rule)).toList.all unneeded.contains && mn.dropped.size == unneeded.size)
      s!"{f}: dropped {mn.dropped.map (·.rule.toLean)}, expected {unneeded.map (·.toLean)}"
    ensure mn.proved s!"{f}: minimality not proved: {mn.witnesses.size} witnesses"
    let some ms := mn.models? | throw s!"{f}: no models"
    ensure (minimalCheck rs claim ms) s!"{f}: the countermodels do not check"
    for i in [0:rs.length] do
      ensure (!provable (rs.eraseIdx i) claim) s!"{f}: Lean still proves the claim without {(rs[i]!).toLean}"
    dropped := dropped + mn.dropped.size
  -- a rule put in on purpose: `sharpen` alone drops it and keeps the two it needs
  let extra : Confirmation := { rules := #[⟨.sub 0 1, "t"⟩, ⟨.disj 5 6, "t"⟩, ⟨.sub 1 2, "t"⟩], depth := 1 }
  let (k2, mn2) := sharpen extra (.sub 0 2)
  ensure ((k2.rules.map (·.rule)) == #[.sub 0 1, .sub 1 2] && (mn2.dropped.map (·.rule)) == #[.disj 5 6] && mn2.proved)
    s!"the added rule was not dropped: {k2.rules.map (·.rule.toLean)}, dropped {mn2.dropped.map (·.rule.toLean)}"
  -- no countermodel of rules that imply the claim, so a needed rule is never faked
  ensure (countermodelOf [.sub 0 1, .sub 1 2] (.sub 0 2)).isNone "a countermodel of rules that imply the claim"
  ensure (countermodelOf [.sub 0 1] (.sub 0 2)).isSome "no countermodel where one exists"
  return s!"check: {items.size} items, {checkedRules} rules each with a checked countermodel, Three named by 6 rules (8 before); {files.size} rule-level fixtures: {dropped} rules the depth-bounded step kept are dropped; an added rule is dropped"

/-! ## Shallow depths first (MOL-107)

The report (`mkItem`) and the benchmark (`bench-tool confirm`) confirm each finding
with `confirmClaim`: the judge at depth 1 and 2, then the certificate search, then
depth 3, 5 and 8 within `judgeBudget`. A claim a few subclass steps away is recorded
at depth 1, quickly, even among many complement classes whose case splits each
deeper level multiplies; a claim that needs a split inside a value is recorded at
depth 2; a depth over the bound is skipped and named, never run. -/

def testShallowDepthFirst : TestM String := do
  ensure (progressiveDepths.take 2 == [1, 2]) s!"progressiveDepths starts {progressiveDepths}"
  let recsOf (rs : List Rule) : Array RuleRec := rs.toArray.map fun r => ⟨r, "t"⟩
  -- 12 complement pairs, values and reverse restrictions around a two-step chain
  let comps := (List.range 12).map fun i => Rule.comp (100 + 2 * i) (101 + 2 * i)
  let rs1 : List Rule := comps ++
    [.sub 0 1, .sub 1 2, .someVal 2 7 103, .allValRev 104 7 105, .disj 100 3, .maxCard 101 7 1]
  let t0 ← IO.monoMsNow
  let h0 ← IO.getNumHeartbeats
  let some k1 := confirmClaim (recsOf rs1) (.sub 0 2) | throw "a two-step subclass claim is not confirmed"
  let hb1 := (← IO.getNumHeartbeats) - h0
  let ms1 := (← IO.monoMsNow) - t0
  ensure (k1.depth == 1 && !k1.byProver) s!"recorded at depth {k1.depth} (certificate only {k1.byProver}), expected 1"
  ensure ((k1.rules.map (·.rule)) == #[.sub 0 1, .sub 1 2]) s!"minimal rules {k1.rules.map (·.rule.toLean)}"
  -- work is bounded in heartbeats (allocations), which other load on the machine
  -- does not change; milliseconds are only reported
  ensure (hb1 < 20000000) s!"depth 1 took {hb1} heartbeats ({ms1} ms)"
  let some (_, d1) := minimizeWithDepth (recsOf rs1) (.sub 0 2) | throw "minimizeWithDepth failed"
  ensure (d1 == 1) s!"minimizeWithDepth recorded depth {d1}"
  -- a value that is in 4 only by a complement split: depth 2
  let rs2 : List Rule := [.someVal 0 7 1, .comp 2 3, .sub 2 4, .sub 3 4, .someValRev 5 7 4]
  ensure (!derivesWith 1 rs2 (.sub 0 5)) "the split inside a value is proved at depth 1"
  let some k2 := confirmClaim (recsOf rs2) (.sub 0 5) | throw "the depth-2 claim is not confirmed"
  ensure (k2.depth == 2 && !k2.byProver) s!"recorded at depth {k2.depth} (certificate only {k2.byProver}), expected 2"
  -- the item names the theorem of the depth it was proved at
  let thm := if k2.depth == witnessDepth then theoremProved else theoremProvedWith
  ensure (thm == theoremProvedWith) s!"theorem {thm}"
  -- 30 complement pairs: depth 3 and deeper are over the bound, skipped with the reason
  let wide : List Rule := ((List.range 30).map fun i => Rule.comp (100 + 2 * i) (101 + 2 * i)) ++
    [.sub 0 1, .someVal 1 7 103, .allValRev 104 7 105, .disj 100 3, .maxCard 101 7 1]
  ensure (affordableDepths wide progressiveDepths == [1, 2]) s!"affordable depths {affordableDepths wide progressiveDepths}"
  let some (sd, cost) := skippedDepth (recsOf wide) | throw "no depth skipped on 30 complement pairs"
  ensure (sd == 3 && cost > judgeBudget) s!"skipped depth {sd} at cost {cost}"
  let t2 ← IO.monoMsNow
  let h2 ← IO.getNumHeartbeats
  ensure (confirmClaim (recsOf wide) (.sub 0 999)).isNone "an unrelated claim was confirmed"
  let ms2 := (← IO.monoMsNow) - t2
  let hb2 := (← IO.getNumHeartbeats) - h2
  -- work, not wall time: heartbeats count allocations and do not grow with the machine's
  -- load (26.7 M here; the 5 s wall bound failed at load 30 while the same work ran)
  ensure (hb2 < 80000000) s!"the bounded confirmation took {hb2} heartbeats ({ms2} ms)"
  let why := undecidedText .en (skippedDepth (recsOf wide))
  ensure ((why.splitOn "depth 3 and deeper was skipped").length > 1) s!"reason: {why}"
  return s!"depth 1 in {ms1} ms among 12 complement pairs, a split inside a value at depth 2, depth 3+ skipped on 30 pairs (cost {cost} > {judgeBudget}) in {ms2} ms ({hb2} heartbeats) with the reason"

/-! ## Unseen-seed gaps (MOL-107)

Each file of `Tests/data/unseen-gap` is a hand-reduced ontology of seed 20261222,
which MOL-100 never looked at, where HermiT derives the `# claim` lines and the
engine did not: a thing outside an "every value" definition has a value outside its
filler, which with an inverse at-most-one property is the thing itself
(`backAllClash`); and an "every value" restriction along a transitive property holds
of each value too (`transAllVal`). The search must find each claim, and the report's
confirmation (`confirmFrom`, without the wider rule set) must prove it from the rules
the search names, at depth 1 or 2. A `# not` line is a claim HermiT does not derive,
which the search must not find. -/

def testUnseenGaps : TestM String := do
  let dir : System.FilePath := "Tests/data/unseen-gap"
  let files := ((← dir.readDir).map (·.fileName)).qsort (· < ·)
  ensure (files.size ≥ 2) s!"only {files.size} unseen-gap fixtures"
  let mut n := 0
  for f in files do
    let text ← IO.FS.readFile (dir / f)
    let ext := (f.splitOn ".").getLast!
    let d ← mkWs s!"mol107-{f}" [(s!"ontologies/g/o.{ext}", text)]
    let ws ← loadWorkspace d
    let some o := ws.ontos[0]? | throw s!"{f}: no ontology"
    ensure o.unread.isEmpty s!"{f}: unread {o.unread}"
    let kb := KB.ofRules o.rules
    let id (nm : String) : TestM Nat := match o.terms.find? (fun i => (ws.sig.term i).name == nm) with
      | some i => pure i | none => throw s!"{f}: no term {nm}"
    for line in text.splitOn "\n" do
      match (line.splitOn " ").filter (· != "") with
      | ["#", "claim", "sub", a, b] =>
        let a ← id a; let b ← id b
        let (S, clash?) := kb.closeAndClash (hyp [3 * a])
        ensure (S.contains (3 * b) && clash?.isNone) s!"{f}: the search misses {line}"
        let support := (pathRules kb S (3 * b)).filterMap (kb.rules[·]?)
        let some k := confirmFrom support (.sub a b) | throw s!"{f}: Lean does not confirm {line} from the rules the search names"
        ensure (k.byProver || k.depth ≤ 2) s!"{f}: {line} recorded at depth {k.depth}"
        ensure ((k.rules.map (·.rule)).toList.any fun r => match r with | .allValRev .. => true | _ => false)
          s!"{f}: {line} confirmed without the all-values definition"
        n := n + 1
      | ["#", "not", "sub", a, b] =>
        let a ← id a; let b ← id b
        ensure (!(kb.closeAndClash (hyp [3 * a])).1.contains (3 * b)) s!"{f}: the search derives {line}"
        n := n + 1
      | _ => pure ()
  ensure (n ≥ 8) s!"only {n} claims checked"
  return s!"{n} claims in {files.size} ontologies: HermiT's found and confirmed at depth 1 or 2 from the rules the search names, the others not found"

/-! ## Unseen2-seed gaps (MOL-142)

Each file of `Tests/data/unseen2-gap` is a hand-reduced ontology of seed 20261231
where HermiT derives the `# claim` line and the engine did not. A member of the
complement of an all-values restriction has a value outside the filler. Symmetry
sends that value back to the member (`e25`), and functionality makes it the only
value (`e127`): `compBack`. The search must find each claim. `judgeProgressive`
must prove it from only the rules the search names, and `confirmClaim` (the
report's step) must too. A `# not` line is a claim HermiT does not derive, which
the search must not find. -/

def testUnseen2Gaps : TestM String := do
  let dir : System.FilePath := "Tests/data/unseen2-gap"
  let files := ((← dir.readDir).map (·.fileName)).qsort (· < ·)
  ensure (files.size ≥ 2) s!"only {files.size} unseen2-gap fixtures"
  let mut n := 0
  for f in files do
    let text ← IO.FS.readFile (dir / f)
    let ext := (f.splitOn ".").getLast!
    let d ← mkWs s!"mol142-{f}" [(s!"ontologies/g/o.{ext}", text)]
    let ws ← loadWorkspace d
    let some o := ws.ontos[0]? | throw s!"{f}: no ontology"
    ensure o.unread.isEmpty s!"{f}: unread {o.unread}"
    let kb := KB.ofRules o.rules
    let id (nm : String) : TestM Nat := match o.terms.find? (fun i => (ws.sig.term i).name == nm) with
      | some i => pure i | none => throw s!"{f}: no term {nm}"
    for line in text.splitOn "\n" do
      match (line.splitOn " ").filter (· != "") with
      | ["#", "claim", "sub", a, b] =>
        let a ← id a; let b ← id b
        let (S, clash?) := kb.closeAndClash (hyp [3 * a])
        ensure (S.contains (3 * b) && clash?.isNone) s!"{f}: the search misses {line}"
        let support := pathRules kb S (3 * b)
        let recs := support.filterMap (kb.rules[·]?)
        let rs := recs.toList.map (·.rule)
        ensure (judgeProgressive rs (.sub a b)).1.isProved
          s!"{f}: the judge does not prove {line} from the rules the search names"
        ensure (confirmClaim recs (.sub a b)).isSome s!"{f}: confirmClaim does not prove {line}"
        n := n + 1
      | ["#", "not", "sub", a, b] =>
        let a ← id a; let b ← id b
        ensure (!(kb.closeAndClash (hyp [3 * a])).1.contains (3 * b)) s!"{f}: the search derives {line}"
        n := n + 1
      | _ => pure ()
  ensure (n ≥ 4) s!"only {n} claims checked"
  return s!"{n} claims in {files.size} ontologies: HermiT's found by the search, proved by the judge and by confirmClaim, the others not found"

/-! ## Keeping the original (byte-exact sources, derived
outputs, inert and bounded reading, statement patches) -/

/-- One class in N-Triples; its SHA-256, taken with `shasum -a 256`, is
`919a62c3…257d`. -/
def preserveNt : String :=
  "<http://p.example/X> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://www.w3.org/2002/07/owl#Class> .\n"

def preserveNtSha : String := "919a62c38ffc171a87cde646dbab6193080e4408537b997016b0be828103257d"

def sourceOf (ws : Workspace) (file : String) : Option SourceRec :=
  ws.sources.find? (·.file == file)

def testSourceFingerprints : TestM String := do
  -- the FIPS 180-2 vector "abc"
  ensure (sha256HexOfBytes "abc".toUTF8 == "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad")
    "SHA-256 of \"abc\" is not the FIPS 180-2 value"
  let files := [("ontologies/p/p.nt", preserveNt), ("ontologies/q/q.nt", ntFile baseB)]
  let dir ← mkWs "preserve-fp" files
  let ws ← loadWorkspace dir
  let some p := sourceOf ws "ontologies/p/p.nt" | throw s!"p.nt not fingerprinted: {ws.sources.map (·.file)}"
  ensure (p.sha256 == preserveNtSha && p.bytes == preserveNt.utf8ByteSize && p.form == "N-Triples" && p.statements == 1)
    s!"p.nt fingerprint {repr p}"
  -- vendored demo files: the report's hashes equal the published SHA256SUMS
  let (_, demo) ← runDemoCheck
  let sums ← IO.FS.readFile (("demo" : System.FilePath) / "vendor" / "SHA256SUMS")
  let mut matched := 0
  for l in (sums.splitOn "\n").filter (· != "") do
    match l.splitOn "  " with
    | [h, f] =>
      match (jArr demo "sources").find? fun s => jStr s "file" == some s!"vendor/{f}" with
      | some s =>
        ensure (jStr s "sha256" == some h) s!"report hash of vendor/{f} is {(jStr s "sha256").getD ""}, SHA256SUMS says {h}"
        matched := matched + 1
      | none => pure ()
    | _ => pure ()
  ensure (matched == 3) s!"{matched} vendored files matched SHA256SUMS, expected 3 (dcterms, foaf.nt, schema.org)"
  -- the certificate keeps the fingerprints and names the one file a comment changed
  let cert ← issueCertificate ws
  ensure ((fingerprintsOf (cert.getObjValD "sources")).contains ("ontologies/p/p.nt", preserveNtSha))
    "the certificate does not list p.nt with its SHA-256"
  let ok ← verifyCertificate cert (some ws)
  ensure ok.valid s!"honest certificate rejected: {ok.errors}"
  -- the same files in another folder: paths are relative, so it still verifies
  let ws2 ← loadWorkspace (← mkWs "preserve-fp-copy" files)
  let ok2 ← verifyCertificate cert (some ws2)
  ensure ok2.valid s!"a copy of the folder elsewhere was rejected: {ok2.errors}"
  -- one comment line: no rule changes, but the bytes do
  let ws3 ← loadWorkspace (← mkWs "preserve-fp-touched" [("ontologies/p/p.nt", preserveNt ++ "# reviewed\n"), files[1]!])
  let bad ← verifyCertificate cert (some ws3)
  let want := s!"source changed: ontologies/p/p.nt (sha256 {(preserveNtSha.take 12).toString} -> "
  ensure (!bad.valid && bad.errors.size == 1 && (bad.errors[0]!.startsWith want))
    s!"a changed comment gave {bad.errors}"
  return s!"SHA-256 matches FIPS \"abc\", shasum and demo/vendor/SHA256SUMS ({matched} files); a copied folder verifies; one comment line is named: {bad.errors[0]!}"

def testDerivedOutputs : TestM String := do
  let files := [("ontologies/p/p.nt", preserveNt), ("ontologies/q/q.nt", ntFile baseB)]
  let dir ← mkWs "preserve-derived" files
  let out := (← workRoot) / "preserve-derived-out"
  let (c, e) ← runTool #["check", dir.toString, "--out", out.toString, "--lang", "en"]
  ensure (c == 0 || c == 1) s!"check exited {c}: {errLines e}"
  let aom := (← workRoot) / "preserve-aom.json"
  let (c, e) ← runTool #["export", "--to", "auto-ontology-mcp", "--report", (out / "report.json").toString, "-o", aom.toString]
  ensure (c == 0) s!"export exited {c}: {errLines e}"
  let j ← readJsonFile aom
  let d := j.getObjValD "derived_from"
  let reportSha := sha256HexOfBytes (← IO.FS.readBinFile (out / "report.json"))
  ensure (d.getObjValD "derived" == Json.bool true) "the export is not labelled derived"
  ensure (jStr (d.getObjValD "from") "sha256" == some reportSha) "derived_from.from is not the report's SHA-256"
  ensure ((fingerprintsOf (d.getObjValD "sources")).contains ("ontologies/p/p.nt", preserveNtSha))
    "derived_from.sources lacks p.nt with its SHA-256"
  -- fresh: exit 0
  let (c, e) ← runTool #["provenance", aom.toString, "--folder", dir.toString]
  ensure (c == 0) s!"provenance of an untouched folder exited {c}: {errLines e}"
  -- concepts carry the same label
  let cdir := (← workRoot) / "preserve-concepts"
  let (c, e) ← runTool #["concepts", dir.toString, "-o", cdir.toString]
  ensure (c == 0) s!"concepts exited {c}: {errLines e}"
  let cj ← readJsonFile (cdir / "concepts.json")
  ensure ((fingerprintsOf ((cj.getObjValD "derived_from").getObjValD "sources")).length == 2)
    "concepts.json does not list its two sources"
  -- one byte later: exit 1, and the file is named
  IO.FS.writeFile (dir / "ontologies" / "q" / "q.nt") (ntFile baseB ++ "\n")
  let pout := (← workRoot) / "preserve-prov.json"
  let (c, _) ← runTool #["provenance", aom.toString, "--folder", dir.toString, "-o", pout.toString]
  let pj ← readJsonFile pout
  let ch := jArr pj "changes"
  ensure (c == 1 && pj.getObjValD "fresh" == Json.bool false && ch.size == 1 &&
    jStr ch[0]! "file" == some "ontologies/q/q.nt" && jStr ch[0]! "kind" == some "changed")
    s!"after one added byte provenance exited {c}: {pj.compress}"
  -- a report rewritten after the export is named too
  IO.FS.writeFile (dir / "ontologies" / "q" / "q.nt") (ntFile baseB)
  IO.FS.writeFile (out / "report.json") ((← IO.FS.readFile (out / "report.json")) ++ "\n")
  let (c, _) ← runTool #["provenance", aom.toString, "--folder", dir.toString, "-o", pout.toString]
  let pj ← readJsonFile pout
  ensure (c == 1 && (jArr pj "changes").any fun x => jStr x "file" == some (out / "report.json").toString)
    s!"a rewritten report was not named: {pj.compress}"
  -- something that records no sources is not an output of this tool
  let plain := (← workRoot) / "preserve-plain.json"
  IO.FS.writeFile plain "{\"a\": 1}"
  let (c, _) ← runTool #["provenance", plain.toString, "--folder", dir.toString]
  ensure (c == 2) s!"a JSON without sources gave exit {c}, expected 2"
  return s!"export and concepts say derived_from with the report's and sources' SHA-256; provenance: 0 untouched, 1 naming ontologies/q/q.nt after one byte, 1 naming a rewritten report, 2 without sources"

/-- A billion-laughs file: ten levels of ten entity references each. -/
def bombXml : String :=
  let ents := (List.range 9).foldl (fun acc i =>
    let prev := if i == 0 then "lol" else s!"lol{i}"
    acc ++ s!"<!ENTITY lol{i+1} \"{String.join (List.replicate 10 s!"&{prev};")}\">\n") "<!ENTITY lol \"lol\">\n"
  "<?xml version=\"1.0\"?>\n<!DOCTYPE rdf:RDF [\n" ++ ents ++ "]>\n" ++
  "<rdf:RDF xmlns:rdf=\"http://www.w3.org/1999/02/22-rdf-syntax-ns#\" xmlns:rdfs=\"http://www.w3.org/2000/01/rdf-schema#\" xmlns:owl=\"http://www.w3.org/2002/07/owl#\">\n" ++
  "<owl:Class rdf:about=\"http://p.example/Bomb\"><rdfs:label>&lol9;</rdfs:label></owl:Class>\n</rdf:RDF>\n"

/-- An OWL file with a local entity (read), an external entity (never fetched)
and an `owl:imports` (never fetched). -/
def inertXml : String :=
  "<?xml version=\"1.0\"?>\n<!DOCTYPE rdf:RDF [\n<!ENTITY ex \"http://p.example/\">\n" ++
  "<!ENTITY secret SYSTEM \"file:///etc/passwd\">\n<!ENTITY % remote SYSTEM \"http://evil.example/x.dtd\">\n]>\n" ++
  "<rdf:RDF xmlns:rdf=\"http://www.w3.org/1999/02/22-rdf-syntax-ns#\" xmlns:rdfs=\"http://www.w3.org/2000/01/rdf-schema#\" xmlns:owl=\"http://www.w3.org/2002/07/owl#\">\n" ++
  "<owl:Ontology rdf:about=\"&ex;o\"><owl:imports rdf:resource=\"http://p.example/other\"/></owl:Ontology>\n" ++
  "<owl:Class rdf:about=\"&ex;A\"><rdfs:label>A &secret;</rdfs:label></owl:Class>\n" ++
  "<owl:Class rdf:about=\"&ex;B\"><rdfs:subClassOf rdf:resource=\"&ex;A\"/></owl:Class>\n</rdf:RDF>\n"

def testInertBoundedReading : TestM String := do
  -- an entity expansion bomb is refused fast, next to a file that reads
  let dir ← mkWs "preserve-bomb" [("ontologies/p/bomb.rdf", bombXml), ("ontologies/p/p.nt", preserveNt)]
  let t0 ← IO.monoMsNow
  let ws ← loadWorkspace dir
  let ms := (← IO.monoMsNow) - t0
  let some o := ws.ontos.find? (·.name == "p") | throw "ontology p not read"
  ensure (o.unreadFiles.any fun u => u.startsWith "bomb.rdf:" && (u.splitOn "entity references add more characters").length > 1)
    s!"the bomb was not refused: {o.unreadFiles}"
  ensure (ms < 3000) s!"refusing the bomb took {ms} ms"
  ensure ((sourceOf ws "ontologies/p/bomb.rdf").any (·.sha256.length == 64)) "the refused file has no fingerprint"
  -- external entities and owl:imports are named, never fetched; a local entity still expands
  let dir ← mkWs "preserve-inert" [("ontologies/x/x.rdf", inertXml)]
  let (src, _, _) ← readSource (dir / "ontologies" / "x" / "x.rdf") "~t."
  let .triples form ts notes := src | throw "the OWL file with entities was not read"
  ensure (form == "RDF/XML") s!"read as {form}"
  ensure (ts.any fun t => t.s == .iri "http://p.example/B" && t.o == .iri "http://p.example/A")
    "the local entity &ex; was not expanded"
  ensure (ts.any fun t => match t.o with | .lit v _ _ => v == "A &secret;" | _ => false)
    "the external entity reference is not kept as written"
  ensure (notes.any (·.startsWith "entity &secret; names an external file, which is never fetched") &&
          notes.any (·.startsWith "parameter entity %remote; names an external file"))
    s!"external entities not named: {notes}"
  let ws ← loadWorkspace dir
  let out ← check dir
  let oj := (jArr out.json "ontologies").find? fun x => jStr x "name" == some "x"
  ensure ((ws.ontos.find? (·.name == "x")).any (·.imports == #["http://p.example/other"]) &&
          oj.any fun x => x.getObjValD "imports_not_fetched" == Json.arr #[Json.str "http://p.example/other"])
    "owl:imports is not listed as not fetched"
  -- a file over the size limit is not read, and says so
  let dir ← mkWs "preserve-limit" [("ontologies/p/p.nt", preserveNt), ("ontologies/p/big.nt", String.join (List.replicate 20 preserveNt))]
  let ws ← loadWorkspace dir (limits := { maxFileBytes := 500 })
  let some big := sourceOf ws "ontologies/p/big.nt" | throw "big.nt not listed"
  ensure (big.form == "not read" && big.sha256 == "" && big.bytes == 20 * preserveNt.utf8ByteSize)
    s!"big.nt was read: {repr big}"
  let some o := ws.ontos.find? (·.name == "p") | throw "ontology p not read"
  ensure (o.unreadFiles.any fun u => u.startsWith "big.nt:" && (u.splitOn "over the limit of 500 bytes").length > 1)
    s!"the size limit is not reported: {o.unreadFiles}"
  ensure ((sourceOf ws "ontologies/p/p.nt").any (·.sha256 == preserveNtSha)) "the small file was not read"
  return s!"bomb refused in {ms} ms; &secret; and %remote; never fetched; owl:imports listed; a {big.bytes}-byte file over a 500-byte limit not read"

def testStatementPatch : TestM String := do
  let nt := ntFile [owlClass (A "Person"), owlClass (A "Agent"), subOf (A "Person") (A "Agent"),
    comment (A "Person") "A human being.", subOf (A "Person") "_:r", typeOf "_:r" (iri (owlNs ++ "Restriction")),
    tr "_:r" (iri (owlNs ++ "onProperty")) (A "name"), tr "_:r" (iri (owlNs ++ "minCardinality")) (nnInt 1)]
  let ttl := "@prefix a: <http://a.example/> .\n@prefix owl: <http://www.w3.org/2002/07/owl#> .\n" ++
    "@prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> .\n@prefix xsd: <http://www.w3.org/2001/XMLSchema#> .\n" ++
    "a:Agent a owl:Class .\na:Person a owl:Class ;\n  rdfs:comment \"A human being.\"^^xsd:string ;\n" ++
    "  rdfs:subClassOf a:Agent , [ a owl:Restriction ; owl:onProperty a:name ; owl:minCardinality \"1\"^^xsd:nonNegativeInteger ] .\n"
  let changed := "@prefix a: <http://a.example/> .\n@prefix owl: <http://www.w3.org/2002/07/owl#> .\n" ++
    "@prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> .\n@prefix xsd: <http://www.w3.org/2001/XMLSchema#> .\n" ++
    "a:Agent a owl:Class .\na:Person a owl:Class ;\n  rdfs:comment \"A person.\" ;\n" ++
    "  rdfs:subClassOf a:Party , [ a owl:Restriction ; owl:onProperty a:name ; owl:minCardinality \"1\"^^xsd:nonNegativeInteger ] .\n"
  let dir ← mkWs "preserve-diff" [("old.nt", nt), ("same.ttl", ttl), ("new.ttl", changed)]
  -- the same statements in another notation: exit 0, empty patch
  let o1 := (← workRoot) / "preserve-diff-same.json"
  let (c, e) ← runTool #["diff", (dir / "old.nt").toString, (dir / "same.ttl").toString, "-o", o1.toString]
  let j1 ← readJsonFile o1
  ensure (c == 0 && j1.getObjValD "same_statements" == Json.bool true && j1.getObjValD "same_bytes" == Json.bool false &&
    (jArr j1 "added").isEmpty && (jArr j1 "removed").isEmpty &&
    (j1.getObjValD "blank_node_statements").getObjValD "same_with_labels_erased" == Json.bool true)
    s!"N-Triples vs Turtle of one ontology: exit {c}, {j1.compress} {errLines e}"
  -- a changed parent and comment: exit 1 and exactly those statements
  let o2 := (← workRoot) / "preserve-diff-new.json"
  let (c, _) ← runTool #["diff", (dir / "old.nt").toString, (dir / "new.ttl").toString, "-o", o2.toString]
  let j2 ← readJsonFile o2
  let added := (jArr j2 "added").filterMap (·.getStr?.toOption)
  let removed := (jArr j2 "removed").filterMap (·.getStr?.toOption)
  let wantAdded := #["<http://a.example/Person> <http://www.w3.org/2000/01/rdf-schema#comment> \"A person.\" .",
    "<http://a.example/Person> <http://www.w3.org/2000/01/rdf-schema#subClassOf> <http://a.example/Party> ."]
  let wantRemoved := #["<http://a.example/Person> <http://www.w3.org/2000/01/rdf-schema#comment> \"A human being.\" .",
    "<http://a.example/Person> <http://www.w3.org/2000/01/rdf-schema#subClassOf> <http://a.example/Agent> ."]
  ensure (c == 1 && added == wantAdded && removed == wantRemoved)
    s!"diff exit {c}: added {added}, removed {removed}"
  -- the laws on real readings: apply gives new, undo gives old, the fast diff is the diff
  let a : DiffSide ← readDiffSide (dir / "old.nt") "~o." {}
  let b : DiffSide ← readDiffSide (dir / "new.ttl") "~n." {}
  let p := Preserve.diff a.ground b.ground
  let pf := Preserve.diffFast a.ground b.ground
  ensure (pf.add == p.add && pf.del == p.del) "diffFast differs from diff"
  let sameSet (x y : List String) := x.all (y.contains ·) && y.all (x.contains ·)
  ensure (sameSet (p.apply a.ground) b.ground) "applying the patch did not give the new statements"
  ensure (sameSet (p.inv.apply b.ground) a.ground) "undoing the patch did not give the old statements back"
  ensure ((Preserve.diff a.ground a.ground).isEmpty) "a file differs from itself"
  -- a schema file is not a file of statements: exit 2
  let o3 ← mkWs "preserve-diff-sql" [("s.sql", "CREATE TABLE person (id INT PRIMARY KEY);\n")]
  let (c, _) ← runTool #["diff", (o3 / "s.sql").toString, (dir / "old.nt").toString]
  ensure (c == 2) s!"diff of a SQL file exited {c}, expected 2"
  return s!"N-Triples and Turtle of one ontology: empty patch, exit 0; changed parent and comment: +{added.size} -{removed.size}, exit 1; apply/undo laws hold on the readings"

/-! ## Incremental checks (MOL-124) -/

def incFiles : List (String × String) := [
  ("ontologies/a/o.nt", ntFile [owlClass (A "Person"), owlClass (A "Staff"), owlClass (A "Robot"),
    subOf (A "Staff") (A "Person"), disjWith (A "Person") (A "Robot")]),
  ("ontologies/b/o.nt", ntFile [owlClass (B "Human"), owlClass (B "Worker"), owlClass (B "Machine"),
    subOf (B "Worker") (B "Human")]),
  ("ontologies/c/o.nt", ntFile [owlClass (C "Item"), owlClass (C "Book"), subOf (C "Book") (C "Item")]),
  ("mappings/ai.json", "{\"mappings\":[{\"from\":\"a:Staff\",\"to\":\"b:Worker\",\"relation\":\"same\",\"confidence\":0.8,\"by\":\"ai\"},{\"from\":\"a:Robot\",\"to\":\"b:Machine\",\"relation\":\"same\",\"confidence\":0.6,\"by\":\"ai\"}]}"),
  ("decisions/d.json", "{\"mappings\":[{\"from\":\"a:Person\",\"to\":\"b:Human\",\"relation\":\"same\"}]}")]

/-- `check` with these arguments; stops the test on exit code 2. -/
def checkTo (ws out : System.FilePath) (extra : Array String) : TestM String := do
  if ← out.pathExists then IO.FS.removeDirAll out
  let (code, err) ← runTool (#["check", ws.toString, "--out", out.toString, "--lang", "en"] ++ extra)
  ensure (code == 0 || code == 1) s!"check {ws} exited {code}: {errLines err}"
  return err

/-- `report.json` as written, with the time the run took (`impact.incremental_ms`) set to 0. -/
def reportWithoutTime (out : System.FilePath) : IO String := do
  let t ← IO.FS.readFile (out / "report.json")
  match t.splitOn "\"incremental_ms\": " with
  | [pre, post] => return pre ++ "\"incremental_ms\": 0" ++ String.ofList (post.toList.dropWhile Char.isDigit)
  | _ => return t

/-- Every `.lean` file under `dir`, as a path under it. -/
def leanFilesUnder (dir : System.FilePath) : IO (Array String) := do
  let fs ← dir.walkDir
  let pre := dir.toString ++ "/"
  return (fs.filter (·.extension == some "lean")).map fun f => (f.toString.drop pre.length).toString

/-- The incremental report equals the full one byte for byte (but the time the
run took) after each kind of edit, and the edits that leave inputs alone reuse
the whole run. -/
def testIncrementalMatchesFull : TestM String := do
  let onDisk ← leanFilesUnder "MetaOntology"
  let listed := engineSources.map (·.1)
  let missing := onDisk.filter fun f => f != "EngineId.lean" && !listed.contains f
  ensure missing.isEmpty s!"the engine hash leaves out {missing}: add them to MetaOntology/EngineId.lean"
  let w ← workRoot
  let ws ← mkWs "inc-full" incFiles
  let base0 := w / "inc-base0"
  let base := w / "inc-base"
  let _ ← checkTo ws base0 #[]
  -- the baseline is a run against an earlier run, as in a chain of checks
  let _ ← checkTo ws base #["--baseline", base0.toString]
  let put (f c : String) : IO Unit := IO.FS.writeFile (ws / f) c
  let edits : List (String × IO Unit) := [
    ("rule_added", put "ontologies/c/o.nt" (ntFile [owlClass (C "Item"), owlClass (C "Book"), owlClass (C "Novel"),
       subOf (C "Book") (C "Item"), subOf (C "Novel") (C "Book")])),
    ("rule_removed", put "ontologies/c/o.nt" (ntFile [owlClass (C "Item"), owlClass (C "Book")])),
    ("mapping_changed", put "mappings/ai.json" "{\"mappings\":[{\"from\":\"a:Staff\",\"to\":\"b:Worker\",\"relation\":\"same\",\"confidence\":0.8,\"by\":\"ai\"},{\"from\":\"a:Robot\",\"to\":\"b:Machine\",\"relation\":\"narrower\",\"confidence\":0.6,\"by\":\"ai\"}]}"),
    ("decision_added", put "decisions/d.json" "{\"mappings\":[{\"from\":\"a:Person\",\"to\":\"b:Human\",\"relation\":\"same\"},{\"from\":\"c:Item\",\"to\":\"b:Machine\",\"relation\":\"disjoint\"}]}"),
    ("case_added", put "ontologies/a/cases.json" (casesJson [("Person", "alice"), ("Robot", "r2")])),
    ("comment_only", put "ontologies/a/o.nt" ((incFiles.lookup "ontologies/a/o.nt").getD "" ++ "# a comment, no statement\n")),
    ("file_renamed", IO.FS.rename (ws / "ontologies/c/o.nt") (ws / "ontologies/c/items.nt"))]
  let mut notes : Array String := #[]
  let mut wholeRuns : Array String := #[]
  let mut piecesReused := 0
  for (name, edit) in edits do
    let _ ← mkWs "inc-full" incFiles
    edit
    let full := w / s!"inc-{name}-full"
    let inc := w / s!"inc-{name}-inc"
    let _ ← checkTo ws full #["--baseline", base.toString]
    let err ← checkTo ws inc #["--baseline", base.toString, "--incremental"]
    ensure ((← reportWithoutTime full) == (← reportWithoutTime inc))
      s!"{name}: report.json of the incremental check differs from the full check's ({inc})"
    for f in ["report.md", "evidence.json", "ontologies/a.md", "ontologies/b.md", "ontologies/c.md"] do
      ensure ((← IO.FS.readBinFile (full / f)) == (← IO.FS.readBinFile (inc / f)))
        s!"{name}: {f} of the incremental check differs from the full check's"
    if ["rule_added", "rule_removed", "comment_only", "file_renamed"].contains name then
      let report ← readJsonFile (full / "report.json")
      ensure ((jArr report "changes").isEmpty &&
        (jStrs (report.getObjValD "impact") "affected_mappings").isEmpty)
        s!"{name}: unrelated or non-semantic edit changed a mapping"
    if (err.splitOn "reused [whole run]").length > 1 then wholeRuns := wholeRuns.push name
    for l in err.splitOn "\n" do
      if let some rest := (l.splitOn "kernel: ")[1]? then
        if (rest.splitOn " proof pieces reused").length > 1 then
          piecesReused := piecesReused + (((rest.splitOn " of ")[0]?).bind String.toNat?).getD 0
    notes := notes.push name
  -- inputs alone unchanged: the whole run is reused; any other edit is made again
  ensure (wholeRuns == #["comment_only"]) s!"whole run reused for {wholeRuns}, expected only comment_only"
  ensure (piecesReused > 0) "no kernel proof was reused after an edit of one ontology"
  return s!"{notes.size} edits ({", ".intercalate notes.toList}): reports equal byte for byte; whole run reused for {wholeRuns}; {piecesReused} kernel proof pieces reused"

def testMappingMembership : TestM String := do
  let w ← workRoot
  let ws ← mkWs "membership" (incFiles.filter fun f => f.1 != "ontologies/c/o.nt")
  let aiFile := "mappings/ai.json"
  let decisionFile := "decisions/d.json"
  -- Equal confidence keeps the two proposals in label order.
  let ai := ((incFiles.lookup aiFile).getD "").replace "0.6" "0.8"
  IO.FS.writeFile (ws / aiFile) ai
  let base := w / "membership-base"
  let _ ← checkTo ws base #["--no-kernel"]
  let person := "a:Person|b:Human"
  let robot := "a:Robot|b:Machine"
  let staff := "a:Staff|b:Worker"
  let compare (prev : System.FilePath) (name file : String)
      (expected : Array (String × String × String)) : TestM System.FilePath := do
    let out := w / name
    let inc := w / (name ++ "-inc")
    let args := #["--no-kernel", "--baseline", prev.toString]
    let _ ← checkTo ws out args
    let _ ← checkTo ws inc (args.push "--incremental")
    ensure ((← reportWithoutTime out) == (← reportWithoutTime inc)) s!"{name}: incremental JSON differs"
    let j ← readJsonFile (out / "report.json")
    let md ← IO.FS.readFile (out / "report.md")
    ensure (md == (← IO.FS.readFile (inc / "report.md"))) s!"{name}: incremental Markdown differs"
    let changes := jArr j "changes"
    let rows := changes.map fun ch => ((jStr ch "mapping").getD "", (jStr ch "before").getD "", (jStr ch "after").getD "")
    ensure (rows == expected) s!"{name}: unexpected changes {rows}"
    let affected := jStrs (j.getObjValD "impact") "affected_mappings"
    let prevReport ← readJsonFile (prev / "report.json")
    let oldHash := ((jArr prevReport "sources").find? fun f => jStr f "file" == some file).bind (jStr · "sha256")
    let newHash := sha256HexOfBytes (← IO.FS.readBinFile (ws / file))
    for ch in changes do
      let key := (jStr ch "mapping").getD ""
      ensure (affected.contains key) s!"{name}: impact missed {key}"
      ensure (md.contains s!"{key}: {(jStr ch "before").getD ""} / {(jStr ch "after").getD ""}") s!"{name}: Markdown missed {key}"
      let sources := jArr (ch.getObjValD "caused_by") "files"
      ensure (oldHash.isSome && sources.any fun f => jStr f "path" == some file &&
        jStr f "old_sha256" == oldHash && jStr f "new_sha256" == some newHash) s!"{name}: missing source hashes"
    return out
  -- A mapping the baseline left 'same' keeps it while another mapping can give way:
  -- Staff stays 'same' and Robot stays weakened while it is proposed (MOL-161).
  IO.FS.writeFile (ws / decisionFile) "{\"mappings\":[]}"
  let removed ← compare base "decision-removed" decisionFile #[
    (person, "unconfirmed same", "absent"), (staff, "match same", "unconfirmed same")]
  IO.FS.writeFile (ws / aiFile) "{\"mappings\":[{\"from\":\"a:Staff\",\"to\":\"b:Worker\",\"relation\":\"same\",\"confidence\":0.8,\"by\":\"ai\"}]}"
  let single ← compare removed "proposal-removed" aiFile #[
    (robot, "difference narrower", "absent")]
  -- With only one proposal, an unchanged workspace keeps its verdict. Vary just
  -- the stored power measurement in the baseline report, without a run cache.
  let report ← readJsonFile (single / "report.json")
  let rows := (jArr report "mappings").map fun m => m.setObjVal! "power_data" (Json.num 99)
  writeJsonFile (single / "report.json") (report.setObjVal! "mappings" (Json.arr rows))
  IO.FS.removeFile (single / "cache.json")
  let power ← compare single "power-only" aiFile #[]
  let powerReport ← readJsonFile (power / "report.json")
  ensure (jStrs (powerReport.getObjValD "impact") "affected_mappings" == #[staff]) "power-only change missed"
  IO.FS.writeFile (ws / aiFile) ai
  let _ ← compare power "proposal-restored" aiFile #[
    (robot, "absent", "difference narrower")]
  return "decision deletion, proposal deletion and restoration, power-only change"

/-- The verdict of each mapping row of a report, `status relation` by `source|target`. -/
def verdictRows (j : Json) : Array (String × String) :=
  ((jArr j "mappings").map fun m =>
    (s!"{(jStr m "source").getD ""}|{(jStr m "target").getD ""}",
     s!"{(jStr m "status").getD ""} {(jStr m "relation").getD "none"}")).qsort (·.1 < ·.1)

/-- A workspace without cases checked twice more against the run before, unchanged:
no verdict changes, and the second baseline reuses the whole run (MOL-161). A
mapping weakened by the baseline once won its place back and pushed out the one
left 'same', so the verdicts swapped on every run. -/
def testBaselineRerunSettles : TestM String := do
  let w ← workRoot
  let ai (ps : List (String × String)) : String :=
    "{\"mappings\":[" ++ ",".intercalate (ps.map fun (a, b) =>
      s!"\{\"from\":\"{a}\",\"to\":\"{b}\",\"relation\":\"same\",\"confidence\":0.8,\"by\":\"ai\"}") ++ "]}"
  let folders : List (String × List (String × String)) := [
    ("settle-pair", [
      ("ontologies/a/o.nt", ntFile [owlClass (A "X"), owlClass (A "Y"), disjWith (A "X") (A "Y")]),
      ("ontologies/b/o.nt", ntFile [owlClass (B "P"), owlClass (B "Q")]),
      ("mappings/ai.json", ai [("a:X", "b:P"), ("a:Y", "b:Q")])]),
    ("settle-two", [
      ("ontologies/a/o.nt", ntFile [owlClass (A "X"), owlClass (A "Y"), owlClass (A "Z"),
        disjWith (A "X") (A "Y"), disjWith (A "X") (A "Z")]),
      ("ontologies/b/o.nt", ntFile [owlClass (B "P"), owlClass (B "Q"), owlClass (B "R")]),
      ("mappings/ai.json", ai [("a:X", "b:P"), ("a:Y", "b:Q"), ("a:Z", "b:R")])])]
  let mut notes : Array String := #[]
  for (name, files) in folders do
    let ws ← mkWs name files
    let r0 := w / s!"{name}-0"
    let _ ← checkTo ws r0 #["--no-kernel"]
    let v0 := verdictRows (← readJsonFile (r0 / "report.json"))
    -- not a pass on an empty condition: one mapping is weakened, one stays 'same'
    ensure (v0.any (·.2.startsWith "difference ")) s!"{name}: no weakened mapping in run 0: {v0}"
    ensure (v0.any (·.2 == "unconfirmed same")) s!"{name}: no mapping left 'same' in run 0: {v0}"
    let mut prev := r0
    for i in [1:3] do
      let ri := w / s!"{name}-{i}"
      let _ ← checkTo ws ri #["--no-kernel", "--baseline", prev.toString]
      let j ← readJsonFile (ri / "report.json")
      ensure (jArr j "changes").isEmpty s!"{name}: run {i} changed {(jArr j "changes").map fun c => c.compress}"
      ensure (verdictRows j == v0) s!"{name}: run {i} verdicts {verdictRows j}, run 0 {v0}"
      prev := ri
    let r1 := w / s!"{name}-1"
    let inc := w / s!"{name}-inc"
    let err ← checkTo ws inc #["--no-kernel", "--baseline", r1.toString, "--incremental"]
    ensure ((err.splitOn "reused [whole run]").length > 1) s!"{name}: the whole run was not reused against run 1"
    ensure ((← reportWithoutTime inc) == (← reportWithoutTime (w / s!"{name}-2")))
      s!"{name}: the reused report differs from the full run's"
    notes := notes.push s!"{name} ({v0.size} mappings)"
  return s!"{", ".intercalate notes.toList}: two baseline reruns change nothing; the whole run is reused"

/-- A changed verdict names the changed file of its group with both hashes and
the rules it gained, not a changed file of another group (issue #115). -/
def testBaselineNamesChangedSource : TestM String := do
  let w ← workRoot
  let ws ← mkWs "inc-cause" incFiles
  let base := w / "inc-cause-base"
  let _ ← checkTo ws base #["--no-kernel"]
  -- b now says every machine is human: a:Robot = b:Machine meets a:Person = b:Human
  IO.FS.writeFile (ws / "ontologies/b/o.nt") (ntFile [owlClass (B "Human"), owlClass (B "Worker"),
    owlClass (B "Machine"), subOf (B "Worker") (B "Human"), subOf (B "Machine") (B "Human")])
  -- c (its own group) changes too and must not be named
  IO.FS.writeFile (ws / "ontologies/c/o.nt") (ntFile [owlClass (C "Item"), owlClass (C "Book"),
    owlClass (C "Magazine"), subOf (C "Book") (C "Item")])
  let out := w / "inc-cause-out"
  let _ ← checkTo ws out #["--no-kernel", "--baseline", base.toString]
  let j ← readJsonFile (out / "report.json")
  let old ← readJsonFile (base / "report.json")
  let changes := jArr j "changes"
  ensure (!changes.isEmpty) "no verdict changed"
  let wasB := ((jArr old "sources").find? fun x => jStr x "file" == some "ontologies/b/o.nt").bind (jStr · "sha256")
  let nowB := sha256HexOfBytes (← IO.FS.readBinFile (ws / "ontologies/b/o.nt"))
  for ch in changes do
    let cb := ch.getObjValD "caused_by"
    let files := jArr cb "files"
    let fb := files.find? fun f => jStr f "path" == some "ontologies/b/o.nt"
    ensure fb.isSome s!"{(jStr ch "mapping").getD ""}: caused_by does not name ontologies/b/o.nt: {cb.compress}"
    ensure ((fb.bind (jStr · "old_sha256")) == wasB && (fb.bind (jStr · "new_sha256")) == some nowB)
      s!"wrong hashes for ontologies/b/o.nt: {cb.compress}"
    ensure (!(files.any fun f => jStr f "path" == some "ontologies/c/o.nt"))
      s!"a file of another group is named: {cb.compress}"
    ensure ((jStrs cb "added").any (·.startsWith "b|")) s!"the rule b gained is not in the patch: {cb.compress}"
  let md ← IO.FS.readFile (out / "report.md")
  ensure ((md.splitOn "Changed files: ontologies/b/o.nt (rules +1 -0).").length == changes.size + 1)
    s!"report.md does not give one cause line per changed verdict:\n{md}"
  return s!"{changes.size} changed verdict(s) name ontologies/b/o.nt with its old and new SHA-256 and +1 rule; ontologies/c/o.nt (another group) is not named; one line each in report.md"

/-! ## LinkML, Neo4j OGS, relations with properties and roles, conversion checks (MOL-120) -/

/-- Every rule of an ontology by kind and term names (numbers for cardinalities). -/
def ruleNames (ws : Workspace) (o : String) : Array String :=
  match ws.ontos.find? (·.name == o) with
  | none => #[]
  | some on =>
    let n (i : Nat) := (ws.sig.term i).name
    (on.rules.map fun rr =>
      let r := rr.rule
      let extra := match r with
        | .minCard _ _ k | .maxCard _ _ k => s!" {k}"
        | .enum _ vs => s!" {vs}"
        | .attr _ _ v => s!" {v}"
        | _ => ""
      s!"{Conversion.ruleKind r} {" ".intercalate (r.terms.map n)}{extra}").qsort (· < ·)

def ensureHas (have_ : Array String) (want : List String) : TestM Unit := do
  for w in want do
    ensure (have_.contains w) s!"missing rule '{w}' in {have_}"

def testYamlSubset : TestM String := do
  let src := "%YAML 1.2\n---\n# a comment\nname: shop   # trailing comment\nversion: 1.5\ncount: 3\nactive: true\nnothing: null\nlist:\n  - a\n  - 'b c'\n  - \"d\\te\"\nseq_same_indent:\n- x\n- y\nflow: [1, two, {k: v}]\nnested:\n  inner:\n    deep: yes value\nitems:\n  - id: 1\n    tags: [p, q]\n  - id: 2\nblock: |\n  line one\n  line two\nfolded: >-\n  one\n  two\nplain: a\n  folded scalar\nref: &r 7\n"
  let (j, notes) := Yaml.parse src
  let want := "{\"active\": true, \"block\": \"line one\\nline two\\n\", \"count\": 3, \"flow\": [1, \"two\", {\"k\": \"v\"}], \"folded\": \"one two\", \"items\": [{\"id\": 1, \"tags\": [\"p\", \"q\"]}, {\"id\": 2}], \"list\": [\"a\", \"b c\", \"d\\te\"], \"name\": \"shop\", \"nested\": {\"inner\": {\"deep\": \"yes value\"}}, \"nothing\": null, \"plain\": \"a folded scalar\", \"ref\": 7, \"seq_same_indent\": [\"x\", \"y\"], \"version\": 1.5}"
  let got := (Lean.Json.parse j.compress).toOption.map (·.compress)
  let exp := (Lean.Json.parse want).toOption.map (·.compress)
  ensure (got.isSome && got == exp) s!"parsed {j.compress}, expected {want}"
  ensure (notes.any fun x => (x.splitOn "anchor").length > 1) s!"the anchor &r is not listed as unread: {notes}"
  return s!"block and flow collections, quoted, block and folded scalars read as JSON; {notes.size} note(s): {notes}"

def linkmlSchema : String := "id: https://example.org/shop
name: shop
prefixes:
  shop: https://example.org/shop/
  linkml: https://w3id.org/linkml/
default_prefix: shop
imports:
  - linkml:types
classes:
  Party:
    abstract: true
  Person:
    is_a: Party
    slots: [id, email, employer]
    slot_usage:
      email:
        required: true
  Company:
    is_a: Party
    disjoint_with: [Person]
    attributes:
      size:
        range: SizeBand
      motto:
        pattern: \"^[A-Z]\"
slots:
  id:
    identifier: true
  email:
    range: string
  employer:
    range: Company
    domain: Person
    multivalued: true
    inverse: employs
  employs:
    range: Person
    multivalued: true
enums:
  SizeBand:
    permissible_values:
      small:
      large:
"

def testLinkMlReader : TestM String := do
  let dir ← mkWs "linkml-reader" [("ontologies/shop/shop.linkml.yaml", linkmlSchema)]
  let ws ← loadWorkspace dir
  let some on := ws.ontos.find? (·.name == "shop") | throw "LinkML file not read"
  ensure (on.style == "linkml") s!"style {on.style}"
  let rs := ruleNames ws "shop"
  ensureHas rs ["sub Person Party", "sub Company Party", "disj Company Person", "dom employer Person",
    "rng employer Company", "rng employs Person", "inv employer employs", "key Person id",
    "minCard Person id 1", "minCard Person email 1", "maxCard Person email 1", "maxCard Person id 1",
    "enum size [large, small]", "maxCard Company size 1"]
  ensure (!rs.contains "maxCard Person employer 1") s!"a multivalued slot got a maximum: {rs}"
  ensure (on.unread.any fun u => (u.splitOn "pattern").length > 1) s!"pattern is not listed as unread: {on.unread}"
  ensure (on.unread.any fun u => (u.splitOn "abstract").length > 1) s!"abstract is not listed as unread: {on.unread}"
  return s!"{rs.size} rules ({on.unread.size} unread, each listed): {rs}"

def ogsSchema : String := "schema: https://neo4j.com/docs/ontology-graph-spec/1.1.0/schema.json
id: shop
nodes:
  person:
    label: Person
    labels:
      identifier: Person
      implied: [Party]
    properties:
      email:
        type: STRING
        must_exist: true
        unique: true
      nick:
        type: LIST<STRING>
      level:
        type: STRING
        one_of: [gold, silver]
      code:
        type: STRING
        pattern: \"^[0-9]+$\"
  company:
    labels:
      identifier: Company
      implied: [Party]
relationships:
  works-for:
    type: WORKS_FOR
    from:
      node: person
    to:
      node: company
    properties:
      since:
        type: DATE
        must_exist: true
    extensions:
      custom:
        source: test
"

def testOgsReader : TestM String := do
  let dir ← mkWs "ogs-reader" [("ontologies/shop/shop.neo4j.yaml", ogsSchema)]
  let ws ← loadWorkspace dir
  let some on := ws.ontos.find? (·.name == "shop") | throw "OGS file not read"
  ensure (on.style == "neo4j_ogs") s!"style {on.style}"
  let rs := ruleNames ws "shop"
  ensureHas rs ["sub Person Party", "sub Company Party", "dom WORKS_FOR Person", "rng WORKS_FOR Company",
    "minCard Person email 1", "maxCard Person email 1", "key Person email", "enum level [gold, silver]",
    "maxCard Person level 1"]
  ensure (!rs.any (·.startsWith "maxCard Person nick")) s!"a LIST property got a maximum: {rs}"
  ensure (on.unread.any fun u => (u.splitOn "pattern").length > 1) s!"pattern is not listed as unread: {on.unread}"
  ensure (on.unread.any fun u => (u.splitOn "extension").length > 1) s!"extensions are not listed as unread: {on.unread}"
  return s!"{rs.size} rules ({on.unread.size} unread, each listed): {rs}"

def testRelationProperties : TestM String := do
  let pg := (Json.mkObj [
    ("schema", Json.mkObj [
      ("entity_types", Json.arr #[
        Json.mkObj [("name", "Person"), ("keys", Json.arr #["id"]), ("properties", Json.mkObj [("id", Json.mkObj [("type", "string")])])],
        Json.mkObj [("name", "Company"), ("keys", Json.arr #["id"]), ("properties", Json.mkObj [("id", Json.mkObj [("type", "string")])])]]),
      ("relation_types", Json.arr #[Json.mkObj [("name", "worksFor"), ("source", "Person"), ("target", "Company"),
        ("properties", Json.mkObj [("since", Json.mkObj [("type", "date"), ("required", true)]),
                                   ("role", Json.mkObj [("type", "string"), ("enum_values", Json.arr #["staff", "contractor"])])])]]),
      ("constraints", Json.arr #[])]),
    ("entities", Json.arr #[
      Json.mkObj [("id", "p1"), ("type", "Person"), ("properties", Json.mkObj [("id", "p1")])],
      Json.mkObj [("id", "c1"), ("type", "Company"), ("properties", Json.mkObj [("id", "c1")])]]),
    ("relations", Json.arr #[Json.mkObj [("id", "r1"), ("type", "worksFor"), ("source", "p1"), ("target", "c1"),
      ("properties", Json.mkObj [("since", "2020-01-01"), ("role", "staff")])]])]).compress
  let dir ← mkWs "relation-properties" [("ontologies/pg/pg.json", pg)]
  let ws ← loadWorkspace dir
  let rs := ruleNames ws "pg"
  let R := "worksFor relationship"
  ensureHas rs [s!"dom {R}.source {R}", s!"rng {R}.source Person", s!"rng {R}.target Company",
    s!"minCard {R} {R}.source 1", s!"maxCard {R} {R}.target 1",
    s!"dom {R}.since {R}", s!"minCard {R} {R}.since 1", s!"maxCard {R} {R}.since 1",
    s!"enum {R}.role [staff, contractor]", "dom worksFor Person", "rng worksFor Company",
    s!"isA {R}", s!"edge {R}.source", s!"edge {R}.target", s!"attr {R}.since 2020-01-01", s!"attr {R}.role staff",
    "edge worksFor"]
  ensure (rs.any (·.startsWith s!"chain inverse of {R}.source {R}.target worksFor")) s!"the relationship class is not tied to worksFor: {rs}"
  let mine := rs.filter fun x => (x.splitOn R).length > 1
  return s!"worksFor keeps its edge and gets a relationship class with {mine.size} rules"

def testNaryRelation : TestM String := do
  let role (n t : String) := Json.mkObj [("name", Json.str n), ("type", Json.str t)]
  let pg := (Json.mkObj [
    ("schema", Json.mkObj [
      ("entity_types", Json.arr (#["Buyer", "Seller", "Product"].map fun t =>
        Json.mkObj [("name", Json.str t), ("keys", Json.arr #["id"]), ("properties", Json.mkObj [("id", Json.mkObj [("type", "string")])])])),
      ("relation_types", Json.arr #[Json.mkObj [("name", "Sale"),
        ("roles", Json.arr #[role "buyer" "Buyer", role "seller" "Seller",
          Json.mkObj [("name", "item"), ("type", "Product"), ("multivalued", true)]]),
        ("properties", Json.mkObj [("price", Json.mkObj [("type", "number"), ("required", true)])])]]),
      ("constraints", Json.arr #[])]),
    ("entities", Json.arr (#[("b1", "Buyer"), ("s1", "Seller"), ("x1", "Product"), ("x2", "Product")].map fun (i, t) =>
      Json.mkObj [("id", Json.str i), ("type", Json.str t), ("properties", Json.mkObj [("id", Json.str i)])])),
    ("relations", Json.arr #[Json.mkObj [("id", "sale1"), ("type", "Sale"),
      ("roles", Json.mkObj [("buyer", "b1"), ("seller", "s1"), ("item", Json.arr #["x1", "x2"])]),
      ("properties", Json.mkObj [("price", 10)])]])]).compress
  let dir ← mkWs "nary-relation" [("ontologies/pg/pg.json", pg)]
  let ws ← loadWorkspace dir
  let rs := ruleNames ws "pg"
  ensureHas rs ["dom Sale.buyer Sale", "rng Sale.buyer Buyer", "rng Sale.seller Seller", "rng Sale.item Product",
    "minCard Sale Sale.buyer 1", "maxCard Sale Sale.buyer 1", "minCard Sale Sale.item 1",
    "minCard Sale Sale.price 1", "isA Sale", "edge Sale.buyer", "edge Sale.seller", "attr Sale.price 10"]
  ensure (!rs.contains "maxCard Sale Sale.item 1") s!"a multivalued role got a maximum: {rs}"
  ensure ((rs.filter (· == "edge Sale.item")).size == 2) s!"two items expected: {rs}"
  ensure (!rs.any (·.startsWith "chain")) s!"an n-ary relation has no binary property to tie to: {rs}"
  let mine := rs.filter fun x => (x.splitOn "Sale").length > 1
  return s!"three roles and a property as a class: {mine.size} rules"

def testConversionCheck : TestM String := do
  let ttl := "@prefix owl: <http://www.w3.org/2002/07/owl#> .
@prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> .
@prefix : <https://example.org/shop/> .
:Party a owl:Class .
:Person a owl:Class ; rdfs:subClassOf :Party .
:Company a owl:Class ; rdfs:subClassOf :Party ; owl:disjointWith :Person .
:employer a owl:ObjectProperty ; rdfs:domain :Person ; rdfs:range :Company .
:employs a owl:ObjectProperty ; owl:inverseOf :employer .
"
  let lm := "id: https://example.org/shop
name: shop
prefixes:
  shop: https://example.org/shop/
default_prefix: shop
classes:
  Party: {}
  Person:
    is_a: Party
    slots: [employer]
    slot_usage:
      employer:
        required: true
  Company:
    is_a: Party
slots:
  employer:
    range: Company
    domain: Person
    multivalued: true
"
  let md := "## Not imported into LinkML\n\n- Inverse property that is not supported (1 item): employs: employer\n"
  let dir ← mkWs "conversion-check" [("shop.ttl", ttl), ("shop.linkml.yaml", lm), ("page.md", md)]
  let (res, g) ← Conversion.run (dir / "shop.ttl") (dir / "shop.linkml.yaml") (some md)
  let res ← Conversion.runKernel res (dir / "proofs") res.oAll res.cAll
  let j := res.toJson g res.oAll res.cAll
  let n (k : String) : Nat := (j.getObjValAs? Nat k).toOption.getD 0
  let rows := (j.getObjValD "rows").getArr?.toOption.getD #[]
  let st (status kind : String) : Array String := rows.filterMap fun r =>
    if (r.getObjValAs? String "status").toOption == some status && (r.getObjValAs? String "kind").toOption == some kind then
      (r.getObjValAs? String "text").toOption else none
  ensure (st "lost" "disj" == #["Nothing is both Company and Person."]) s!"lost disjointness: {st "lost" "disj"}"
  ensure (st "lost" "inv" == #["employer is the inverse of employs."] || st "lost" "inv" == #["employs is the inverse of employer."]) s!"lost inverse: {st "lost" "inv"}"
  ensure (st "added" "minCard" == #["Every Person has at least 1 employer."]) s!"added minimum: {st "added" "minCard"}"
  ensure (n "preserved" == 4) s!"preserved {n "preserved"}, expected 4 (two subclasses, domain, range)"
  ensure (n "lost_not_warned" == 1) s!"unwarned losses {n "lost_not_warned"}, expected 1 (the disjointness)"
  let k := j.getObjValD "kernel"
  let kp := (k.getObjValAs? Nat "proofs").toOption.getD 0
  let kc := (k.getObjValAs? Nat "countermodels").toOption.getD 0
  ensure (kp ≥ 4 && kc ≥ 2) s!"kernel proofs {kp}, countermodels {kc}: {k.compress}"
  ensure ((k.getObjValAs? Nat "axiom_audit_refused").toOption == some 0) s!"axiom audit: {k.compress}"
  return s!"{n "preserved"} preserved, {n "lost"} lost ({n "lost_not_warned"} not warned), {n "added"} added; kernel: {kp} proofs, {kc} countermodels"

/-! ## Ontology Anything's loss_report (MOL-122) -/

/-- One verdict of an `oa-loss` report: (verdict, found kept, found total). -/
def oaVerdict (j : Json) (fmt feature : String) : String × Nat × Nat :=
  let fs := ((j.getObjValD "formats").getArr?.toOption.getD #[]).find? (jStr · "format" == some fmt)
  let f := fs.bind fun x => ((x.getObjValD "features").getArr?.toOption.getD #[]).find? (jStr · "feature" == some feature)
  match f with
  | some x =>
    let fd := x.getObjValD "found"
    ((jStr x "verdict").getD "", (fd.getObjValAs? Nat "kept").toOption.getD 0, (fd.getObjValAs? Nat "total").toOption.getD 0)
  | none => ("missing", 0, 0)

/-- MOL-122: the committed Ontology Anything run (`bench/oa-loss/run`) is checked
as stored, then with faults put into its outputs and its reports: a dropped
`owl:SymmetricProperty` and a dropped `rdfs:subClassOf` are "claimed kept, found
lost"; a report that lists a kept `transitive` as lost is "claimed lost, found
kept"; taking the asserted superseded triple out of the Turtle output makes its
`fact_status` agree, and dropping the retracted node's status breaks it again. -/
def testOaLossMismatch : TestM String := do
  let src : System.FilePath := "bench/oa-loss/run"
  let names := ["property_graph.json", "turtle.ttl", "json_ld.jsonld", "neo4j_csv/schema.ogs.json",
    "loss_report/turtle.json", "loss_report/json_ld.json", "loss_report/neo4j_csv.json"]
  let mut files : List (String × String) := []
  for n in names do files := files ++ [(n, ← IO.FS.readFile (src / n))]
  let ttl := (files.lookup "turtle.ttl").getD ""
  let rep := (files.lookup "loss_report/turtle.json").getD ""
  let check (case : String) (edits : List (String × String)) : TestM Json := do
    let fs := files.map fun (n, c) => match edits.lookup n with | some c' => (n, c') | none => (n, c)
    let dir ← mkWs s!"oa-loss-{case}" fs
    let (j, _) ← OaLoss.run dir none
    return j
  -- as stored
  let j0 ← check "clean" []
  ensure (oaVerdict j0 "turtle" "symmetric" == ("agree", 1, 1)) s!"turtle symmetric: {oaVerdict j0 "turtle" "symmetric"}"
  ensure (oaVerdict j0 "turtle" "asymmetric" == ("agree", 1, 1)) s!"turtle asymmetric: {oaVerdict j0 "turtle" "asymmetric"}"
  ensure (oaVerdict j0 "json_ld" "facts" == ("agree", 18, 18)) s!"json_ld facts: {oaVerdict j0 "json_ld" "facts"}"
  ensure (oaVerdict j0 "json_ld" "held_facts" == ("agree", 1, 1)) s!"json_ld held: {oaVerdict j0 "json_ld" "held_facts"}"
  ensure (oaVerdict j0 "turtle" "fact_status" == ("claimed kept, found lost", 1, 2)) s!"turtle status: {oaVerdict j0 "turtle" "fact_status"}"
  ensure (oaVerdict j0 "neo4j_csv" "symmetric" == ("claimed kept, found lost", 0, 1)) s!"ogs symmetric: {oaVerdict j0 "neo4j_csv" "symmetric"}"
  ensure (oaVerdict j0 "neo4j_csv" "ogs_native:constraints" == ("agree", 0, 5)) s!"ogs native constraints: {oaVerdict j0 "neo4j_csv" "ogs_native:constraints"}"
  -- faults the report does not know of
  let j1 ← check "no-symmetric" [("turtle.ttl", ttl.replace " , owl:SymmetricProperty" "")]
  ensure (oaVerdict j1 "turtle" "symmetric" == ("claimed kept, found lost", 0, 1)) s!"dropped symmetric: {oaVerdict j1 "turtle" "symmetric"}"
  let j2 ← check "no-subclass" [("turtle.ttl", ttl.replace "    rdfs:subClassOf oa:Agent ;\n" "")]
  let (v2, k2, t2) := oaVerdict j2 "turtle" "inheritance"
  ensure (v2 == "claimed kept, found lost" && k2 < t2 && t2 == 3) s!"dropped subClassOf: {(v2, k2, t2)}"
  -- a report that calls a kept rule lost
  let repJ ← match Json.parse rep with | .ok r => pure r | .error e => throw e
  let pres := (jStrs repJ "preserved_features").filter (· != "transitive")
  let losses := (jArr repJ "losses").push (Json.mkObj [("feature", "transitive"), ("count", (1 : Nat)),
    ("severity", "warning"), ("reason", "turtle format does not carry owl:TransitiveProperty axioms")])
  let rep3 := (repJ.setObjVal! "preserved_features" (Json.arr (pres.map Json.str))).setObjVal! "losses" (Json.arr losses)
  let j3 ← check "lost-claim" [("loss_report/turtle.json", rep3.compress)]
  ensure (oaVerdict j3 "turtle" "transitive" == ("claimed lost, found kept", 1, 1)) s!"claimed lost: {oaVerdict j3 "turtle" "transitive"}"
  -- the status: the superseded triple taken out agrees; the retracted node unmarked does not
  let fixed := ttl.replace "ent:organization_f929515fb74a , ent:organization_7e2c07a30bd2 ." "ent:organization_7e2c07a30bd2 ."
  ensure (fixed != ttl) "the superseded triple was not found in the stored Turtle output"
  let j4 ← check "status-fixed" [("turtle.ttl", fixed)]
  ensure (oaVerdict j4 "turtle" "fact_status" == ("agree", 2, 2)) s!"fixed status: {oaVerdict j4 "turtle" "fact_status"}"
  let j5 ← check "status-unmarked" [("turtle.ttl", fixed.replace "    oa:factStatus \"retracted\" ;\n" "")]
  ensure (oaVerdict j5 "turtle" "fact_status" == ("claimed kept, found lost", 1, 2)) s!"unmarked retracted: {oaVerdict j5 "turtle" "fact_status"}"
  let n (j : Json) := (j.getObjValAs? Nat "mismatch_count").toOption.getD 0
  return s!"stored run: {n j0} disagreements; dropped symmetric, dropped subClassOf, unmarked status and a kept rule reported lost all caught; the superseded triple taken out agrees"

/-- MOL-121: every export read back gives the original's rules; a rule an export
loses without listing it, or adds, fails the round trip (fault injection). -/
def testExportRoundTrip : TestM String := do
  let ttl := "@prefix owl: <http://www.w3.org/2002/07/owl#> .
@prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> .
@prefix : <https://example.org/hr/> .
:Person a owl:Class .
:Company a owl:Class ; owl:disjointWith :Person .
:worksFor a owl:ObjectProperty ; rdfs:domain :Person ; rdfs:range :Company .
:manages a owl:ObjectProperty ; rdfs:domain :Person ; rdfs:range :Company ; rdfs:subPropertyOf :worksFor .
:knows a owl:ObjectProperty , owl:SymmetricProperty ; rdfs:domain :Person ; rdfs:range :Person .
:mentors a owl:ObjectProperty ; rdfs:domain :Person ; rdfs:range :Person .
:coaches a owl:ObjectProperty ; rdfs:domain :Person ; rdfs:range :Person ; rdfs:subPropertyOf :knows , :mentors .
:partOf a owl:ObjectProperty , owl:TransitiveProperty ; rdfs:domain :Company ; rdfs:range :Company .
:homepage a owl:ObjectProperty ; rdfs:domain :Person .
"
  let dir ← mkWs "export-roundtrip" [("ontologies/hr/hr.ttl", ttl)]
  let ws ← loadWorkspace dir
  let a ← analyze ws
  let oa := runConceptsReport a
  let r := RoundTrip.ontologyAnything a oa
  ensure r.ok s!"clean export: silent {r.silent.map (·.text)}, added {r.added}"
  ensure (r.carried ≥ 13) s!"carried {r.carried}, expected 6 domains, 6 ranges, 2 characteristics and 1 single-parent subProp"
  -- listed losses: the disjointness (no place in a schema), homepage's domain (no range), and coaches's 2 multi-parent subProp rules
  let notCarriedObj := (oa.getObjValD "not_exported").getObjValD "not_carried"
  let disjN := (notCarriedObj.getObjValD "disj").getNat?.toOption
  ensure (disjN == some 1) s!"disj not listed: {disjN}"
  let subPropN := (notCarriedObj.getObjValD "subProp").getNat?.toOption
  ensure (subPropN == some 2) s!"multi-parent subProp not listed in not_carried: {subPropN}"
  ensure ((r.lost.filter fun l => l.kind == "subProp" && l.declared.isSome).size == 2)
    s!"multi-parent subProp not marked declared: {r.lost.map fun l => (l.kind, l.declared, l.text)}"
  ensure (r.lost.any fun l => l.kind == "dom" && l.declared.isSome) s!"homepage's one-sided domain not listed: {r.lost.map (·.text)}"
  -- fault 1: drop the symmetric constraint
  let sch := oa.getObjValD "ontology_anything_schema"
  let cons := (sch.getObjValD "constraints").getArr?.toOption.getD #[]
  ensure (cons.any fun c => (c.getObjValAs? String "kind").toOption == some "symmetric") s!"no symmetric constraint: {cons}"
  let drop := cons.filter fun c => (c.getObjValAs? String "kind").toOption != some "symmetric"
  let r1 := RoundTrip.ontologyAnything a (oa.setObjVal! "ontology_anything_schema" (sch.setObjVal! "constraints" (Json.arr drop)))
  ensure (!r1.ok && r1.silent.any (·.kind == "symm")) s!"dropped symmetric not caught: {r1.silent.map (·.text)}"
  -- fault 2: change worksFor's target: a lost range and an added one
  let rts := (sch.getObjValD "relation_types").getArr?.toOption.getD #[]
  let rts2 := rts.map fun t => if (t.getObjValAs? String "name").toOption == some "worksFor" then t.setObjVal! "target" (Json.str "Person") else t
  let r2 := RoundTrip.ontologyAnything a (oa.setObjVal! "ontology_anything_schema" (sch.setObjVal! "relation_types" (Json.arr rts2)))
  ensure (!r2.ok && r2.silent.any (·.kind == "rng") && !r2.added.isEmpty) s!"changed range not caught: lost {r2.silent.map (·.text)}, added {r2.added}"
  -- fault 3: drop subclass_of from single-parent manages; must still be caught as lost_silently despite coaches's 2 declared multi-parent subProps
  let stripSubclass (t : Json) : Json := match t with
    | .obj kv => Json.mkObj (kv.toArray.toList.filter (·.1 != "subclass_of"))
    | other => other
  let rts3 := rts.map fun t => if (t.getObjValAs? String "name").toOption == some "manages" then stripSubclass t else t
  let rSub := RoundTrip.ontologyAnything a (oa.setObjVal! "ontology_anything_schema" (sch.setObjVal! "relation_types" (Json.arr rts3)))
  ensure (!rSub.ok && rSub.silent.size == 1 && rSub.silent[0]!.kind == "subProp")
    s!"dropped single-parent subclass_of not caught: {rSub.silent.map (·.text)}"
  -- Auto Ontology MCP: the term relations are the proved mappings; drop one and it is lost
  let rep := Json.mkObj [("mappings", Json.arr #[
    Json.mkObj [("source", "a:Person"), ("target", "b:Human"), ("status", "match"), ("relation", "same")],
    Json.mkObj [("source", "a:Staff"), ("target", "b:Human"), ("status", "difference"), ("relation", "narrower")],
    Json.mkObj [("source", "a:Firm"), ("target", "b:Human"), ("status", "difference"), ("relation", "disjoint")],
    Json.mkObj [("source", "a:Thing"), ("target", "b:Thing"), ("status", "unconfirmed"), ("relation", "same")]])]
  let aom := exportAom rep
  let r3 := RoundTrip.autoOntologyMcp rep aom
  ensure (r3.ok && r3.carried == 3) s!"aom round trip: carried {r3.carried}, lost {r3.lost.map (·.text)}, added {r3.added}"
  let trs := (aom.getObjValD "term_relations").getArr?.toOption.getD #[]
  let r4 := RoundTrip.autoOntologyMcp rep (aom.setObjVal! "term_relations" (Json.arr (trs.extract 1 trs.size)))
  ensure (!r4.ok && r4.silent.size == 1) s!"dropped term relation not caught: {r4.silent.map (·.text)}"
  return s!"ontology-anything: {r.carried} carried, {r.lost.size} listed losses; 3 injected faults caught; auto-ontology-mcp: {r3.carried} of 3, 1 injected loss caught"

/-- MOL-121: a semantic diff of two versions in different notations: a lost
disjointness with a LinkML patch that reads back exactly, an emptied class, and
facts the new rules contradict. -/
def testSemDiff : TestM String := do
  let v1 := "@prefix owl: <http://www.w3.org/2002/07/owl#> .
@prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> .
@prefix : <https://example.org/shop/> .
:Party a owl:Class .
:Person a owl:Class ; rdfs:subClassOf :Party .
:Company a owl:Class ; rdfs:subClassOf :Party ; owl:disjointWith :Person .
:Manager a owl:Class ; rdfs:subClassOf :Person .
:bob a :Manager .
"
  let v2 := "@prefix owl: <http://www.w3.org/2002/07/owl#> .
@prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> .
@prefix : <https://example.org/shop/> .
:Party a owl:Class .
:Person a owl:Class ; rdfs:subClassOf :Party .
:Company a owl:Class ; rdfs:subClassOf :Party ; owl:disjointWith :Person .
:Manager a owl:Class ; rdfs:subClassOf :Person , :Company .
"
  let lm := "id: https://example.org/shop
name: shop
prefixes:
  shop: https://example.org/shop/
default_prefix: shop
classes:
  Party: {}
  Person:
    is_a: Party
  Company:
    is_a: Party
  Manager:
    is_a: Person
"
  let dir ← mkWs "semdiff" [("v1.ttl", v1), ("v2.ttl", v2), ("v3.linkml.yaml", lm)]
  let (r, g) ← SemDiff.run (dir / "v1.ttl") (dir / "v2.ttl") #[] none (dir / "w1")
  ensure (r.verdict == "breaking") s!"verdict {r.verdict}"
  ensure (r.emptied.map (fun e => (g.term e.cls).name) == #["Manager"]) s!"emptied {r.emptied.size}"
  ensure r.dataBroken.isSome "bob's facts not caught"
  ensure (r.added.size == 1 && r.lost.isEmpty) s!"added {r.added.size}, lost {r.lost.size}"
  let (r2, _) ← SemDiff.run (dir / "v1.ttl") (dir / "v3.linkml.yaml") #[] none (dir / "w2")
  ensure (r2.verdict == "breaking" && r2.lost.size == 1 && r2.lost[0]!.rule matches .disj ..) s!"Turtle to LinkML: {r2.summary}"
  let ok := r2.patches.any fun (_, x) => match x with | .ok (s, c) => s.form == "LinkML" && c.ok | _ => false
  ensure ok "no LinkML patch that reads back exactly"
  let (r3, _) ← SemDiff.run (dir / "v2.ttl") (dir / "v2.ttl") #[] none (dir / "w3")
  ensure (r3.verdict == "no rule change") s!"same file: {r3.verdict}"
  return s!"{r.summary}; Turtle to LinkML: {r2.summary}, restored in LinkML"

def propRow (o : Out) (src dst : String) : TestM Json := do
  let some r := row? o src dst | throw s!"no row {src} / {dst}"
  return r

/-- MOL-138: a property mapping that adds a domain, a subproperty or functionality
is not a match. The same shapes with no new rule stay 'same'. -/
def testPropertyNewRulesBlockMatch : TestM String := do
  let o ← check "Tests/data/property-new-rules"
  for (src, dst) in [("a:writes", "b:authors"), ("a:reviews", "b:evaluates"), ("a:knows", "b:acquaintedWith")] do
    let r ← propRow o src dst
    ensure (jStr r "status" == some "difference") s!"{src}: {(jStr r "status").getD ""}"
    ensure (jStr r "relation" == some "broader") s!"{src} relation {(jStr r "relation").getD ""}"
    ensure (jStr r "reason" == some "weakened_new_rule") s!"{src} reason {(jStr r "reason").getD ""}"
  let titles := (jArr o.json "items").filter fun it => jStr it "kind" == some "new_property_rule"
  ensure (titles.any fun it => (((jStr it "title").getD "").splitOn "Every subject of reviews (a) is a member of Staff (a).").length > 1)
    "no item for the new domain of reviews"
  ensure ((o.json.getObjValD "summary" |>.getObjValAs? Nat "new_rules_after_selection").toOption == some 0)
    "a new property rule stayed in the kept merge"
  let ko ← check "Tests/data/property-new-rules" .ko
  ensure ((jArr ko.json "items").any fun it => (((jStr it "title").getD "").splitOn "에 새 규칙이 생긴다").length > 1)
    "Korean report does not say a new rule appeared"
  let c ← check "Tests/data/property-clean"
  for (src, dst) in [("a:writes", "b:authors"), ("a:reviews", "b:evaluates"), ("a:knows", "b:acquaintedWith")] do
    let r ← propRow c src dst
    ensure (jStr r "status" == some "match" && jStr r "relation" == some "same")
      s!"clean {src}: {(jStr r "status").getD ""} {(jStr r "relation").getD ""}"
  return "property mappings that add a domain, a subproperty or functionality are difference; the same mappings with no new rule stay match"

/-- MOL-138: joining a property to its inverse leaves it with no possible pair, so the mapping is refuted. -/
def testPropertyReversedRefuted : TestM String := do
  let o ← check "Tests/data/property-reversed"
  let r ← propRow o "a:writes" "b:writtenBy"
  ensure (jStr r "status" == some "discarded") s!"status {(jStr r "status").getD ""}"
  ensure (jStr r "reason" == some "refuted") s!"reason {(jStr r "reason").getD ""}"
  ensure ((jStr r "relation").isNone) s!"relation kept: {(jStr r "relation").getD ""}"
  let want := "The merge makes a relation or attribute unusable: No pair can be linked by writes (a)."
  ensure ((jArr o.json "items").any fun it =>
      jStr it "kind" == some "relation_unusable" && jStr it "title" == some want)
    "no unusable item for writes"
  let ko ← check "Tests/data/property-reversed" .ko
  ensure ((jArr ko.json "items").any fun it =>
      (((jStr it "title").getD "").splitOn "병합하면").length > 1 &&
      (((jStr it "title").getD "").splitOn "쌍은 하나도 있을 수 없다").length > 1)
    "Korean report does not say the merge leaves no pair"
  return "a reversed property mapping is discarded: the merge leaves writes with no possible pair"

/-- MOL-138: 'some pair is shared' is not a rule the judge states, so overlaps on a property stays unconfirmed.
Disjointness of properties is a rule, and that mapping is a difference. -/
def testPropertyOverlapNotConfirmed : TestM String := do
  let o ← check "Tests/data/property-overlap"
  let w ← propRow o "a:writes" "b:authors"
  ensure (jStr w "status" == some "unconfirmed") s!"writes status {(jStr w "status").getD ""}"
  ensure (jStr w "reason" == some "relation_states_no_rule") s!"writes reason {(jStr w "reason").getD ""}"
  let k ← propRow o "a:knows" "b:acquaintedWith"
  ensure (jStr k "status" == some "difference" && jStr k "relation" == some "disjoint")
    s!"knows {(jStr k "status").getD ""} {(jStr k "relation").getD ""}"
  ensure ((jArr o.json "items").all fun it => jStr it "kind" != some "new_property_rule")
    "an overlaps mapping was reported as a new property rule"
  return "property overlaps stays unconfirmed; property disjointness is a difference"

/-- A class equivalent to `hasSelf` on an irreflexive property is empty. -/
def testSelfIrreflEmpty : TestM String := do
  let ttl := String.intercalate "\n" [
    "@prefix : <http://ex.test/s#> .",
    "@prefix owl: <http://www.w3.org/2002/07/owl#> .",
    "@prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> .",
    "@prefix xsd: <http://www.w3.org/2001/XMLSchema#> .",
    ":C a owl:Class ;",
    "  owl:equivalentClass [ a owl:Restriction ; owl:onProperty :p ; owl:hasSelf \"true\"^^xsd:boolean ] .",
    ":p a owl:ObjectProperty , owl:IrreflexiveProperty ."
  ] ++ "\n"
  let d ← mkWs "self-irrefl" [("ontologies/s/s.ttl", ttl)]
  let o ← check d
  let empty := (jArr o.json "items").filterMap fun it =>
    if jStr it "kind" == some "empty_in_ontology" then (jStrs it "concepts")[0]? else none
  ensure (empty.contains "s:C") s!"C is not empty: {empty}"
  let some itC := (jArr o.json "items").find? fun it =>
    jStr it "kind" == some "empty_in_ontology" && (jStrs it "concepts")[0]? == some "s:C"
    | throw "no item for C"
  ensure ((jArr itC "verdicts").any fun v => jStr v "verdict" == some "proved")
    s!"C's emptiness is not proved: {itC.compress}"
  let some t := (jArr o.json "ontologies").find? (jStr · "name" == some "s") | throw "no ontology s"
  let un := jStrs t "unread"
  ensure (!(un.any fun u => (u.splitOn "hasSelf").length > 1 || (u.splitOn "restriction on").length > 1 ||
      (u.splitOn "definition by conditions").length > 1))
    s!"hasSelf still unread: {un}"
  let ws ← loadWorkspace d
  let some onto := ws.ontos.find? (·.name == "s") | throw "ontology s not read"
  let rs := onto.rules.toList.map (·.rule)
  ensure (rs.any fun r => match r with | .self .. => true | _ => false) s!"reader did not give self ({rs.length} rules)"
  ensure (rs.any fun r => match r with | .irrefl _ => true | _ => false) "reader did not give irrefl"
  return s!"C empty and proved; unread: {un}"

/-- `p` below the inverse of `q` swaps a pair, so a `p` edge lands in `q`'s range. -/
def testSubpropInverseSwaps : TestM String := do
  let ttl := String.intercalate "\n" [
    "@prefix : <http://ex.test/sw#> .",
    "@prefix owl: <http://www.w3.org/2002/07/owl#> .",
    "@prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> .",
    ":D a owl:Class .",
    ":E a owl:Class .",
    ":D owl:disjointWith :E .",
    ":p a owl:ObjectProperty .",
    ":q a owl:ObjectProperty .",
    ":q rdfs:range :D .",
    ":a a :E .",
    ":a :p :b .",
    ":p rdfs:subPropertyOf [ owl:inverseOf :q ] ."
  ] ++ "\n"
  let d ← mkWs "subprop-inv" [("ontologies/sw/sw.ttl", ttl)]
  let ws ← loadWorkspace d
  let some onto := ws.ontos.find? (·.name == "sw") | throw "ontology sw not read"
  ensure (!(onto.unread.any fun u => (u.splitOn "subproperty of an expression").length > 1))
    s!"inverse subproperty still unread: {onto.unread}"
  let pIri := "http://ex.test/sw#p"
  let qIri := "http://ex.test/sw#q"
  let some p := ws.sig.lookup pIri | throw "no p"
  let some q := ws.sig.lookup qIri | throw "no q"
  let some aux := ws.sig.lookup ("_aux:inv:" ++ iriKey qIri) | throw s!"no inverse of q: {onto.unread}"
  let rs := onto.rules.toList.map (·.rule)
  ensure (rs.any (· == .subProp p aux)) s!"p is not below the inverse of q ({rs.length} rules)"
  ensure (rs.any (· == .inv aux q)) "the inverse of q is not tied by inv"
  let out ← check d
  let some it := out.items.find? (·.kind == .selfContra)
    | throw s!"no ontology contradiction; unread {onto.unread}"
  let support := (it.rules.map (·.rule)).toList
  ensure ((judge support .incons).isProved)
    s!"judge does not prove the swapped pair contradicts the range ({support.length} rules)"
  return "p below the inverse of q swaps the pair, and the range clash is proved"

def tests : List TestCase := [
  ⟨"preserve_source_fingerprints", testSourceFingerprints⟩,
  ⟨"preserve_derived_outputs", testDerivedOutputs⟩,
  ⟨"preserve_inert_bounded_reading", testInertBoundedReading⟩,
  ⟨"preserve_statement_patch", testStatementPatch⟩,
  ⟨"shallow_depth_first", testShallowDepthFirst⟩,
  ⟨"unseen_gap_regressions", testUnseenGaps⟩,
  ⟨"unseen2_gap_regressions", testUnseen2Gaps⟩,
  ⟨"reader_three_notations_same_value", testThreeNotations⟩,
  ⟨"yaml_subset_parser", testYamlSubset⟩,
  ⟨"linkml_reader_rules", testLinkMlReader⟩,
  ⟨"ogs_reader_rules", testOgsReader⟩,
  ⟨"relation_properties_reified", testRelationProperties⟩,
  ⟨"nary_relation_reified", testNaryRelation⟩,
  ⟨"conversion_check_lost_added", testConversionCheck⟩,
  ⟨"oa_loss_report_mismatch_caught", testOaLossMismatch⟩,
  ⟨"export_roundtrip_no_silent_loss", testExportRoundTrip⟩,
  ⟨"semdiff_versions_across_notations", testSemDiff⟩,
  ⟨"property_new_rules_block_match", testPropertyNewRulesBlockMatch⟩,
  ⟨"property_reversed_refuted", testPropertyReversedRefuted⟩,
  ⟨"property_overlap_not_confirmed", testPropertyOverlapNotConfirmed⟩,
  ⟨"reasoner_gap_regressions", testReasonerGaps⟩,
  ⟨"minimality_regression", testMinimalityRegression⟩,
  ⟨"reader_all_vs_one_of_domain", testAllVsOneOf⟩,
  ⟨"contract_property_graph_example_reads", testContractPropertyGraph⟩,
  ⟨"demo_matches_expected", testDemoExpected⟩,
  ⟨"parallel_tasks_same_report", testParallelSameReport⟩,
  ⟨"demo_report_shows_merge_declarations_rates", testDemoShows⟩,
  ⟨"readme_commands_reproduce_demo", testReadmeCommands⟩,
  ⟨"trilogy_three_matches", testTrilogy⟩,
  ⟨"rerun_three_matches", testRerun⟩,
  ⟨"export_passes_contract_schemas", testExportContract⟩,
  ⟨"export_join_names_from_output", testJoinNames⟩,
  ⟨"iri_public_term_new_rule", testPublicTermRule⟩,
  ⟨"unmarked_iri_refuted_is_discarded", testUnmarkedIri⟩,
  ⟨"power_shown_and_no_trust_no_match", testPowerAndTrust⟩,
  ⟨"match_needs_distinguishable_target", testMatchNeedsDistinguishableTarget⟩,
  ⟨"ai_typed_cases_test_not_ground", testAiTypedCasesTestNotGround⟩,
  ⟨"buyer_seller_symmetry_residual_then_decided", testBuyerSeller⟩,
  ⟨"harmless_changes_keep_verdicts", testHarmless⟩,
  ⟨"self_contradiction_reported", testSelfContradiction⟩,
  ⟨"items_minimal_case_action_plain_text", testItems⟩,
  ⟨"new_ontology_keeps_verdicts", testNewOntology⟩,
  ⟨"baseline_reports_changed_verdicts", testBaseline⟩,
  ⟨"mapping_membership", testMappingMembership⟩,
  ⟨"baseline_rerun_settles", testBaselineRerunSettles⟩,
  ⟨"baseline_names_changed_source", testBaselineNamesChangedSource⟩,
  ⟨"incremental_matches_full", testIncrementalMatchesFull⟩,
  ⟨"self_irrefl_empty", testSelfIrreflEmpty⟩,
  ⟨"subprop_inverse_swaps", testSubpropInverseSwaps⟩,
  ⟨"reader_undeclared_rdfs_terms", testUndeclaredRdfs⟩,
  ⟨"reader_turtle_rdfxml_same_as_ntriples", testTurtleRdfXml⟩,
  ⟨"reader_unread_files_listed_exit_2", testUnreadFiles⟩,
  ⟨"reader_owl_xml", testOwlXmlReader⟩,
  ⟨"reader_owl_functional", testOwlFunctionalReader⟩,
  ⟨"reader_owl_manchester", testOwlManchesterReader⟩,
  ⟨"reader_sql_ddl", testSqlDdlReader⟩,
  ⟨"reader_json_schema", testJsonSchemaReader⟩,
  ⟨"cross_format_mapping_verification", testCrossFormatMapping⟩,
  ⟨"all_some_values_empty_found", testAllSomeEmpty⟩,
  ⟨"owl2_dl_axioms_and_reverse_defs", testOwl2DlAxioms⟩,
  ⟨"literal_tag_and_datatype_soundness", testLiteralSoundness⟩,
  ⟨"owl2_dl_func_maxcard_oneof_disj", testOwl2DlFuncMaxCardOneOf⟩,
  ⟨"schema_review_held_facts", testSchemaReview⟩,
  ⟨"schema_review_shadow_blind_spots", testSchemaReviewShadow⟩,
  ⟨"reader_rdf_individual_values", testRdfValues⟩,
  ⟨"fact_conflict_detection", testFactConflictDetection⟩,
  ⟨"fact_conflict_temporal", testFactConflictTemporal⟩,
  ⟨"fact_conflict_temporal_fullwidth_and_separators", testFactConflictTemporalFullwidth⟩,
  ⟨"fact_conflict_export", testFactConflictExport⟩,
  ⟨"property_graph_relation_inheritance_and_held_review", testPropertyGraphRelationInheritance⟩,
  ⟨"reader_rdf_haskey_and_datatype_oneof", testRdfHasKeyAndDatatypeOneOf⟩,
  ⟨"reader_owl_key_and_datatype_oneof", testOwlKeyAndDatatypeOneOf⟩,
  ⟨"ai_decisions_reject_unbacked_mappings_and_cases", testAiDecisionGuardrailReject⟩,
  ⟨"ai_decisions_evidence_cases_resolve_residual", testAiDecisionEvidenceCases⟩,
  ⟨"layer_authority_parsing_report_and_warnings", testLayerAuthority⟩,
  ⟨"kernel_consistency_and_refutation", testKernelConsistencyAndRefutation⟩,
  ⟨"data_disagrees_kernel_proof", testDataDisagreesKernelProof⟩,
  ⟨"overlap_sweep_shortcut", testOverlapSweep⟩,
  ⟨"witness_depth_parameterized_and_progressive", testDeepWitnessDepth⟩,
  ⟨"proof_carrying_checker_and_extended_owl", testProofCarryingChecker⟩,
  ⟨"finite_model_finder_and_kernel_verification", testFiniteModelFinder⟩,
  ⟨"infinite_model_pattern_detection_and_report", testInfiniteModelPatterns⟩,
  ⟨"expansion_questions_coverage", testExpansionQuestions⟩,
  ⟨"expansion_evidence_discrimination", testExpansionEvidence⟩,
  ⟨"expansion_incremental_impact", testExpansionIncremental⟩,
  ⟨"expansion_concepts_synthesis", testExpansionConcepts⟩,
  ⟨"sha256_vectors", testSha256Vectors⟩,
  ⟨"certificate_forgeries", testCertificateForgeries⟩,
  ⟨"expansion_certificates_tamper", testExpansionCertificates⟩,
  ⟨"expansion_context_isolation", testExpansionContext⟩,
  ⟨"expansion_graphql_sdl_format", testExpansionGraphqlFormat⟩,
  ⟨"weakening_direction_no_fabrication", testWeakeningDirectionNoFabrication⟩,
  ⟨"minimal_weakening_shared_mapping_and_order", testMinimalWeakening⟩,
  ⟨"label_candidates_numbered_iris", testLabelCandidates⟩,
  ⟨"synonym_candidates_labels_first", testSynonymCandidates⟩,
  ⟨"query_withholds_unverified_and_scope_blocked", testQueryWithholdsUnverifiedAndScopeBlocked⟩,
  ⟨"export_apply_lean_mappings_contract", testExportApplyLeanMappings⟩,
  ⟨"concepts_known_entities_and_relation_types", testConceptsKnownEntitiesAndRelations⟩,
  ⟨"diffind_and_owl_readers_wine_zero_unread", testDiffIndAndWineUnread⟩,
  ⟨"chains_disjoint_props_external_terms_internal_names", testChainsExternalFresh⟩,
  ⟨"fact_conflict_isolation_subprop_and_kernel_proof", testFactConflictIsolationSubPropAndKernel⟩,
  ⟨"fact_conflict_rdf_schema_and_inheritance", testFactConflictRdfSchemaAndInheritance⟩,
  ⟨"contract_different_from_reads_and_round_trips", testContractDifferentFrom⟩,
  ⟨"contract_aom_export_reads", testContractAomExport⟩,
  ⟨"contract_aom_export_conflict", testAomExportConflict⟩,
  ⟨"contract_aom_export_unknown_keys", testAomExportUnknownKeys⟩,
  ⟨"property_graph_case_actors", testGraphCaseActors⟩,
  ⟨"property_graph_self_rules", testGraphSelfRules⟩,
  ⟨"property_graph_constraint_kinds", testPropertyGraphConstraintKinds⟩,
  ⟨"property_graph_different_from_conflicts", testDifferentFromConflicts⟩,
  ⟨"contract_relation_characteristics_reads_and_round_trips", testContractRelationCharacteristics⟩,
  ⟨"property_graph_relation_characteristics_soundness", testRelationCharacteristicsSoundness⟩,
  ⟨"contract_fact_status_left_out", testFactStatus⟩,
  ⟨"closed_world_fixtures", testClosedWorldFixtures⟩,
  ⟨"ai_cases_disagree_fixtures", testAiCasesDisagree⟩,
  ⟨"closed_world_constraint_marks", testConstraintMarks⟩,
  ⟨"closed_world_check_kinds", testClosedWorldCheck⟩,
  ⟨"closed_world_paths_xone_qualified_less_than_pattern", testClosedWorldNewParts⟩,
  ⟨"shacl_reader_paths_pattern_qualified_xone", testShaclReaderNewParts⟩,
  ⟨"closed_world_kernel_list", testClosedWorldKernelList⟩,
  ⟨"closed_world_witness_tamper", testClosedWorldWitnessTamper⟩,
  ⟨"kernel_axiom_audit", testKernelAxiomAudit⟩,
  ⟨"kernel_minimality_proofs", testKernelMinimalityProofs⟩,
  ⟨"kernel_work_ok_guards", testKernelWorkOkGuards⟩,
  ⟨"kernel_isolation_fallback", testKernelIsolationFallback⟩,
  ⟨"kernel_isolation_multiline_filename", testKernelIsolationMultilineFilename⟩,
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

/-- One result line, written whole: standard output is flushed before and
after, so log lines the engine writes to standard error between two flushes
never split it when both go to one file (`lake test > file 2>&1`). -/
def say (line : String) : IO Unit := do
  let o ← IO.getStdout
  o.flush
  o.putStrLn line
  o.flush

def main (args : List String) : IO UInt32 := do
  let t0 ← IO.monoMsNow
  let failFast := args.contains "--fail-fast"
  let filterArgs := args.filter (· != "--fail-fast")
  let clean ← runBase "fault-clean" {}
  let all := tests ++ faultTests clean
  let all := if filterArgs.isEmpty then all else all.filter fun t => filterArgs.any (t.name.startsWith ·)
  let isSlow (t : TestCase) : Bool :=
    t.name == "demo_matches_expected" || t.name == "demo_report_shows_merge_declarations_rates" ||
    t.name == "readme_commands_reproduce_demo" || t.name == "kernel_minimality_proofs" ||
    t.name == "fuzz_inputs_never_crash" ||
    t.name == "incremental_matches_full" ||
    t.name == "conversion_check_lost_added"
  if !failFast && all.any fun t => t.name == "demo_matches_expected" || t.name == "demo_report_shows_merge_declarations_rates" || t.name == "readme_commands_reproduce_demo" || t.name == "kernel_minimality_proofs" then
    let _ ← startDemoCheck
  let ordered := if failFast then (all.filter (!isSlow ·)) ++ (all.filter isSlow) else all
  let mut failed := 0
  let mut faultsCaught := 0
  for t in ordered do
    -- `--fail-fast` (the mutation test) stops at the first failure
    if failFast && failed > 0 then
      continue
    let s ← IO.monoMsNow
    match ← (t.run.run).toBaseIO with
    | .ok (.ok msg) =>
      say s!"PASS {t.name} ({(← IO.monoMsNow) - s} ms): {msg}"
      if t.name.startsWith "fault_" then faultsCaught := faultsCaught + 1
    | .ok (.error e) =>
      failed := failed + 1
      say s!"FAIL {t.name}: {e}"
    | .error e =>
      failed := failed + 1
      say s!"FAIL {t.name}: {e}"
  say s!"compile-time checks: {Tests.compileChecks}"
  say s!"faults caught: {faultsCaught} of {(faultTests clean).length}"
  say s!"{all.length - failed} of {all.length} tests passed in {(← IO.monoMsNow) - t0} ms"
  -- the working folders are kept only when something failed
  if failed == 0 then IO.FS.removeDirAll (← workRoot)
  else say s!"working folders kept in {← workRoot}"
  return if failed == 0 then 0 else 1
