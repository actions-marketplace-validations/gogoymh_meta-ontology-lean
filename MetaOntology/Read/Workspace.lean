import MetaOntology.Read.PropertyGraph
import MetaOntology.Read.Shacl
import MetaOntology.Read.OwlManchester
import MetaOntology.Read.SqlDdl
import MetaOntology.Read.JsonSchema
import MetaOntology.Read.GraphqlSdl
import MetaOntology.Read.Ogs
import MetaOntology.Read.AomExport
import MetaOntology.Logic.Sha256

/-!
# The working folder

```
ontologies/<name>/   ontology files: N-Triples, Turtle, RDF/XML, JSON-LD, a
                     property_graph JSON, cases JSON, and an optional
                     ontology.json manifest. The format is told by the
                     content, not the extension.
layers/<layer>/      shared concepts (*.json)
mappings/            proposed mappings (*.json), by an AI agent or a person
decisions/           cases and declarations a person decided (*.json)
```
-/

namespace MetaOntology

open Lean System

/-- A proposed mapping, from any source. -/
structure Proposal where
  src : Nat
  dst : Nat
  rel : Rel
  /-- confidence in thousandths -/
  conf : Nat
  /-- `ai`, `human`, `layer`, `name`, `iri-name`, `declared`, `data` -/
  by_ : String
  reason : String := ""
  file : String := ""
  authority : Option Authority := none
  deriving Inhabited, Repr

/-- An AI decision in `decisions/` rejected by the guardrail. -/
structure RejectedAiDecision where
  /-- `"mapping"` or `"case"` -/
  kind : String
  file : String
  by_ : String
  target : String
  reason : String
  deriving Inhabited, Repr

structure Workspace where
  root : String
  sig : Sig := {}
  ontos : Array Onto := #[]
  proposals : Array Proposal := #[]
  decisions : Array Proposal := #[]
  humanCases : Array CaseRec := #[]
  rejectedAiDecisions : Array RejectedAiDecision := #[]
  warnings : Array String := #[]
  /-- references that point at nothing in the workspace -/
  external : Array String := #[]
  /-- how much a reader takes in -/
  limits : ReadLimits := {}
  /-- every file read, with the SHA-256 of its bytes, in the order read -/
  sources : Array SourceRec := #[]
  deriving Inhabited

def nonEmptyJsonStr (j : Json) (k : String) : Bool :=
  match jStr j k with
  | some s => !(trimWs s).isEmpty
  | none => false

/-- Parse optional authority metadata (`{"source", "quote", "version"}` or a non-empty string). -/
def parseAuthority (j : Json) : Option Authority :=
  match j.getObjVal? "authority" with
  | .ok (.obj _) =>
    let a := j.getObjValD "authority"
    let src := trimWs ((jStr a "source").getD "")
    let qt := trimWs ((jStr a "quote").getD "")
    let ver := trimWs ((jStr a "version").getD "")
    if src.isEmpty then none
    else some { source := src, quote := qt, version := ver }
  | .ok (.str s) =>
    let src := trimWs s
    if src.isEmpty then none else some { source := src }
  | _ => none

/-- Check whether an AI-submitted case carries verifiable evidence metadata:
either `quote` + `source` or `record_key` + `table` (at top level or inside
`evidence` / `provenance`). Returns `none` if valid, or a rejection reason. -/
def checkAiCaseEvidence (c : Json) : Option String :=
  let objs := #[c, c.getObjValD "evidence", c.getObjValD "provenance"]
  let hasQuote := objs.any fun o => nonEmptyJsonStr o "quote" && nonEmptyJsonStr o "source"
  let hasRecord := objs.any fun o => nonEmptyJsonStr o "record_key" && nonEmptyJsonStr o "table"
  if hasQuote || hasRecord then none
  else
    let partialQuote := objs.any fun o => nonEmptyJsonStr o "quote" || nonEmptyJsonStr o "source"
    let partialRecord := objs.any fun o => nonEmptyJsonStr o "record_key" || nonEmptyJsonStr o "table"
    if partialQuote then
      some "incomplete quote evidence: AI case requires both non-empty quote and source"
    else if partialRecord then
      some "incomplete record evidence: AI case requires both non-empty record_key and table"
    else
      some "missing evidence metadata: AI case requires non-empty (quote + source) or (record_key + table)"

def listDir (p : FilePath) : IO (Array FilePath) := do
  if !(← p.pathExists) then return #[]
  let es ← p.readDir
  return (es.map (·.path)).qsort (fun a b => a.toString < b.toString)

/-- An input the tool cannot go on without: `check` stops with exit code 2. -/
def inputError (msg : String) : IO α := throw (IO.userError msg)

/-- Read a text file. A file that is not UTF-8 is an error value, not an
exception; a missing file is an input error. -/
def readTextFile (p : FilePath) : IO (Except String String) := do
  if !(← p.pathExists) then inputError s!"{p}: no such file"
  if ← p.isDir then inputError s!"{p}: a folder where a file was expected"
  let b ← IO.FS.readBinFile p
  match String.fromUTF8? b with
  | some t => return .ok t
  | none => return .error "not UTF-8 text"

/-- The path of `p` under the working folder `root`, as the report and the
certificate name it, so a copy of the folder elsewhere names it the same. -/
def relPath (root : String) (p : FilePath) : String :=
  let r := if root.endsWith "/" then root else root ++ "/"
  let s := p.toString
  let rel := if s.startsWith r then (s.drop r.length).toString else s
  -- `a/../b` is `b`: a file named through `..` is named by where it is
  let parts := (rel.splitOn "/").foldl (fun (acc : Array String) x =>
    if x == "." || (x.isEmpty && !acc.isEmpty) then acc
    else if x == ".." && !acc.isEmpty && acc.back! != ".." && acc.back! != "" then acc.pop
    else acc.push x) #[]
  "/".intercalate parts.toList

/-- The bytes of an input file, or why they were not read: a file over the size
limit is refused from its size alone, before any byte is read. A missing file
is an input error. Gives the size in bytes either way. -/
def readInputBytes (lim : ReadLimits) (p : FilePath) : IO (Except String ByteArray × Nat) := do
  if !(← p.pathExists) then inputError s!"{p}: no such file"
  if ← p.isDir then inputError s!"{p}: a folder where a file was expected"
  let size := (← p.metadata).byteSize.toNat
  if size > lim.maxFileBytes then
    logLine s!"not read {p}: {size} bytes, over the limit of {lim.maxFileBytes}"
    return (.error s!"{size} bytes, over the limit of {lim.maxFileBytes} bytes, so it was not read (raise it with --max-file-bytes)", size)
  return (.ok (← IO.FS.readBinFile p), size)

/-- Record a file as read: its path under the working folder and the SHA-256 of
its bytes (none for a file over the size limit). -/
def Workspace.noteSource (ws : Workspace) (p : FilePath) (b? : Option ByteArray) (size : Nat)
    (form : String) (statements : Nat := 0) : Workspace :=
  let rec_ : SourceRec := match b? with
    | some b => { file := relPath ws.root p, sha256 := sha256HexOfBytes b, bytes := b.size,
                  form := form, statements := statements }
    | none => { file := relPath ws.root p, sha256 := "", bytes := size, form := "not read" }
  { ws with sources := ws.sources.push rec_ }

/-- Read a JSON input of the working folder and record its fingerprint. -/
def readJsonInputWs (ws : Workspace) (p : FilePath) : IO (Workspace × Json) := do
  let (r, size) ← readInputBytes ws.limits p
  match r with
  | .error e => inputError s!"{p}: {e}"
  | .ok b =>
    let some t := String.fromUTF8? b | inputError s!"{p}: not UTF-8 text"
    match Json.parse t with
    | .ok j => return (ws.noteSource p (some b) size "JSON", j)
    | .error e => inputError s!"{p}: {oneLine e}"

def readJsonFile (p : FilePath) : IO (Except String Json) := do
  match ← readTextFile p with
  | .ok t => return Json.parse t
  | .error e => return .error e

/-- A JSON file the user put in the folder: unreadable means stop. -/
def readJsonInput (p : FilePath) : IO Json := do
  match ← readJsonFile p with
  | .ok j => return j
  | .error e => inputError s!"{p}: {oneLine e}"

/-- Find a term from `onto:Local` or a full IRI. -/
def resolveRef (ws : Workspace) (ref : String) : Option Nat :=
  if ref.startsWith "http://" || ref.startsWith "https://" || ref.startsWith "urn:" then
    ws.sig.lookup ref
  else match ref.splitOn ":" with
    | [o, l] =>
      let cands := (ws.ontos.filter (·.name == o)).flatMap (·.terms)
      match cands.find? (fun i => (ws.sig.term i).name == l) with
      | some i => some i
      | none => cands.find? (fun i => nameKey (ws.sig.term i).name == nameKey l)
    | _ => none

def confOf (j : Json) : Nat :=
  match jNum j "confidence" with
  | some f => (f * 1000).round.toUInt64.toNat
  | none => 500

/-- Read mapping lines from a JSON value: either `{"mappings": [...]}` or a
plain list. Each line has `from`/`to` (or `a`/`b`), `relation`, `confidence`. -/
def readProposals (ws : Workspace) (j : Json) (by_ : String) (file : String) (prefixA prefixB : String := "")
    (defaultAuth : Option Authority := none) :
    Workspace × Array Proposal := Id.run do
  let lines := match j with
    | .arr a => a
    | _ => jArr j "mappings"
  let defBy := (jStr j "by").getD by_
  let defAuth := parseAuthority j <|> defaultAuth
  let mut out : Array Proposal := #[]
  let mut ws := ws
  for l in lines do
    let a := (jStr l "from" <|> (jStr l "a").map (prefixA ++ ·)).getD ""
    let b := (jStr l "to" <|> (jStr l "b").map (prefixB ++ ·)).getD ""
    let rel := ((jStr l "relation").bind Rel.parse).getD .same
    let auth := parseAuthority l <|> defAuth
    match resolveRef ws a, resolveRef ws b with
    | some x, some y =>
      out := out.push { src := x, dst := y, rel := rel, conf := confOf l,
                        by_ := (jStr l "by").getD defBy, reason := (jStr l "reason").getD "",
                        file := file, authority := auth }
    | _, _ => ws := { ws with warnings := ws.warnings.push s!"{file}: cannot resolve {a} -> {b}" }
  return (ws, out)

/-- What a file of an ontology folder turned out to hold. -/
inductive Source where
  /-- triples, the notation they were written in, and lines that could not be read -/
  | triples (form : String) (ts : Array Triple) (bad : Array String)
  /-- a JSON value that is not JSON-LD: a property_graph, a JSON Schema, or a cases file -/
  | json (j : Json)
  /-- a SQL DDL schema text -/
  | sqlDdl (text : String)
  /-- a GraphQL SDL schema text -/
  | graphqlSdl (text : String)
  /-- a LinkML schema (YAML or JSON), with the YAML constructs outside the subset -/
  | linkml (j : Json) (notes : Array String)
  /-- a Neo4j ontology model (OGS, YAML or JSON), with the YAML constructs outside the subset -/
  | ogs (j : Json) (notes : Array String)
  /-- nothing could be read; the reason -/
  | unread (why : String)

/-- The notations `check` reads, for messages. -/
def readNotations : String :=
  "N-Triples, Turtle, RDF/XML, JSON-LD, OWL/XML, OWL 2 Functional Syntax, Manchester OWL Syntax, SQL DDL, JSON Schema, GraphQL SDL, LinkML, a Neo4j ontology model (OGS), an Ontology Anything property_graph JSON or a cases JSON"

/-- Remove repeated triples, keeping the first of each. -/
def dedupTriples (ts : Array Triple) : Array Triple := Id.run do
  let mut seen : Std.HashSet (Node × String × Node) := {}
  let mut out : Array Triple := #[]
  for t in ts do
    let k := (t.s, t.p, t.o)
    if !seen.contains k then
      seen := seen.insert k
      out := out.push t
  return out

def isJsonLd (j : Json) : Bool :=
  match j with
  | .obj _ => (j.getObjVal? "@context").toBool || (j.getObjVal? "@graph").toBool || (j.getObjVal? "@id").toBool
  | .arr a => a.any fun x => (x.getObjVal? "@id").toBool || (x.getObjVal? "@type").toBool || (x.getObjVal? "@context").toBool
  | _ => false

/-- Turtle, else N-Triples with the lines that are not. -/
def textTriples (b : ByteArray) (t : String) (tag : String) : Source :=
  let (nt, bad) := parseNTriples t
  if bad.isEmpty then .triples "N-Triples" nt #[] else
  match parseTurtle b "" tag with
  | .ok ts => .triples "Turtle" (dedupTriples ts) #[]
  | .error e =>
    if !nt.isEmpty then .triples "N-Triples" nt bad
    else .unread s!"not {readNotations} (as Turtle: {oneLine e})"

/-- Read a file and tell its notation from its content. `tag` starts the labels
of blank nodes made up for it. Also gives the bytes read (none when the file
is over the size limit) and the size. Nothing a file names is fetched: not an
external XML entity, not an `owl:imports`. -/
def readSource (f : FilePath) (tag : String) (lim : ReadLimits := {}) :
    IO (Source × Option ByteArray × Nat) := do
  let (r, size) ← readInputBytes lim f
  match r with
  | .error e => return (.unread e, none, size)
  | .ok b => return (← sourceOfBytes f b tag lim, some b, size)
where
  sourceOfBytes (f : FilePath) (b : ByteArray) (tag : String) (lim : ReadLimits) : IO Source := do
    let mut i := if b.size ≥ 3 && b[0]! == 0xEF && b[1]! == 0xBB && b[2]! == 0xBF then 3 else 0
    while i < b.size && (b[i]! == bc ' ' || b[i]! == bc '\t' || b[i]! == bc '\n' || b[i]! == bc '\r') do i := i + 1
    let c := if i < b.size then b[i]! else 0
    let next := if i + 1 < b.size then b[i+1]! else 0
    if c == bc '<' && (next == bc '?' || next == bc '!' || (bc 'a' ≤ next && next ≤ bc 'z') || (bc 'A' ≤ next && next ≤ bc 'Z') || next == bc '_') then
      match parseXmlNotes b lim.maxEntityGrowth with
      | .ok (root, notes) =>
        match xmlKind root with
        | .rdfXml =>
          match rdfXmlTriples root tag with
          | .ok ts => return .triples "RDF/XML" (dedupTriples ts) notes
          | .error e => return .unread s!"RDF/XML that could not be read: {oneLine e}"
        | .owlXml =>
          let (ts, bad) := parseOwlXml root tag
          return .triples "OWL/XML" (dedupTriples ts) (notes ++ bad)
        | .other r => return .unread s!"XML that is not RDF/XML or OWL/XML (root element <{r}>)"
      | .error e =>
        if next == bc '?' || next == bc '!' then return .unread s!"XML that could not be read: {oneLine e}"
    let some t := String.fromUTF8? b | return .unread "not UTF-8 text"
    if c == bc '{' || c == bc '[' then
      match Json.parse t with
      | .ok j =>
        if f.extension == some "jsonld" || isJsonLd j then return .triples "JSON-LD" (parseJsonLd j) #[]
        if isOgs j then return .ogs j #[]
        if isLinkMl j then return .linkml j #[]
        return .json j
      | .error e =>
        if c == bc '[' then
          if let .ok ts := parseTurtle b "" tag then return .triples "Turtle" (dedupTriples ts) #[]
        return .unread (oneLine e)
    if isOwlFunctional t then
      match parseOwlFunctional t tag with
      | .ok (ts, bad) => return .triples "OWL Functional" (dedupTriples ts) bad
      | .error e => return .unread s!"OWL Functional Syntax that could not be read: {oneLine e}"
    if isOwlManchester t then
      match parseOwlManchester t tag with
      | .ok (ts, bad) => return .triples "Manchester OWL" (dedupTriples ts) bad
      | .error e => return .unread s!"Manchester OWL Syntax that could not be read: {oneLine e}"
    -- a YAML mapping is a LinkML schema or a Neo4j model only by its keys; any
    -- other text goes on to the next notations
    if Yaml.looksLikeMapping t then
      let (j, notes) := Yaml.parse t
      if isOgs j then return .ogs j notes
      if isLinkMl j then return .linkml j notes
    if isSqlDdl t then
      return .sqlDdl t
    if isGraphqlSdl t then
      return .graphqlSdl t
    return textTriples b t tag

/-- Merge a secondary `Onto` reading into an accumulator `Onto`. -/
def mergeOnto (base add : Onto) : Onto :=
  if base.style == "empty" then add
  else
    let terms := add.terms.foldl (fun acc id => if acc.contains id then acc else acc.push id) base.terms
    { base with
      terms := terms,
      rules := base.rules ++ add.rules,
      unread := base.unread ++ add.unread,
      decls := base.decls ++ add.decls,
      cases := base.cases ++ add.cases,
      punned := base.punned ++ add.punned,
      imports := base.imports ++ add.imports,
      held := base.held ++ add.held,
      heldTotal := base.heldTotal + add.heldTotal,
      heldSkipped := base.heldSkipped ++ add.heldSkipped,
      accepted := base.accepted ++ add.accepted,
      facts := base.facts ++ add.facts,
      retired := addRetired base.retired add.retired,
      constraintRules := base.constraintRules ++ add.constraintRules,
      closedWorld := base.closedWorld ++ add.closedWorld,
      indLabels := base.indLabels ++ add.indLabels,
      schemaJson := if base.schemaJson.isNull then add.schemaJson else base.schemaJson }

/-- Read one ontology folder. -/
def loadOntology (ws : Workspace) (dir : FilePath) (only : Option (String × Array FilePath) := none) :
    IO Workspace := do
  let name := match only with | some (n, _) => n | none => dir.fileName.getD "onto"
  let mut ws := ws
  let mut files := match only with
    | some (_, fs) => fs
    | none => #[]
  if only.isNone then
    files := (← listDir dir).filter (fun f => !(f.fileName.getD "").startsWith ".")
  let mut title := name
  let mut version := ""
  let mut extraNs : List String := []
  let mut scopeIssue : Option String := none
  -- manifest
  let man := dir / "ontology.json"
  if only.isNone && (← man.pathExists) then
    let (ws1, j) ← readJsonInputWs ws man
    ws := ws1
    let scope := if (j.getObjVal? "scope").isOk then j.getObjValD "scope" else j
    let dims := ["time_from", "time_until", "org", "project", "perspective", "source", "unit"]
    if !scope.getObj?.isOk || dims.any (fun k => (scope.getObjVal? k).isOk &&
        (trimWs ((jStr scope k).getD "")).isEmpty) ||
        ((scope.getObjVal? "completeness").isOk && jStr scope "completeness" != some "complete") then
      scopeIssue := some "invalid or incomplete manifest scope"
    title := (jStr j "title").getD name
    version := (jStr j "version").getD ""
    extraNs := (jStrs j "namespaces").toList
    for f in jStrs j "files" do
      if !(← (dir / f).pathExists) then inputError s!"{man}: lists {f}, which does not exist"
      files := files.push (dir / f)
  let inputs := files.filter fun f => !(only.isNone && f == man)
  let mut triples : Array Triple := #[]
  let mut bad : Array String := #[]
  let mut unreadFiles : Array String := #[]
  let mut jsons : Array (FilePath × Json) := #[]
  let mut sqls : Array (FilePath × String) := #[]
  let mut gqls : Array (FilePath × String) := #[]
  -- LinkML schemas (true) and Neo4j ontology models (false), with their YAML notes
  let mut ymls : Array (FilePath × Bool × Json × Array String) := #[]
  let mut haveRdf := false
  -- the file each subject is first stated in, for the closed-world report
  let mut fileOf : Std.HashMap Node String := {}
  let mut nRead := 0
  let mut k := 0
  let mut hashMs := 0
  for f in inputs do
    k := k + 1
    let fn := f.fileName.getD ""
    let (src, bytes?, size) ← readSource f s!"~f{k}." ws.limits
    let (form, nStmts) := match src with
      | .triples form ts _ => (form, ts.size)
      | .json _ => ("JSON", 0)
      | .sqlDdl _ => ("SQL DDL", 0)
      | .graphqlSdl _ => ("GraphQL SDL", 0)
      | .linkml .. => ("LinkML", 0)
      | .ogs .. => ("Neo4j OGS", 0)
      | .unread _ => (if bytes?.isSome then "unread" else "not read", 0)
    let tHash ← IO.monoMsNow
    ws := ws.noteSource f bytes? size form nStmts
    hashMs := hashMs + ((← IO.monoMsNow) - tHash)
    match src with
    | .triples form ts b =>
      triples := triples ++ ts
      for t in ts do
        if !fileOf.contains t.s then fileOf := fileOf.insert t.s fn
      bad := bad ++ b.map (s!"{fn}: " ++ ·)
      haveRdf := true
      nRead := nRead + 1
      logLine s!"read {name}/{fn} as {form}: {ts.size} triples{if b.isEmpty then "" else s!", {b.size} lines not read"}"
    | .json j => jsons := jsons.push (f, j)
    | .sqlDdl text =>
      sqls := sqls.push (f, text)
      nRead := nRead + 1
    | .graphqlSdl text =>
      gqls := gqls.push (f, text)
      nRead := nRead + 1
    | .linkml j notes =>
      ymls := ymls.push (f, true, j, notes)
      nRead := nRead + 1
    | .ogs j notes =>
      ymls := ymls.push (f, false, j, notes)
      nRead := nRead + 1
    | .unread why =>
      bad := bad.push s!"{fn}: {why}"
      unreadFiles := unreadFiles.push s!"{fn}: {why}"
  let mut onto : Onto := { name := name, style := "empty" }
  if haveRdf then
    let sr := readShacl triples fileOf
    let (g, o) := readRdf ws.sig name sr.rest extraNs
    let mut g := g
    let mut o := o
    -- sh:minCount and sh:maxCount on a targeted class: cardinality constraints
    let mut cards : Array Rule := #[]
    for (c, p, mn, mx) in sr.cards do
      let (g1, cid) := g.termId c name
      let (g2, pid) := g1.termId p name
      g := g2
      if let some n := mn then cards := cards.push (.minCard cid pid n)
      if let some n := mx then cards := cards.push (.maxCard cid pid n)
    let fresh := cards.foldl (fun (acc : Array Rule) r => if acc.contains r then acc else acc.push r) #[]
    o := { o with rules := o.rules ++ (fresh.filter fun r => !o.rules.any (·.rule == r)).map (⟨·, name⟩),
                  constraintRules := fresh, unread := o.unread ++ sr.unread,
                  closedWorld := match sr.cw with | some cw => #[cw] | none => #[] }
    if let some cw := sr.cw then
      logLine s!"read {name}: {cw.shapes.size} SHACL shapes over {cw.graph.size} facts, {fresh.size} cardinality constraints, {sr.unread.size} SHACL parts not read"
    ws := { ws with sig := g }
    onto := o
  for (f, text) in sqls do
    let fn := f.fileName.getD ""
    let (g, o2) := readSqlDdl ws.sig name text fn
    let o2 := o2.markCardConstraints
    ws := { ws with sig := g }
    onto := mergeOnto onto o2
    logLine s!"read {name}/{fn} as SQL DDL: {o2.terms.size} terms, {o2.rules.size} rules"
  for (f, text) in gqls do
    let fn := f.fileName.getD ""
    let (g, o2) := readGraphqlSdl ws.sig name text fn
    let o2 := o2.markCardConstraints
    ws := { ws with sig := g }
    onto := mergeOnto onto o2
    logLine s!"read {name}/{fn} as GraphQL SDL: {o2.terms.size} terms, {o2.rules.size} rules"
  for (f, isLm, j, notes) in ymls do
    let fn := f.fileName.getD ""
    let (g, o2) := if isLm then LinkMl.readLinkMl ws.sig name j fn notes else Ogs.readOgs ws.sig name j fn notes
    ws := { ws with sig := g }
    onto := mergeOnto onto o2
    logLine s!"read {name}/{fn} as {if isLm then "LinkML" else "Neo4j OGS"}: {o2.terms.size} terms, {o2.rules.size} rules, {o2.unread.size} unread"
  let mut casesJsons : Array (FilePath × Json) := #[]
  for (f, j) in jsons do
    let fn := f.fileName.getD ""
    if (j.getObjVal? "schema").toBool && (j.getObjVal? "entities").toBool then
      nRead := nRead + 1
      let cw? := oaClosedWorld j fn
      if haveRdf then
        -- rules come from the source file; only the facts are read here
        let own := onto.terms
        let sig := ws.sig
        let tm : String → Option Nat := fun tn =>
          own.find? fun i => nameKey (sig.term i).name == nameKey tn && (sig.term i).kind.isClass
        let pm : String → String → Option Nat := fun tn pn =>
          (if tn.isEmpty then none
           else own.find? fun i => nameKey (sig.term i).name == nameKey (tn ++ "." ++ pn) && (sig.term i).kind.isProp) <|>
          own.find? fun i => nameKey (sig.term i).name == nameKey pn && (sig.term i).kind.isProp
        let (g, o2) := readPropertyGraph ws.sig name j (some tm) fn (some pm)
        ws := { ws with sig := g }
        if o2.retiredFacts > 0 then
          logLine s!"read {name}/{fn}: left out {o2.retired.1} superseded or retracted entities, {o2.retired.2.1} superseded or retracted relations and {o2.retired.2.2} relations with a retired end"
        onto := { onto with rules := onto.rules ++ o2.rules, cases := onto.cases ++ o2.cases,
                            closedWorld := onto.closedWorld ++ cw?.toArray,
                            unread := onto.unread ++ o2.unread,
                            heldTotal := onto.heldTotal + o2.heldTotal,
                            heldSkipped := onto.heldSkipped ++ o2.heldSkipped,
                            facts := onto.facts ++ o2.facts,
                            graphKeys := onto.graphKeys ++ o2.graphKeys,
                            graphAttrs := onto.graphAttrs ++ o2.graphAttrs,
                            queryIssue := onto.queryIssue <|> o2.queryIssue,
                            retired := addRetired onto.retired o2.retired }
      else
        let (g, o2) := readPropertyGraph ws.sig name j none fn
        let o2 := o2.markCardConstraints
        ws := { ws with sig := g }
        if o2.retiredFacts > 0 then
          logLine s!"read {name}/{fn}: left out {o2.retired.1} superseded or retracted entities, {o2.retired.2.1} superseded or retracted relations and {o2.retired.2.2} relations with a retired end"
        let nDiff := (o2.rules.filter fun rr => match rr.rule with | .diffInd .. => true | _ => false).size
        if nDiff > 0 then
          logLine s!"read {name}/{fn}: different_from constraints as {nDiff} diffInd rules over {o2.indLabels.size} named individuals"
        let nChar := (o2.rules.filter fun rr => match rr.rule with
          | .inv .. | .symm .. | .trans .. | .chain .. | .disjProp .. => true | _ => false).size
        if nChar > 0 then
          logLine s!"read {name}/{fn}: relation characteristics as {nChar} inv/symm/trans/chain/disjProp rules"
        onto := { o2 with rules := onto.rules ++ o2.rules, cases := onto.cases ++ o2.cases,
                          constraintRules := onto.constraintRules ++ o2.constraintRules,
                          closedWorld := onto.closedWorld ++ cw?.toArray,
                          held := onto.held ++ o2.held, heldTotal := onto.heldTotal + o2.heldTotal,
                          heldSkipped := onto.heldSkipped ++ o2.heldSkipped,
                          accepted := onto.accepted ++ o2.accepted,
                          facts := onto.facts ++ o2.facts,
                          graphKeys := onto.graphKeys ++ o2.graphKeys,
                          graphAttrs := onto.graphAttrs ++ o2.graphAttrs,
                          queryIssue := onto.queryIssue <|> o2.queryIssue,
                          retired := addRetired onto.retired o2.retired,
                          indLabels := onto.indLabels ++ o2.indLabels,
                          schemaJson := if onto.schemaJson.isNull then o2.schemaJson else onto.schemaJson }
    else if (j.getObjVal? "cases").toBool then
      casesJsons := casesJsons.push (f, j)
    else if isJsonSchema j then
      nRead := nRead + 1
      let (g, o2) := readJsonSchema ws.sig name j fn
      let o2 := o2.markCardConstraints
      ws := { ws with sig := g }
      onto := mergeOnto onto o2
      logLine s!"read {name}/{fn} as JSON Schema: {o2.terms.size} terms, {o2.rules.size} rules"
    else if AomExport.isAomExport j then
      nRead := nRead + 1
      let (g, o2, ar) := readAomExport ws.sig name j fn
      ws := { ws with sig := g }
      onto := mergeOnto onto o2
      let nTerms := (o2.terms.filter fun i => (ws.sig.term i).kind.isClass).size
      logLine s!"read {name}/{fn} as auto-ontology-mcp/v1 export: {nTerms} terms, {o2.rules.size} rules, {o2.unread.size} unread"
      for l in ar.relLines.extract 0 200 do logLine s!"read {name}/{fn}: term relation {l}"
      if ar.relLines.size > 200 then logLine s!"read {name}/{fn}: {ar.relLines.size - 200} more term relations read as rules"
      if o2.retired.1 > 0 then logLine s!"read {name}/{fn}: left out {o2.retired.1} retired known entities"
    else
      let why := "neither a property_graph (schema and entities), a JSON Schema, nor a cases file"
      bad := bad.push s!"{fn}: {why}"
      unreadFiles := unreadFiles.push s!"{fn}: {why}"
  for (f, j) in casesJsons do
    let fn := f.fileName.getD ""
    nRead := nRead + 1
    -- cases taken from an auto-ontology-mcp store: type and key value; `by` on the
    -- case or on the file says who put the thing in the class (an AI or not)
    let mut sig := ws.sig
    let fileBy := (jStr j "by").getD ""
    if !(j.getObjValD "cases").getArr?.isOk then
      onto := { onto with queryIssue := some "invalid cases array" }
    for c in jArr j "cases" do
      let tn := (jStr c "type").getD ""
      let key := (jStr c "key").getD ""
      let byAi := isAiActor ((jStr c "by").getD fileBy)
      let cls := onto.terms.find? fun i => nameKey (sig.term i).name == nameKey tn && (sig.term i).kind.isClass
      match cls with
      | some cid =>
        let (g, ii) := sig.indId s!"key:{key}"
        sig := g
        onto := { onto with rules := onto.rules.push ⟨.isA ii cid, name⟩,
                            cases := onto.cases.push { key := key, cls := cid, onto := name, byAi := byAi } }
      | none => bad := bad.push s!"{fn}: unknown type {tn}"
    ws := { ws with sig := sig }
  logLine s!"{name}: fingerprinted {inputs.size} files with SHA-256 in {hashMs} ms"
  for u in unreadFiles do logLine s!"{name}: file not read: {u}"
  if !inputs.isEmpty && nRead == 0 then
    let names := ", ".intercalate (inputs.toList.map (·.fileName.getD ""))
    inputError s!"{dir}: no file of ontology {name} could be read ({names}); check reads {readNotations}"
  -- owl:imports: never fetched; the report lists them so a missing file is seen
  let imports := (triples.filterMap fun t =>
    if t.p == V.owl ++ "imports" then match t.o with | .iri x => some x | _ => none else none)
  let imports := imports.foldl (fun (acc : Array String) x => if acc.contains x then acc else acc.push x) #[]
  if !imports.isEmpty then logLine s!"{name}: owl:imports not fetched: {", ".intercalate imports.toList}"
  onto := { onto with queryIssue := scopeIssue <|> onto.queryIssue, title := title, version := version, files := files.map (·.toString), imports := onto.imports ++ imports,
                      unread := onto.unread ++ bad.map ("unreadable: " ++ ·), unreadFiles := unreadFiles }
  logLine s!"read ontology {name}: {onto.terms.size} terms, {onto.rules.size} rules, {onto.unread.size} unread, {onto.decls.size} declarations, {onto.cases.size} cases ({onto.style})"
  return { ws with ontos := ws.ontos.push onto }

/-- Read one layer folder: shared concepts, their rules, and their mappings. -/
def loadLayer (ws : Workspace) (dir : FilePath) : IO Workspace := do
  let name := dir.fileName.getD "layer"
  let mut ws := ws
  let mut o : Onto := { name := name, title := name, style := "layer", isLayer := true }
  let base := s!"urn:meta-ontology:layer:{name}/"
  let mut pending : Array (Json × String) := #[]
  for f in (← listDir dir).filter (·.extension == some "json") do
    let (ws1, j) ← readJsonInputWs ws f
    ws := ws1
    let fn := f.fileName.getD f.toString
    let fileBy := (jStr j "by").getD "layer"
    let fileAuth := parseAuthority j
    do
      for c in jArr j "concepts" do
        let cn := (jStr c "name").getD ""
        if cn == "" then continue
        let cBy := (jStr c "by").getD fileBy
        let cAuth := parseAuthority c <|> fileAuth
        let (g, i) := ws.sig.termId (base ++ cn) name cn
        let tx := (jStr c "description").getD ""
        let k : Kind := if jStr c "kind" == some "property" then .prop else .cls
        ws := { ws with sig := g.setTerm i fun t => { t with onto := name, kind := k, text := tx, authority := cAuth <|> t.authority } }
        o := { o with terms := o.terms.push i }
        if isAiActor cBy && cAuth.isNone then
          ws := { ws with warnings := ws.warnings.push s!"{fn}: AI layer concept {name}:{cn} is missing authority metadata" }
      pending := pending.push (j, f.toString)
  ws := { ws with ontos := ws.ontos.push o }
  let idx := ws.ontos.size - 1
  for (j, file) in pending do
    let fn := (FilePath.mk file).fileName.getD file
    let fileAuth := parseAuthority j
    let mut rules : Array RuleRec := #[]
    for c in jArr j "concepts" do
      let cn := (jStr c "name").getD ""
      let some ci := resolveRef ws s!"{name}:{cn}" | continue
      for p in jStrs c "broader" do
        match resolveRef ws (if p.contains ':' then p else s!"{name}:{p}") with
        | some pi => rules := rules.push ⟨.sub ci pi, name⟩
        | none => ws := { ws with warnings := ws.warnings.push s!"{file}: unknown concept {p}" }
    for r in jArr j "disjoint" do
      match r with
      | .arr #[.str a, .str b] =>
        match resolveRef ws s!"{name}:{a}", resolveRef ws s!"{name}:{b}" with
        | some x, some y => rules := rules.push ⟨.disj x y, name⟩
        | _, _ => pure ()
      | _ => pure ()
    ws := { ws with ontos := ws.ontos.modify idx fun o => { o with rules := o.rules ++ rules } }
    let (ws', ps) := readProposals ws j "layer" file (defaultAuth := fileAuth)
    let mut wsNext := ws'
    for p in ps do
      if isAiActor p.by_ && p.authority.isNone then
        wsNext := { wsNext with warnings := wsNext.warnings.push s!"{fn}: AI layer mapping {wsNext.sig.label p.src} {p.rel.name} {wsNext.sig.label p.dst} is missing authority metadata" }
    ws := { wsNext with proposals := wsNext.proposals ++ ps }
  logLine s!"read layer {name}: {(ws.ontos[idx]!).terms.size} concepts"
  return ws

/-- Read decisions: cases with classes they are in or not in, and mappings.
Files without `by` default to `"human"` for backward compatibility.
AI-submitted mappings in `decisions/` are rejected rather than promoted to trusted
context, and AI-submitted cases require verifiable evidence metadata. -/
def loadDecisions (ws : Workspace) (dir : FilePath) : IO Workspace := do
  let mut ws := ws
  for f in (← listDir dir).filter (·.extension == some "json") do
    let (ws1, j) ← readJsonInputWs ws f
    ws := ws1
    let fn := f.fileName.getD f.toString
    let fileBy := (jStr j "by").getD "human"
    do
      for c in jArr j "cases" do
        let caseBy := (jStr c "by").getD fileBy
        let key := (jStr c "id" <|> jStr c "key").getD ""
        if isAiActor caseBy then
          let target := if key.isEmpty then "(unnamed case)" else key
          if key.isEmpty then
            ws := { ws with rejectedAiDecisions := ws.rejectedAiDecisions.push {
              kind := "case", file := fn, by_ := caseBy, target := target,
              reason := "missing case id/key for AI case" } }
            continue
          if let some why := checkAiCaseEvidence c then
            ws := { ws with rejectedAiDecisions := ws.rejectedAiDecisions.push {
              kind := "case", file := fn, by_ := caseBy, target := target,
              reason := why } }
            continue
        else
          if key == "" then continue
        for (lst, neg) in [(jStrs c "in", false), (jStrs c "not_in", true)] do
          for r in lst do
            match resolveRef ws r with
            | some cid =>
              let onto := (ws.sig.term cid).onto
              let cr : CaseRec := { key := key, cls := cid, onto := onto, human := !isAiActor caseBy, negated := neg }
              ws := { ws with humanCases := ws.humanCases.push cr }
            | none => inputError s!"{f}: a decided case names {r}, which no ontology defines"
      let (ws', ps) := readProposals ws j "human" f.toString
      if ws'.warnings.size > ws.warnings.size then
        inputError s!"decision {ws'.warnings.back!}, which no ontology defines"
      let mut wsNext := ws'
      for p in ps do
        if isAiActor p.by_ then
          let target := s!"{wsNext.sig.label p.src} {p.rel.name} {wsNext.sig.label p.dst}"
          wsNext := { wsNext with rejectedAiDecisions := wsNext.rejectedAiDecisions.push {
            kind := "mapping", file := fn, by_ := p.by_, target := target,
            reason := "AI cannot declare trusted mappings in decisions/; submit evidence-backed cases or put proposals in mappings/" } }
        else
          wsNext := { wsNext with decisions := wsNext.decisions.push { p with by_ := "human" } }
      ws := wsNext
  return ws

/-- Read optional open/shadow `property_graph` files for ontologies already in `ws`.
Supports `<shadowRoot>/<ontology>/*.json`, `<shadowRoot>/<ontology>.json`, or a
single JSON file when the workspace has one non-layer ontology. -/
def loadShadowDir (ws : Workspace) (shadowRoot : FilePath) (explicit : Bool := false) : IO Workspace := do
  if !(← shadowRoot.pathExists) then
    if explicit then inputError s!"{shadowRoot}: no such shadow path"
    else return ws
  let mut ws := ws
  if !(← shadowRoot.isDir) then
    let mut nonLayers : Array Nat := #[]
    for idx in [0:ws.ontos.size] do
      if !ws.ontos[idx]!.isLayer then nonLayers := nonLayers.push idx
    if nonLayers.size == 1 then
      let idx := nonLayers[0]!
      let o := ws.ontos[idx]!
      let (ws1, j) ← readJsonInputWs ws shadowRoot
      ws := ws1
      let fn := shadowRoot.fileName.getD shadowRoot.toString
      let (g, o') := readShadowPropertyGraph ws.sig o j fn
      ws := { ws with sig := g, ontos := ws.ontos.set! idx o' }
      logLine s!"read shadow {o.name}/{fn}: {o'.shadowTotal - o.shadowTotal} relations ({o'.shadow.size - o.shadow.size} usable)"
    else if explicit then
      inputError s!"{shadowRoot}: a shadow file can only be used with a single ontology; pass a folder with <ontology>/*.json"
    return ws
  for idx in [0:ws.ontos.size] do
    let o := ws.ontos[idx]!
    if o.isLayer then continue
    let mut files : Array FilePath := #[]
    let subDir := shadowRoot / o.name
    if ← subDir.isDir then
      files := files ++ (← listDir subDir).filter (·.extension == some "json")
    let directFile := shadowRoot / s!"{o.name}.json"
    if (← directFile.pathExists) && !(← directFile.isDir) then
      files := files.push directFile
    let mut cur := o
    let prevTotal := o.shadowTotal
    let prevUsed := o.shadow.size
    for f in files do
      let (ws1, j) ← readJsonInputWs ws f
      ws := ws1
      let fn := f.fileName.getD f.toString
      let (g, o') := readShadowPropertyGraph ws.sig cur j fn
      ws := { ws with sig := g }
      cur := o'
    if cur.shadowTotal > prevTotal then
      ws := { ws with ontos := ws.ontos.set! idx cur }
      logLine s!"read shadow {o.name}: {cur.shadowTotal - prevTotal} relations ({cur.shadow.size - prevUsed} usable)"
  return ws

/-- Read the whole working folder. -/
def loadWorkspace (root : FilePath) (shadowDir : Option FilePath := none) (limits : ReadLimits := {}) :
    IO Workspace := do
  let mut ws : Workspace := { root := root.toString, limits := limits }
  if ← (root / "ontologies").isDir then
    for d in ← listDir (root / "ontologies") do
      if ← d.isDir then ws ← loadOntology ws d
  else
    -- a folder of loose files: each file is one ontology, named after the file
    for f in ← listDir root do
      let fn := f.fileName.getD ""
      if fn.startsWith "." then continue
      if ["nt", "ttl", "rdf", "owl", "owx", "ofn", "omn", "xml", "jsonld", "json", "sql"].any (f.extension == some ·) then
        let stem := (fn.splitOn ".").head!
        ws ← loadOntology ws root (some (stem, #[f]))
  for d in ← listDir (root / "layers") do
    if ← d.isDir then ws ← loadLayer ws d
  for f in (← listDir (root / "mappings")).filter (·.extension == some "json") do
    let (ws1, j) ← readJsonInputWs ws f
    ws := ws1
    let (ws', ps) := readProposals ws j "ai" (f.fileName.getD "")
    ws := { ws' with proposals := ws'.proposals ++ ps }
  if ws.ontos.all (·.isLayer) then
    inputError s!"{root}: no ontologies found; put each ontology in {root / "ontologies"}/<name>/"
  ws ← loadDecisions ws (root / "decisions")
  ws ← loadShadowDir ws (root / "shadow") false
  if let some sd := shadowDir then
    ws ← loadShadowDir ws sd true
  for w in ws.warnings do logLine s!"warning: {w}"
  logLine s!"fingerprinted {ws.sources.size} files ({ws.sources.foldl (· + ·.bytes) 0} bytes) with SHA-256"
  return ws

end MetaOntology
