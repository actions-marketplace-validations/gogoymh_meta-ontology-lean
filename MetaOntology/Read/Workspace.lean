import MetaOntology.Read.PropertyGraph

/-!
# The working folder

```
ontologies/<name>/   ontology files: *.nt, *.jsonld, a property_graph *.json,
                     cases*.json, and an optional ontology.json manifest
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
  deriving Inhabited, Repr

structure Workspace where
  root : String
  sig : Sig := {}
  ontos : Array Onto := #[]
  proposals : Array Proposal := #[]
  decisions : Array Proposal := #[]
  humanCases : Array CaseRec := #[]
  warnings : Array String := #[]
  /-- references that point at nothing in the workspace -/
  external : Array String := #[]
  deriving Inhabited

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
def readProposals (ws : Workspace) (j : Json) (by_ : String) (file : String) (prefixA prefixB : String := "") :
    Workspace × Array Proposal := Id.run do
  let lines := match j with
    | .arr a => a
    | _ => jArr j "mappings"
  let defBy := (jStr j "by").getD by_
  let mut out : Array Proposal := #[]
  let mut ws := ws
  for l in lines do
    let a := (jStr l "from" <|> (jStr l "a").map (prefixA ++ ·)).getD ""
    let b := (jStr l "to" <|> (jStr l "b").map (prefixB ++ ·)).getD ""
    let rel := ((jStr l "relation").bind Rel.parse).getD .same
    match resolveRef ws a, resolveRef ws b with
    | some x, some y =>
      out := out.push { src := x, dst := y, rel := rel, conf := confOf l,
                        by_ := (jStr l "by").getD defBy, reason := (jStr l "reason").getD "", file := file }
    | _, _ => ws := { ws with warnings := ws.warnings.push s!"{file}: cannot resolve {a} -> {b}" }
  return (ws, out)

/-- Read one ontology folder. -/
def loadOntology (ws : Workspace) (dir : FilePath) (only : Option (String × Array FilePath) := none) :
    IO Workspace := do
  let name := match only with | some (n, _) => n | none => dir.fileName.getD "onto"
  let mut files := match only with
    | some (_, fs) => fs
    | none => #[]
  if only.isNone then
    files := (← listDir dir).filter (fun f => !(f.fileName.getD "").startsWith ".")
  let mut title := name
  let mut version := ""
  let mut extraNs : List String := []
  -- manifest
  let man := dir / "ontology.json"
  if only.isNone && (← man.pathExists) then
    let j ← readJsonInput man
    title := (jStr j "title").getD name
    version := (jStr j "version").getD ""
    extraNs := (jStrs j "namespaces").toList
    for f in jStrs j "files" do
      if !(← (dir / f).pathExists) then inputError s!"{man}: lists {f}, which does not exist"
      files := files.push (dir / f)
  let rdfFiles := files.filter fun f => f.extension == some "nt" || f.extension == some "jsonld"
  let jsonFiles := files.filter fun f => f.extension == some "json" && f.fileName != some "ontology.json"
  let mut triples : Array Triple := #[]
  let mut bad : Array String := #[]
  for f in rdfFiles do
    let r ← readTextFile f
    if let .error e := r then
      bad := bad.push s!"{f.fileName.getD ""}: {e}"
      continue
    let t := match r with | .ok t => t | .error _ => ""
    if f.extension == some "nt" then
      let (ts, b) := parseNTriples t
      triples := triples ++ ts
      bad := bad ++ b.map (s!"{f.fileName.getD ""}: " ++ ·)
    else
      match Json.parse t with
      | .ok j => triples := triples ++ parseJsonLd j
      | .error e => bad := bad.push s!"{f.fileName.getD ""}: {e}"
  let mut ws := ws
  let mut onto : Onto := { name := name, style := "empty" }
  let mut haveRdf := false
  if !rdfFiles.isEmpty then
    let (g, o) := readRdf ws.sig name triples extraNs
    ws := { ws with sig := g }
    onto := o
    haveRdf := true
  for f in jsonFiles do
    match ← readJsonFile f with
    | .error e => bad := bad.push s!"{f.fileName.getD ""}: {e}"
    | .ok j =>
      if (j.getObjVal? "schema").toBool && (j.getObjVal? "entities").toBool then
        if haveRdf then
          -- rules come from the source file; only the facts are read here
          let own := onto.terms
          let sig := ws.sig
          let tm : String → Option Nat := fun tn =>
            own.find? fun i => nameKey (sig.term i).name == nameKey tn && (sig.term i).kind.isClass
          let (g, o2) := readPropertyGraph ws.sig name j (some tm)
          ws := { ws with sig := g }
          onto := { onto with rules := onto.rules ++ o2.rules, cases := onto.cases ++ o2.cases,
                              unread := onto.unread ++ o2.unread }
        else
          let (g, o2) := readPropertyGraph ws.sig name j
          ws := { ws with sig := g }
          onto := { o2 with rules := onto.rules ++ o2.rules, cases := onto.cases ++ o2.cases }
      else if (j.getObjVal? "cases").toBool then
        -- cases taken from an auto-ontology-mcp store: type and key value
        let mut sig := ws.sig
        for c in jArr j "cases" do
          let tn := (jStr c "type").getD ""
          let key := (jStr c "key").getD ""
          let cls := onto.terms.find? fun i => nameKey (sig.term i).name == nameKey tn && (sig.term i).kind.isClass
          match cls with
          | some cid =>
            let (g, ii) := sig.indId s!"key:{key}"
            sig := g
            onto := { onto with rules := onto.rules.push ⟨.isA ii cid, name⟩,
                                cases := onto.cases.push { key := key, cls := cid, onto := name } }
          | none => bad := bad.push s!"{f.fileName.getD ""}: unknown type {tn}"
        ws := { ws with sig := sig }
      else
        bad := bad.push s!"{f.fileName.getD ""}: neither a property_graph (schema and entities) nor a cases file"
  onto := { onto with title := title, version := version, files := files.map (·.toString),
                      unread := onto.unread ++ bad.map ("unreadable: " ++ ·) }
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
    let j ← readJsonInput f
    do
      for c in jArr j "concepts" do
        let cn := (jStr c "name").getD ""
        if cn == "" then continue
        let (g, i) := ws.sig.termId (base ++ cn) name cn
        let tx := (jStr c "description").getD ""
        let k : Kind := if jStr c "kind" == some "property" then .prop else .cls
        ws := { ws with sig := g.setTerm i fun t => { t with onto := name, kind := k, text := tx } }
        o := { o with terms := o.terms.push i }
      pending := pending.push (j, f.toString)
  ws := { ws with ontos := ws.ontos.push o }
  let idx := ws.ontos.size - 1
  for (j, file) in pending do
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
    let (ws', ps) := readProposals ws j "layer" file
    ws := { ws' with proposals := ws'.proposals ++ ps }
  logLine s!"read layer {name}: {(ws.ontos[idx]!).terms.size} concepts"
  return ws

/-- Read decisions: cases with classes they are in or not in, and mappings. -/
def loadDecisions (ws : Workspace) (dir : FilePath) : IO Workspace := do
  let mut ws := ws
  for f in (← listDir dir).filter (·.extension == some "json") do
    let j ← readJsonInput f
    do
      for c in jArr j "cases" do
        let key := (jStr c "id" <|> jStr c "key").getD ""
        if key == "" then continue
        for (lst, neg) in [(jStrs c "in", false), (jStrs c "not_in", true)] do
          for r in lst do
            match resolveRef ws r with
            | some cid =>
              let onto := (ws.sig.term cid).onto
              let cr : CaseRec := { key := key, cls := cid, onto := onto, human := true, negated := neg }
              ws := { ws with humanCases := ws.humanCases.push cr }
            | none => inputError s!"{f}: a decided case names {r}, which no ontology defines"
      let (ws', ps) := readProposals ws j "human" f.toString
      if ws'.warnings.size > ws.warnings.size then
        inputError s!"decision {ws'.warnings.back!}, which no ontology defines"
      ws := { ws' with decisions := ws'.decisions ++ ps.map fun p => { p with by_ := "human" } }
  return ws

/-- Read the whole working folder. -/
def loadWorkspace (root : FilePath) : IO Workspace := do
  let mut ws : Workspace := { root := root.toString }
  if ← (root / "ontologies").isDir then
    for d in ← listDir (root / "ontologies") do
      if ← d.isDir then ws ← loadOntology ws d
  else
    -- a folder of loose files: each file is one ontology, named after the file
    for f in ← listDir root do
      let fn := f.fileName.getD ""
      if fn.startsWith "." then continue
      if f.extension == some "nt" || f.extension == some "jsonld" || f.extension == some "json" then
        let stem := (fn.splitOn ".").head!
        ws ← loadOntology ws root (some (stem, #[f]))
  for d in ← listDir (root / "layers") do
    if ← d.isDir then ws ← loadLayer ws d
  for f in (← listDir (root / "mappings")).filter (·.extension == some "json") do
    let j ← readJsonInput f
    let (ws', ps) := readProposals ws j "ai" (f.fileName.getD "")
    ws := { ws' with proposals := ws'.proposals ++ ps }
  if ws.ontos.all (·.isLayer) then
    inputError s!"{root}: no ontologies found; put each ontology in {root / "ontologies"}/<name>/"
  ws ← loadDecisions ws (root / "decisions")
  for w in ws.warnings do logLine s!"warning: {w}"
  return ws

end MetaOntology
