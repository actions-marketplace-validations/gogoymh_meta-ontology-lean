import MetaOntology

/-!
# `meta-ontology` command line

    meta-ontology check <folder> [--out <dir>] [--lang en|ko] [--baseline <dir>] [--incremental] [--queries <file>] [--cert <file>] [--shadow <dir>] [--no-kernel]
    meta-ontology export --to auto-ontology-mcp|ontology-anything [--report <report.json>] [--folder <dir>] [-o <file>]
    meta-ontology query <folder> --spec <queries.json> [-o <file>]
    meta-ontology evidence <folder> [--aom <evidence.json>] [-o <file>]
    meta-ontology concepts <folder> [-o <dir>]
    meta-ontology context <folder> [-o <file>]
    meta-ontology cert <folder> [-o <file>] [--no-kernel]
    meta-ontology diff <old-file> <new-file> [-o <file>]
    meta-ontology conversion <original-file> <converted-file> [--warnings <page.md>] [--out <dir>] [-o <file>] [--no-kernel]
    meta-ontology semdiff <old-file> <new-file> [--data <file>]... [--workspace <dir>] [--md <file>] [--title <name>] [--out <dir>] [-o <file>] [--no-kernel] [--no-patches]
    meta-ontology roundtrip <folder> [-o <file>]
    meta-ontology patch <folder> [<report.json>] [--md <file>] [--out <dir>] [-o <file>]
    meta-ontology provenance <output.json> --folder <dir>
    meta-ontology oa-loss <run-folder> [--out <dir>] [-o <file>] [--no-kernel]

`oa-loss` checks Ontology Anything's `loss_report` of each output of one run
against what our readers find in that output, with the run's `property_graph`
as reference, and exits 1 when a claim disagrees with what it finds.
`roundtrip` reads every export back and exits 1 when one loses a rule it
does not list as left out, or adds one.
`patch` writes each mapping a check proved as a snippet in each side's own
notation, read back by the same reader before it is offered.
`semdiff` exits 1 when the change is breaking (a rule lost, a class emptied,
data or a mapping broken), 0 when it is additive or changes no rule.
Every command that reads a folder takes `--max-file-bytes <n>`: a larger file
is not read (512 MiB by default).

`diff` exits 0 when both files hold the same statements and 1 when they do not.
`provenance` exits 0 when every file an output was made from is unchanged and
1 when one changed.
`check` exits 1 when the report has a conflict, 2 on a usage or input error.
Every error, expected or not, ends with one line on standard error and exit
code 2, so 1 always means a conflict.
-/

open MetaOntology
open Lean (Json)

def usage : String :=
  "usage:\n" ++
  "  meta-ontology check <folder> [--out <dir>] [--lang en|ko] [--baseline <dir>] [--incremental] [--queries <file>] [--cert <file>] [--shadow <dir>] [--no-kernel]\n" ++
  "  meta-ontology export --to auto-ontology-mcp|ontology-anything [--report <report.json>] [--folder <dir>] [-o <file>]\n" ++
  "  meta-ontology query <folder> --spec <queries.json> [-o <file>]\n" ++
  "  meta-ontology evidence <folder> [--aom <evidence.json>] [-o <file>]\n" ++
  "  meta-ontology concepts <folder> [-o <dir>]\n" ++
  "  meta-ontology context <folder> [-o <file>]\n" ++
  "  meta-ontology cert <folder> [-o <file>] [--no-kernel]\n" ++
  "  meta-ontology diff <old-file> <new-file> [-o <file>]\n" ++
  "  meta-ontology conversion <original-file> <converted-file> [--warnings <page.md>] [--out <dir>] [-o <file>] [--no-kernel]\n" ++
  "  meta-ontology semdiff <old-file> <new-file> [--data <file>]... [--workspace <dir>] [--md <file>] [--title <name>] [--out <dir>] [-o <file>] [--no-kernel] [--no-patches]\n" ++
  "  meta-ontology roundtrip <folder> [-o <file>]\n" ++
  "  meta-ontology patch <folder> [<report.json>] [--md <file>] [--out <dir>] [-o <file>]\n" ++
  "  meta-ontology provenance <output.json> --folder <dir>\n" ++
  "  meta-ontology oa-loss <run-folder> [--out <dir>] [-o <file>] [--no-kernel]\n" ++
  "  every command that reads a folder takes --max-file-bytes <n> (512 MiB by default)\n"

def systemLang : IO Lang := do
  for v in ["LC_ALL", "LC_MESSAGES", "LANG"] do
    if let some x ← IO.getEnv v then
      if x != "" then return if x.startsWith "ko" then .ko else .en
  return .en

structure Opts where
  folder : Option String := none
  out : String := "out"
  lang : Option Lang := none
  baseline : Option String := none
  incremental : Bool := false
  queries : Option String := none
  cert : Option String := none
  spec : Option String := none
  aom : Option String := none
  shadow : Option String := none
  kernel : Bool := true
  to : Option String := none
  report : String := "out/report.json"
  output : Option String := none
  limits : ReadLimits := {}
  /-- positional arguments after the folder (`diff` takes two files) -/
  extra : Array String := #[]
  /-- `conversion`: the converter's own list of what it could not express -/
  warnings : Option String := none
  /-- `semdiff`: data files whose facts are checked against the new rules -/
  data : Array String := #[]
  /-- `semdiff`: a workspace whose mappings are checked before and after -/
  workspace : Option String := none
  /-- `semdiff`: where the short Markdown report goes -/
  md : Option String := none
  /-- `semdiff`: the name the Markdown report gives the file -/
  title : String := ""
  /-- `semdiff`: no restoring patches -/
  patches : Bool := true

partial def parseOpts : List String → Opts → Except String Opts
  | [], o => .ok o
  | "--out" :: v :: rest, o => parseOpts rest { o with out := v }
  | "--lang" :: v :: rest, o =>
    if v == "en" then parseOpts rest { o with lang := some .en }
    else if v == "ko" then parseOpts rest { o with lang := some .ko }
    else .error s!"unknown language {v}"
  | "--baseline" :: v :: rest, o => parseOpts rest { o with baseline := some v }
  | "--incremental" :: rest, o => parseOpts rest { o with incremental := true }
  | "--queries" :: v :: rest, o => parseOpts rest { o with queries := some v }
  | "--cert" :: v :: rest, o => parseOpts rest { o with cert := some v }
  | "--spec" :: v :: rest, o => parseOpts rest { o with spec := some v }
  | "--aom" :: v :: rest, o => parseOpts rest { o with aom := some v }
  | "--folder" :: v :: rest, o => parseOpts rest { o with folder := some v }
  | "--shadow" :: v :: rest, o => parseOpts rest { o with shadow := some v }
  | "--no-kernel" :: rest, o => parseOpts rest { o with kernel := false }
  | "--to" :: v :: rest, o => parseOpts rest { o with to := some v }
  | "--warnings" :: v :: rest, o => parseOpts rest { o with warnings := some v }
  | "--data" :: v :: rest, o => parseOpts rest { o with data := o.data.push v }
  | "--workspace" :: v :: rest, o => parseOpts rest { o with workspace := some v }
  | "--md" :: v :: rest, o => parseOpts rest { o with md := some v }
  | "--title" :: v :: rest, o => parseOpts rest { o with title := v }
  | "--no-patches" :: rest, o => parseOpts rest { o with patches := false }
  | "--report" :: v :: rest, o => parseOpts rest { o with report := v }
  | "-o" :: v :: rest, o => parseOpts rest { o with output := some v }
  | "--max-file-bytes" :: v :: rest, o =>
    match v.toNat? with
    | some n => parseOpts rest { o with limits := { o.limits with maxFileBytes := n } }
    | none => .error s!"--max-file-bytes takes a number of bytes, not {v}"
  | x :: rest, o =>
    if x.startsWith "-" then .error s!"unknown option {x}"
    else if o.folder.isNone then parseOpts rest { o with folder := some x }
    else parseOpts rest { o with extra := o.extra.push x }

def writeJson (p : System.FilePath) (j : Json) : IO Unit :=
  IO.FS.writeFile p (j.pretty 100 ++ "\n")

def emitJsonOut (output? : Option String) (j : Json) : IO Unit :=
  match output? with
  | some f => writeJson f j
  | none => IO.println (j.pretty 100)

def runCheck (o : Opts) : IO UInt32 := do
  let some folder := o.folder | IO.eprint usage; return 2
  if !(← System.FilePath.isDir folder) then
    IO.eprintln s!"meta-ontology: {folder} is not a folder"
    return 2
  let lang ← match o.lang with | some l => pure l | none => systemLang
  let t0 ← IO.monoMsNow
  logLine s!"check {folder}"
  let ws ← loadWorkspace folder (o.shadow.map System.FilePath.mk) o.limits
  let _ ← logTime "read" t0 s!"{ws.ontos.size} ontologies, {ws.sig.terms.size} terms"
  let mut baseJson : Option Json := none
  let mut baseEv : Option Json := none
  if let some b := o.baseline then
    match ← (readJsonFile (System.FilePath.mk b / "report.json")).toBaseIO with
    | .ok (.ok j) => baseJson := some j
    | _ => logLine s!"baseline {b}/report.json could not be read"
    match ← (readJsonFile (System.FilePath.mk b / "evidence.json")).toBaseIO with
    | .ok (.ok j) => baseEv := some j
    | _ => pure ()
  let mut queriesJson : Option Json := none
  if let some qf := o.queries then
    match ← (readJsonFile qf).toBaseIO with
    | .ok (.ok j) => queriesJson := some j
    | _ => logLine s!"queries {qf} could not be read"
  let prior : Std.HashSet String := match baseJson with
    | some j => (jArr j "mappings").foldl (fun s m =>
        if jStr m "status" == some "match" || jStr m "status" == some "difference" then
          s.insert s!"{(jStr m "source").getD ""}|{(jStr m "target").getD ""}" else s) {}
    | none => {}
  let a ← analyze ws prior
  let tRev ← IO.monoMsNow
  let review := reviewSchema a.ctx
  logLine s!"schema review: {review.heldTotal} held facts, {review.used} used, {review.shadowTotal} shadow facts ({review.shadowUsed} used, {review.blindSpots.size} blind spots), {review.proved} proved to break a rule, {review.proposals.size} rules to change"
  let tItems ← logTime "schema review" tRev
  let items := buildItems a ++ review.items
  let factConflicts := detectFactConflicts a
  let out : System.FilePath := o.out
  IO.FS.createDirAll out
  let tKernel ← logTime "items" tItems s!"{items.size} items, {factConflicts.size} fact conflicts"

  -- Determine changed ontologies if baseline evidence is available
  let changedOntos : Std.HashSet String := match baseEv with
    | some ev => Id.run do
      let baseOntoRules := ev.getObjValD "ontology_rules"
      let mut s : Std.HashSet String := {}
      for onto in a.ctx.ws.ontos do
        let curSet : Std.HashSet String := (onto.rules.map (ruleFingerprint a.ctx)).foldl (·.insert ·) {}
        let oldSet : Std.HashSet String := (jStrs baseOntoRules onto.name).foldl (·.insert ·) {}
        let mut ch := curSet.size != oldSet.size
        if !ch then
          for fp in curSet.toArray do
            if !oldSet.contains fp then ch := true
        if ch then s := s.insert onto.name
      return s
    | none => {}

  let kr ← if o.kernel then
      match o.incremental, baseJson with
      | true, some bj => runKernelIncremental a items out bj changedOntos factConflicts
      | _, _ => runKernel a items out factConflicts
    else pure { consistency := buildConsistencyProofs a, note := "turned off with --no-kernel" }
  let tReport ← logTime "kernel" tKernel (if o.kernel then "" else "turned off")
  -- a revised schema only when the review proposes a change; an old one is removed
  let mut schemaFiles : Array String := #[]
  for onto in a.ctx.ws.ontos do
    let f := out / "schema" / s!"{onto.name}.json"
    match review.revised a.ctx onto with
    | some j =>
      IO.FS.createDirAll (out / "schema")
      writeJson f j
      schemaFiles := schemaFiles.push s!"schema/{onto.name}.json"
      logLine s!"schema review: revised schema of {onto.name} written to {f}"
    | none => if ← f.pathExists then IO.FS.removeFile f
  let mut r : Run := { a := a, items := items, lang := lang, kernel := kr.items,
                       verdictKernel := kr.verdicts, factConflictKernel := kr.factConflicts,
                       consistency := kr.consistency,
                       kernelProved := kr.provedCount, kernelRefuted := kr.refutedCount,
                       kernelConsistent := kr.consistentCount, kernelNote := kr.note,
                       cwKernel := kr.closedWorld, axiomAudit := kr.axioms,
                       review := review, schemaFiles := schemaFiles,
                       factConflicts := factConflicts }
  let mut reportOut := r.json
  if let some bj := baseJson then
    r := { r with changes := changesAgainst r bj baseEv }
    let elapsed := (← IO.monoMsNow) - t0
    let imp := computeImpact r bj baseEv queriesJson elapsed
    reportOut := r.json.setObjVal! "impact" (impactJson imp)
  writeJson (out / "report.json") reportOut
  let evOut := r.evidenceJson.setObjVal! "ontology_rules" (ontologyRulesJson a.ctx)
  writeJson (out / "evidence.json") evOut
  IO.FS.writeFile (out / "report.md") r.markdown
  IO.FS.createDirAll (out / "ontologies")
  for onto in a.ctx.ws.ontos do
    IO.FS.writeFile (out / "ontologies" / s!"{onto.name}.md") (r.ontologyMarkdown onto.name)
  if let some cf := o.cert then
    let certJson := buildCertificate r
    writeJson cf certJson
    logLine s!"certificate written to {cf}"
  let _ ← logTime "report" tReport
  -- constraint violations are findings about cases, not contradictions: they
  -- leave the exit code alone (1 still means a conflict); see CHANGELOG
  let conflicts := a.count .conflict + (items.filter fun it => it.mapping.isNone && it.status == .conflict).size + r.factConflicts.size
  logLine s!"done in {(← IO.monoMsNow) - t0} ms: match {a.count .matched}, difference {a.count .difference}, conflict {a.count .conflict}, unconfirmed {a.count .unconfirmed}, discarded {a.count .discarded}, residual {a.residualCount}, fact_conflicts {r.factConflicts.size}, constraint_violations {r.constraintViolations.size}; report in {out}"
  return if conflicts > 0 then 1 else 0

def runExport (o : Opts) : IO UInt32 := do
  match o.to with
  | some "auto-ontology-mcp" =>
    match ← (readJsonFile o.report).toBaseIO with
    | .ok (.ok j) =>
      if (jStr (j.getObjValD "tool") "name") != some "meta-ontology" || !(j.getObjValD "mappings" matches .arr _) then
        IO.eprintln s!"meta-ontology: {o.report} is not a report of meta-ontology check"
        return 2
      let e := exportAomDerived j o.report (← IO.FS.readBinFile o.report)
      emitJsonOut o.output e
      for x in jArr e "skipped" do
        logLine s!"join skipped: {(jStr x "source").getD ""} -> {(jStr x "target").getD ""}: {(jStr x "reason").getD ""}"
      logLine s!"exported {(jArr e "save_concept").size} save_concept, {(jArr e "set_relationship").size} set_relationship, {(jArr e "term_relations").size} term_relations, and {(jArr e "relationships").size} relationships, {(jArr e "skipped").size} joins skipped, {(jArr e "fact_conflicts").size} fact_conflicts"
      return 0
    | _ =>
      IO.eprintln s!"meta-ontology: cannot read {o.report}; run check first"
      return 2
  | some "ontology-anything" =>
    let some folder := o.folder | IO.eprintln "meta-ontology: export --to ontology-anything requires --folder <workspace>"; return 2
    let ws ← loadWorkspace folder (limits := o.limits)
    let a ← analyze ws
    let rep := (runConceptsReport a).setObjVal! "derived_from" (derivedFrom (sourcesJson a.ctx.ws.sources))
    emitJsonOut o.output rep
    return 0
  | _ =>
    IO.eprintln "meta-ontology: export supports --to auto-ontology-mcp or --to ontology-anything"
    return 2

def runQueryCmd (o : Opts) : IO UInt32 := do
  let some folder := o.folder | IO.eprint usage; return 2
  let some sp := o.spec | IO.eprintln "meta-ontology: query requires --spec <queries.json>"; return 2
  let ws ← loadWorkspace folder (limits := o.limits)
  let a ← analyze ws
  let (scopes, bridges) ← loadWorkspaceScopes folder a.ctx.ws
  let sj ← readJsonInput sp
  match runQuerySuite a sj scopes bridges with
  | .ok res => emitJsonOut o.output res; return 0
  | .error e => IO.eprintln s!"meta-ontology: query error: {e}"; return 2

def runEvidenceCmd (o : Opts) : IO UInt32 := do
  let some folder := o.folder | IO.eprint usage; return 2
  let ws ← loadWorkspace folder (limits := o.limits)
  let a ← analyze ws
  let aom? ← match o.aom with
    | some p => some <$> readJsonInput p
    | none => pure none
  let res := runEvidenceReport a aom?
  emitJsonOut o.output res
  return 0

def runConceptsCmd (o : Opts) : IO UInt32 := do
  let some folder := o.folder | IO.eprint usage; return 2
  let ws ← loadWorkspace folder (limits := o.limits)
  let a ← analyze ws
  let rep := (runConceptsReport a).setObjVal! "derived_from" (derivedFrom (sourcesJson a.ctx.ws.sources))
  match o.output with
  | some dir =>
    let d : System.FilePath := dir
    IO.FS.createDirAll d
    writeJson (d / "concepts.json") rep
    writeJson (d / "schema.json") (rep.getObjValD "ontology_anything_schema")
    writeJson (d / "known_entities.json") (rep.getObjValD "known_entities")
    logLine s!"concepts written to {d} (concepts.json, schema.json, known_entities.json)"
  | none => IO.println (rep.pretty 100)
  return 0

def runContextCmd (o : Opts) : IO UInt32 := do
  let some folder := o.folder | IO.eprint usage; return 2
  let ws ← loadWorkspace folder (limits := o.limits)
  let a ← analyze ws
  let res ← runContextCheck folder a
  emitJsonOut o.output res
  return 0

def runCertCmd (o : Opts) : IO UInt32 := do
  let some folder := o.folder | IO.eprint usage; return 2
  let ws ← loadWorkspace folder (limits := o.limits)
  let a ← analyze ws
  let review := reviewSchema a.ctx
  let items := buildItems a ++ review.items
  let factConflicts := detectFactConflicts a
  let kr ← if o.kernel then
      let tmpDir : System.FilePath := o.out
      IO.FS.createDirAll tmpDir
      runKernel a items tmpDir factConflicts
    else pure { consistency := buildConsistencyProofs a, note := "turned off with --no-kernel" }
  let r : Run := { a := a, items := items, lang := .en, kernel := kr.items,
                   verdictKernel := kr.verdicts, factConflictKernel := kr.factConflicts,
                   consistency := kr.consistency,
                   kernelProved := kr.provedCount, kernelRefuted := kr.refutedCount,
                   kernelConsistent := kr.consistentCount, kernelNote := kr.note,
                       cwKernel := kr.closedWorld, axiomAudit := kr.axioms,
                   review := review, factConflicts := factConflicts }
  let (scopes, _) ← loadWorkspaceScopes folder a.ctx.ws
  let scope := match a.ctx.ws.ontos[0]? with
    | some o0 => scopes.getD o0.name {}
    | none => {}
  let cert := buildCertificate r scope
  emitJsonOut o.output cert
  return 0

/-- `diff <old> <new>`: the statement patch from one file to the other. -/
def runDiffCmd (o : Opts) : IO UInt32 := do
  let (some oldF, some newF) := (o.folder, o.extra[0]?) | IO.eprint usage; return 2
  match ← readDiffSide (System.FilePath.mk oldF) "~old." o.limits, ← readDiffSide (System.FilePath.mk newF) "~new." o.limits with
  | .ok a, .ok b =>
    let (j, same) := diffSides a b
    emitJsonOut o.output j
    logLine s!"diff {oldF} -> {newF}: {(jArr j "added").size} added, {(jArr j "removed").size} removed, same statements {same}, same bytes {a.sha256 == b.sha256}"
    return if same then 0 else 1
  | .error e, _ | _, .error e =>
    IO.eprintln s!"meta-ontology: {e}"
    return 2

/-- `conversion <original> <converted>`: what the conversion lost, added and
kept, each rule with a kernel-checked proof or countermodel where the judge
decides it. Exits 0 when nothing was lost or added, 1 otherwise, 2 on an input
error. -/
def runConversionCmd (o : Opts) : IO UInt32 := do
  let (some origF, some convF) := (o.folder, o.extra[0]?) | IO.eprint usage; return 2
  for f in [origF, convF] do
    if !(← System.FilePath.pathExists f) then
      IO.eprintln s!"meta-ontology: {f} does not exist"; return 2
  let md ← match o.warnings with
    | some w => some <$> IO.FS.readFile w
    | none => pure none
  let (res, g) ← Conversion.run origF convF md
  let (oRules, cRules) := (res.oAll, res.cAll)
  let res ← if o.kernel then Conversion.runKernel res (System.FilePath.mk o.out) oRules cRules else pure res
  let j := res.toJson g oRules cRules
  emitJsonOut o.output j
  let n (k : String) : Nat := (j.getObjValAs? Nat k).toOption.getD 0
  logLine s!"conversion {origF} -> {convF}: {n "preserved"} of {n "original_rules"} original rules preserved, {n "lost"} lost ({n "lost_not_warned"} not warned), {n "added"} added, {n "original_undecided" + n "converted_undecided"} undecided"
  return if n "lost" == 0 && n "added" == 0 then 0 else 1

/-- `oa-loss <run>`: Ontology Anything's loss_report claims against what our
readers find in each output. Exits 1 when a claim disagrees, 0 otherwise, 2 on
an input error. -/
def runOaLossCmd (o : Opts) : IO UInt32 := do
  let some dir := o.folder | IO.eprint usage; return 2
  if !(← System.FilePath.isDir dir) then
    IO.eprintln s!"meta-ontology: {dir} is not a folder"; return 2
  let t0 ← IO.monoMsNow
  let (j, n) ← OaLoss.run dir (if o.kernel then some (System.FilePath.mk o.out / "oa-loss") else none)
  emitJsonOut o.output j
  let k (key : String) : Nat := (j.getObjValAs? Nat key).toOption.getD 0
  logLine s!"oa-loss {dir}: {k "agree"} claims agree, {n} disagree, {k "not_compared"} not compared, {k "not_claimed"} not claimed, in {(← IO.monoMsNow) - t0} ms"
  return if n == 0 then 0 else 1

/-- `semdiff <old> <new>`: what a new version lost, added, emptied and broke,
with a verdict. Exits 1 when the change is breaking, 0 otherwise, 2 on an
input error. -/
def runSemDiffCmd (o : Opts) : IO UInt32 := do
  let (some oldF, some newF) := (o.folder, o.extra[0]?) | IO.eprint usage; return 2
  for f in [oldF, newF] ++ o.data.toList do
    if !(← System.FilePath.pathExists f) then
      IO.eprintln s!"meta-ontology: {f} does not exist"; return 2
  let work : System.FilePath := o.out
  let (res, g) ← SemDiff.run oldF newF (o.data.map System.FilePath.mk) (o.workspace.map System.FilePath.mk) work o.patches
  let res ← if o.kernel then SemDiff.runKernel res work else pure res
  emitJsonOut o.output (res.toJson g)
  if let some m := o.md then IO.FS.writeFile m (res.markdown g o.title)
  logLine s!"semdiff {oldF} -> {newF}: {res.verdict}: {res.summary}"
  return if res.verdict == "breaking" then 1 else 0

/-- `roundtrip <folder>`: every export target read back and compared with the
original; exits 1 when an export loses a rule it does not list, or adds one. -/
def runRoundTripCmd (o : Opts) : IO UInt32 := do
  let some dir := o.folder | IO.eprint usage; return 2
  let ws ← loadWorkspace dir (limits := o.limits)
  let a ← analyze ws
  let oa := runConceptsReport a
  let rep := ({ a := a, items := buildItems a, lang := .en } : Run).json
  let aom := exportAom rep
  let rs := #[RoundTrip.ontologyAnything a oa, RoundTrip.autoOntologyMcp rep aom]
  emitJsonOut o.output (Json.mkObj [("ok", Json.bool (rs.all (·.ok))), ("targets", Json.arr (rs.map (·.toJson)))])
  for r in rs do
    logLine s!"roundtrip {r.target}: {r.carried} of {r.compared} rules came back, {r.lost.size - r.silent.size} lost as listed, {r.silent.size} lost silently, {r.added.size} added, {r.undecided} undecided ({r.note})"
    for l in r.silent do logLine s!"roundtrip {r.target}: lost silently: {l.text}"
    for x in r.added do logLine s!"roundtrip {r.target}: added: {x}"
  return if rs.all (·.ok) then 0 else 1

/-- `patch <folder>`: each proved mapping as a snippet in each side's own
notation, read back before it is offered. -/
def runPatchCmd (o : Opts) : IO UInt32 := do
  let some dir := o.folder | IO.eprint usage; return 2
  let (outs, proved) ← PatchRun.run dir (o.extra[0]?.map System.FilePath.mk) o.out
  emitJsonOut o.output (PatchRun.toJson outs proved)
  if let some m := o.md then IO.FS.writeFile m (PatchRun.markdown outs proved)
  return 0

/-- `provenance <output.json> --folder <dir>`: is every file the output was
made from still the same? The output is the positional argument, the folder
comes with `--folder`. -/
def runProvenanceCmd (args : List String) : IO UInt32 := do
  let rec split : List String → Option String → Option String → Array String → Option String × Option String × Array String
    | "--folder" :: v :: rest, out, _, more => split rest out (some v) more
    | x :: rest, none, fo, more => split rest (some x) fo more
    | x :: rest, out, fo, more => split rest out fo (more.push x)
    | [], out, fo, more => (out, fo, more)
  let (some outFile, some folder, more) := split args none none #[] | IO.eprint usage; return 2
  let o ← match parseOpts more.toList {} with
    | .ok o => pure o
    | .error e => IO.eprintln s!"meta-ontology: {e}"; return 2
  let j ← match ← (readJsonFile outFile).toBaseIO with
    | .ok (.ok j) => pure j
    | _ => IO.eprintln s!"meta-ontology: cannot read {outFile} as JSON"; return 2
  let ws ← loadWorkspace folder (limits := o.limits)
  let fromFile := jStr ((j.getObjValD "derived_from").getObjValD "from") "file"
  let fromNow ← match fromFile with
    | some f => do
      match ← (IO.FS.readBinFile f).toBaseIO with
      | .ok b => pure (some (sha256HexOfBytes b))
      | .error _ => pure none
    | none => pure none
  match provenanceCheck j ws fromNow with
  | .ok (res, fresh) =>
    emitJsonOut o.output res
    logLine s!"provenance {outFile}: fresh {fresh}, {(jArr res "changes").size} changes against {folder}"
    return if fresh then 0 else 1
  | .error e => IO.eprintln s!"meta-ontology: {outFile}: {e}"; return 2

def mainCore (args : List String) : IO UInt32 := do
  match args with
  | "check" :: rest =>
    match parseOpts rest {} with
    | .ok o => runCheck o
    | .error e => IO.eprintln s!"meta-ontology: {e}"; IO.eprint usage; return 2
  | "export" :: rest =>
    match parseOpts rest {} with
    | .ok o => runExport o
    | .error e => IO.eprintln s!"meta-ontology: {e}"; IO.eprint usage; return 2
  | "query" :: rest =>
    match parseOpts rest {} with
    | .ok o => runQueryCmd o
    | .error e => IO.eprintln s!"meta-ontology: {e}"; IO.eprint usage; return 2
  | "evidence" :: rest =>
    match parseOpts rest {} with
    | .ok o => runEvidenceCmd o
    | .error e => IO.eprintln s!"meta-ontology: {e}"; IO.eprint usage; return 2
  | "concepts" :: rest =>
    match parseOpts rest {} with
    | .ok o => runConceptsCmd o
    | .error e => IO.eprintln s!"meta-ontology: {e}"; IO.eprint usage; return 2
  | "context" :: rest =>
    match parseOpts rest {} with
    | .ok o => runContextCmd o
    | .error e => IO.eprintln s!"meta-ontology: {e}"; IO.eprint usage; return 2
  | "cert" :: rest =>
    match parseOpts rest {} with
    | .ok o => runCertCmd o
    | .error e => IO.eprintln s!"meta-ontology: {e}"; IO.eprint usage; return 2
  | "diff" :: rest =>
    match parseOpts rest {} with
    | .ok o => runDiffCmd o
    | .error e => IO.eprintln s!"meta-ontology: {e}"; IO.eprint usage; return 2
  | "conversion" :: rest =>
    match parseOpts rest {} with
    | .ok o => runConversionCmd o
    | .error e => IO.eprintln s!"meta-ontology: {e}"; IO.eprint usage; return 2
  | "semdiff" :: rest =>
    match parseOpts rest {} with
    | .ok o => runSemDiffCmd o
    | .error e => IO.eprintln s!"meta-ontology: {e}"; IO.eprint usage; return 2
  | "roundtrip" :: rest =>
    match parseOpts rest {} with
    | .ok o => runRoundTripCmd o
    | .error e => IO.eprintln s!"meta-ontology: {e}"; IO.eprint usage; return 2
  | "patch" :: rest =>
    match parseOpts rest {} with
    | .ok o => runPatchCmd o
    | .error e => IO.eprintln s!"meta-ontology: {e}"; IO.eprint usage; return 2
  | "oa-loss" :: rest =>
    match parseOpts rest {} with
    | .ok o => runOaLossCmd o
    | .error e => IO.eprintln s!"meta-ontology: {e}"; IO.eprint usage; return 2
  | "provenance" :: rest => runProvenanceCmd rest
  | ["--version"] => IO.println s!"meta-ontology {toolVersion}"; return 0
  | _ => IO.eprint usage; return 2

def main (args : List String) : IO UInt32 := do
  try mainCore args
  catch e =>
    IO.eprintln s!"meta-ontology: error: {oneLine (toString e)}"
    logLine s!"stopped on an input error: {oneLine (toString e)}"
    return 2
