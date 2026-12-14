import MetaOntology

/-!
# `meta-ontology` command line

    meta-ontology check <folder> [--out <dir>] [--lang en|ko] [--baseline <dir>] [--no-kernel]
    meta-ontology export --to auto-ontology-mcp [--report <report.json>] [-o <file>]

`check` exits 1 when the report has a conflict, 2 on a usage or input error.
Every error, expected or not, ends with one line on standard error and exit
code 2, so 1 always means a conflict.
-/

open MetaOntology
open Lean (Json)

def usage : String :=
  "usage:\n  meta-ontology check <folder> [--out <dir>] [--lang en|ko] [--baseline <dir>] [--shadow <dir>] [--no-kernel]\n  meta-ontology export --to auto-ontology-mcp [--report <report.json>] [-o <file>]\n"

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
  shadow : Option String := none
  kernel : Bool := true
  to : Option String := none
  report : String := "out/report.json"
  output : Option String := none

partial def parseOpts : List String → Opts → Except String Opts
  | [], o => .ok o
  | "--out" :: v :: rest, o => parseOpts rest { o with out := v }
  | "--lang" :: v :: rest, o =>
    if v == "en" then parseOpts rest { o with lang := some .en }
    else if v == "ko" then parseOpts rest { o with lang := some .ko }
    else .error s!"unknown language {v}"
  | "--baseline" :: v :: rest, o => parseOpts rest { o with baseline := some v }
  | "--shadow" :: v :: rest, o => parseOpts rest { o with shadow := some v }
  | "--no-kernel" :: rest, o => parseOpts rest { o with kernel := false }
  | "--to" :: v :: rest, o => parseOpts rest { o with to := some v }
  | "--report" :: v :: rest, o => parseOpts rest { o with report := v }
  | "-o" :: v :: rest, o => parseOpts rest { o with output := some v }
  | x :: rest, o =>
    if x.startsWith "-" then .error s!"unknown option {x}"
    else if o.folder.isNone then parseOpts rest { o with folder := some x }
    else .error s!"unexpected argument {x}"

def writeJson (p : System.FilePath) (j : Json) : IO Unit :=
  IO.FS.writeFile p (j.pretty 100 ++ "\n")

def runCheck (o : Opts) : IO UInt32 := do
  let some folder := o.folder | IO.eprint usage; return 2
  if !(← System.FilePath.isDir folder) then
    IO.eprintln s!"meta-ontology: {folder} is not a folder"
    return 2
  let lang ← match o.lang with | some l => pure l | none => systemLang
  let t0 ← IO.monoMsNow
  logLine s!"check {folder}"
  let ws ← loadWorkspace folder (o.shadow.map System.FilePath.mk)
  let mut baseJson : Option Json := none
  let mut baseEv : Option Json := none
  if let some b := o.baseline then
    match ← (readJsonFile (System.FilePath.mk b / "report.json")).toBaseIO with
    | .ok (.ok j) => baseJson := some j
    | _ => logLine s!"baseline {b}/report.json could not be read"
    match ← (readJsonFile (System.FilePath.mk b / "evidence.json")).toBaseIO with
    | .ok (.ok j) => baseEv := some j
    | _ => pure ()
  let prior : Std.HashSet String := match baseJson with
    | some j => (jArr j "mappings").foldl (fun s m =>
        if jStr m "status" == some "match" || jStr m "status" == some "difference" then
          s.insert s!"{(jStr m "source").getD ""}|{(jStr m "target").getD ""}" else s) {}
    | none => {}
  let a ← analyze ws prior
  let review := reviewSchema a.ctx
  logLine s!"schema review: {review.heldTotal} held facts, {review.used} used, {review.shadowTotal} shadow facts ({review.shadowUsed} used, {review.blindSpots.size} blind spots), {review.proved} proved to break a rule, {review.proposals.size} rules to change"
  let items := buildItems a ++ review.items
  let out : System.FilePath := o.out
  IO.FS.createDirAll out
  let kr ← if o.kernel then runKernel a items out
           else pure { consistency := buildConsistencyProofs a, note := "turned off with --no-kernel" }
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
                       verdictKernel := kr.verdicts, consistency := kr.consistency,
                       kernelProved := kr.provedCount, kernelRefuted := kr.refutedCount,
                       kernelConsistent := kr.consistentCount, kernelNote := kr.note,
                       review := review, schemaFiles := schemaFiles }
  if let some bj := baseJson then r := { r with changes := changesAgainst r bj baseEv }
  writeJson (out / "report.json") r.json
  writeJson (out / "evidence.json") r.evidenceJson
  IO.FS.writeFile (out / "report.md") r.markdown
  IO.FS.createDirAll (out / "ontologies")
  for onto in a.ctx.ws.ontos do
    IO.FS.writeFile (out / "ontologies" / s!"{onto.name}.md") (r.ontologyMarkdown onto.name)
  let conflicts := a.count .conflict + (items.filter fun it => it.mapping.isNone && it.status == .conflict).size + r.factConflicts.size
  logLine s!"done in {(← IO.monoMsNow) - t0} ms: match {a.count .matched}, difference {a.count .difference}, conflict {a.count .conflict}, unconfirmed {a.count .unconfirmed}, discarded {a.count .discarded}, residual {a.residualCount}, fact_conflicts {r.factConflicts.size}; report in {out}"
  return if conflicts > 0 then 1 else 0

def runExport (o : Opts) : IO UInt32 := do
  if o.to != some "auto-ontology-mcp" then
    IO.eprintln "meta-ontology: export supports --to auto-ontology-mcp"
    return 2
  match ← (readJsonFile o.report).toBaseIO with
  | .ok (.ok j) =>
    if (jStr (j.getObjValD "tool") "name") != some "meta-ontology" || !(j.getObjValD "mappings" matches .arr _) then
      IO.eprintln s!"meta-ontology: {o.report} is not a report of meta-ontology check"
      return 2
    let e := exportAom j
    match o.output with
    | some f => writeJson f e
    | none => IO.println (e.pretty 100)
    for x in jArr e "skipped" do
      logLine s!"join skipped: {(jStr x "source").getD ""} -> {(jStr x "target").getD ""}: {(jStr x "reason").getD ""}"
    logLine s!"exported {(jArr e "save_concept").size} save_concept and {(jArr e "set_relationship").size} set_relationship arguments, {(jArr e "skipped").size} joins skipped, {(jArr e "fact_conflicts").size} fact_conflicts"
    return 0
  | _ =>
    IO.eprintln s!"meta-ontology: cannot read {o.report}; run check first"
    return 2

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
  | ["--version"] => IO.println s!"meta-ontology {toolVersion}"; return 0
  | _ => IO.eprint usage; return 2

def main (args : List String) : IO UInt32 := do
  try mainCore args
  catch e =>
    IO.eprintln s!"meta-ontology: error: {oneLine (toString e)}"
    logLine s!"stopped on an input error: {oneLine (toString e)}"
    return 2
