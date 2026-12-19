import MetaOntology.Engine.Cache
import MetaOntology.Engine.Certificate

/-!
# `meta-ontology check`

Reads a working folder, checks it and writes the report. With `--baseline
<dir>` it also reports the verdicts that changed since that run and the
changed files that caused each (`changes`, `caused_by`), and the impact of
the change (`impact`). With `--incremental` as well, it reuses what the
baseline computed under keys of its inputs (`Cache.lean`); the report is the
report a check without `--incremental` writes, byte for byte, except
`impact.incremental_ms` (the time the run took).
-/

namespace MetaOntology

open Lean (Json)

structure CheckOpts where
  folder : String
  out : String := "out"
  lang : Lang := .en
  baseline : Option String := none
  incremental : Bool := false
  queries : Option String := none
  cert : Option String := none
  shadow : Option String := none
  kernel : Bool := true
  limits : ReadLimits := {}

def writeJsonFile (p : System.FilePath) (j : Json) : IO Unit :=
  IO.FS.writeFile p (j.pretty 100 ++ "\n")

private def readBytes? (p : System.FilePath) : IO (Option ByteArray) := do
  match ← (IO.FS.readBinFile p).toBaseIO with
  | .ok b => return some b
  | .error _ => return none

private def removeIfThere (p : System.FilePath) : IO Unit := do
  if ← p.pathExists then IO.FS.removeFile p

private def logReuse (reused recomputed : Array String) : IO Unit :=
  logLine s!"reuse: reused [{", ".intercalate reused.toList}]; recomputed [{", ".intercalate recomputed.toList}]"

/-- Reuse the baseline's run whole when its key is this run's key and every
file it kept is unchanged (`Cache.lean`). Gives the exit code, or none when
the run must be made. -/
def reuseWholeRun (o : CheckOpts) (engine key : String) (ws : Workspace) (baseDir : System.FilePath)
    (baseJson : Json) (baseEv : Option Json) (cache : Json) (queriesJson : Option Json) (t0 : Nat) :
    IO (Option UInt32) := do
  let some rec_ := RunRecord.ofJson? (cache.getObjValD "run") | return none
  if rec_.key != key then return none
  -- every file the record names must hold the bytes it held
  let mut bytes : Std.HashMap String ByteArray := {}
  for (f, h) in rec_.files do
    let some b ← readBytes? (baseDir / f) | return none
    if outputPrint b != h then
      logLine s!"baseline file {f} changed since it was written; the run is made again"
      return none
    bytes := bytes.insert f b
  let some md := bytes.get? "report.md" | return none
  let some _ := bytes.get? "report.json" | return none
  let out : System.FilePath := o.out
  IO.FS.createDirAll out
  -- the report: this run's sources, no changes (the verdicts are the baseline's), impact again
  let elapsed := (← IO.monoMsNow) - t0
  let imp := computeImpactOf rec_.impact baseJson baseEv queriesJson elapsed
  let reportOut := baseJson.setObjVal! "sources" (sourcesJson ws.sources)
    |>.setObjVal! "changes" (Json.arr #[]) |>.setObjVal! "impact" (impactJson imp)
  let reportText := reportOut.pretty 100 ++ "\n"
  if rec_.mdChangesAt + rec_.mdChangesLen > md.size then return none
  let mdOut := md.extract 0 rec_.mdChangesAt ++ md.extract (rec_.mdChangesAt + rec_.mdChangesLen) md.size
  IO.FS.writeFile (out / "report.json") reportText
  IO.FS.writeBinFile (out / "report.md") mdOut
  for (f, _) in rec_.files do
    if f == "report.json" || f == "report.md" then continue
    let some b := bytes.get? f | continue
    if let some dir := (out / f).parent then IO.FS.createDirAll dir
    IO.FS.writeBinFile (out / f) b
  -- a revised schema or proofs file the baseline did not write is not left behind
  for onto in ws.ontos do
    let f := s!"schema/{onto.name}.json"
    if !(rec_.files.any (·.1 == f)) then removeIfThere (out / f)
  if !(rec_.files.any (·.1 == "proofs/Proofs.lean")) then removeIfThere (out / "proofs" / "Proofs.lean")
  let files := rec_.files.map fun (f, h) =>
    if f == "report.json" then (f, outputPrint reportText.toUTF8)
    else if f == "report.md" then (f, outputPrint mdOut) else (f, h)
  let rec' := { rec_ with mdChangesLen := 0, files := files }
  writeJsonFile (out / "cache.json") (cacheJson engine (jStrs cache "kernel") (jStrs cache "kernel_failed") (cache.getObjValD "alone") (some rec')
    (cache.getObjValD "lean_env"))
  logReuse #["whole run"] #["read"]
  logLine s!"done in {(← IO.monoMsNow) - t0} ms (reused the baseline run): {rec_.done}; report in {out}"
  return some (if rec_.conflicts > 0 then 1 else 0)

def runCheck (o : CheckOpts) (engine : String) : IO UInt32 := do
  let folder := o.folder
  if !(← System.FilePath.isDir folder) then
    IO.eprintln s!"meta-ontology: {folder} is not a folder"
    return 2
  let lang := o.lang
  let t0 ← IO.monoMsNow
  logLine s!"check {folder}"
  let ws ← loadWorkspace folder (o.shadow.map System.FilePath.mk) o.limits
  let _ ← logTime "read" t0 s!"{ws.ontos.size} ontologies, {ws.sig.terms.size} terms"
  let mut baseJson : Option Json := none
  let mut baseEv : Option Json := none
  let mut cache : Option Json := none
  if let some b := o.baseline then
    match ← (readJsonFile (System.FilePath.mk b / "report.json")).toBaseIO with
    | .ok (.ok j) => baseJson := some j
    | _ => logLine s!"baseline {b}/report.json could not be read"
    match ← (readJsonFile (System.FilePath.mk b / "evidence.json")).toBaseIO with
    | .ok (.ok j) => baseEv := some j
    | _ => pure ()
    if o.incremental && baseJson.isSome then cache ← readCache b engine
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
  let toolFound := (← toolRoot).isSome
  let key := runKey engine ws prior lang o.kernel toolFound
  if let (some c, some bj, some b, none) := (cache, baseJson, o.baseline, o.cert) then
    if let some code ← reuseWholeRun o engine key ws b bj baseEv c queriesJson t0 then
      return code
  let a ← analyze ws prior (match cache with
    | some c => aloneSeedOf engine (c.getObjValD "alone")
    | none => fun _ => #[])
  let tRev ← IO.monoMsNow
  let review := reviewSchema a.ctx
  logLine s!"schema review: {review.heldTotal} held facts, {review.used} used, {review.shadowTotal} shadow facts ({review.shadowUsed} used, {review.blindSpots.size} blind spots), {review.proved} proved to break a rule, {review.proposals.size} rules to change"
  let tItems ← logTime "schema review" tRev
  let items := buildItems a ++ review.items
  let factConflicts := detectFactConflicts a
  let out : System.FilePath := o.out
  IO.FS.createDirAll out
  let tKernel ← logTime "items" tItems s!"{items.size} items, {factConflicts.size} fact conflicts"
  -- a proofs file of an earlier run in this folder is not left as if it were this run's
  removeIfThere (out / "proofs" / "Proofs.lean")
  let known : Std.HashSet String := match cache with
    | some c => (jStrs c "kernel").foldl (·.insert ·) {}
    | none => {}
  let knownFailed : Std.HashSet String := match cache with
    | some c => (jStrs c "kernel_failed").foldl (·.insert ·) {}
    | none => {}
  let root? ← toolRoot
  let envKey ← match root? with
    | some r => leanEnvKey engine r
    | none => pure ""
  let mut envReused := false
  if let some c := cache then
    if let some e ← leanEnvOf c envKey then
      leanEnvRef.set (some e)
      envReused := true
      logLine "kernel: Lean as resolved for the baseline (same lakefile, manifest and toolchain)"
  let (kr, passed, failed) ← if o.kernel then runKernelWith a items out factConflicts known engine knownFailed
    else pure ({ consistency := buildConsistencyProofs a, note := "turned off with --no-kernel" }, #[], #[])
  let tReport ← logTime "kernel" tKernel (if o.kernel then "" else "turned off")
  -- a revised schema only when the review proposes a change; an old one is removed
  let mut schemaFiles : Array String := #[]
  for onto in a.ctx.ws.ontos do
    let f := out / "schema" / s!"{onto.name}.json"
    match review.revised a.ctx onto with
    | some j =>
      IO.FS.createDirAll (out / "schema")
      writeJsonFile f j
      schemaFiles := schemaFiles.push s!"schema/{onto.name}.json"
      logLine s!"schema review: revised schema of {onto.name} written to {f}"
    | none => if ← f.pathExists then IO.FS.removeFile f
  let mut r : Run := { a := a, items := items, lang := lang, kernel := kr.items,
                       verdictKernel := kr.verdicts, factConflictKernel := kr.factConflicts,
                       minimality := kr.minimality,
                       consistency := kr.consistency,
                       kernelProved := kr.provedCount, kernelRefuted := kr.refutedCount,
                       kernelConsistent := kr.consistentCount, minimalityCount := kr.minimalityCount,
                       kernelNote := kr.note,
                       cwKernel := kr.closedWorld, axiomAudit := kr.axioms,
                       review := review, schemaFiles := schemaFiles,
                       factConflicts := factConflicts }
  let mut reportOut := r.json
  if let some bj := baseJson then
    r := { r with changes := changesAgainst r bj baseEv }
    let elapsed := (← IO.monoMsNow) - t0
    let imp := computeImpact r bj baseEv queriesJson elapsed
    reportOut := r.json.setObjVal! "impact" (impactJson imp)
  let reportText := reportOut.pretty 100 ++ "\n"
  IO.FS.writeFile (out / "report.json") reportText
  let evText := (r.evidenceJson.setObjVal! "ontology_rules" (ontologyRulesJson a.ctx)).pretty 100 ++ "\n"
  IO.FS.writeFile (out / "evidence.json") evText
  let mdHead := r.markdownHead
  let mdChanges := changesMarkdown r.lang r.changes
  let mdText := mdHead ++ mdChanges ++ r.markdownTail
  IO.FS.writeFile (out / "report.md") mdText
  IO.FS.createDirAll (out / "ontologies")
  let mut files : Array (String × String) :=
    #[("report.json", outputPrint reportText.toUTF8), ("evidence.json", outputPrint evText.toUTF8),
      ("report.md", outputPrint mdText.toUTF8)]
  for onto in a.ctx.ws.ontos do
    let md := r.ontologyMarkdown onto.name
    IO.FS.writeFile (out / "ontologies" / s!"{onto.name}.md") md
    files := files.push (s!"ontologies/{onto.name}.md", outputPrint md.toUTF8)
  for f in schemaFiles do
    if let some b ← readBytes? (out / f) then files := files.push (f, outputPrint b)
  if let some b ← readBytes? (out / "proofs" / "Proofs.lean") then
    files := files.push ("proofs/Proofs.lean", outputPrint b)
  if let some cf := o.cert then
    let certJson := buildCertificate r
    writeJsonFile cf certJson
    logLine s!"certificate written to {cf}"
  -- constraint violations are findings about cases, not contradictions: they
  -- leave the exit code alone (1 still means a conflict); see CHANGELOG
  let conflicts := a.count .conflict + (items.filter fun it => it.mapping.isNone && it.status == .conflict).size + r.factConflicts.size
  let done := s!"match {a.count .matched}, difference {a.count .difference}, conflict {a.count .conflict}, unconfirmed {a.count .unconfirmed}, discarded {a.count .discarded}, residual {a.residualCount}, fact_conflicts {r.factConflicts.size}, constraint_violations {r.constraintViolations.size}"
  let rec_ : RunRecord := { key := key, conflicts := conflicts, done := done, impact := ImpactInput.ofRun r,
                            mdChangesAt := mdHead.utf8ByteSize, mdChangesLen := mdChanges.utf8ByteSize,
                            files := files }
  writeJsonFile (out / "cache.json") (cacheJson engine passed failed (← aloneDump engine a.ctx) (some rec_)
    (leanEnvJson envKey (← leanEnvRef.get)))
  let _ ← logTime "report" tReport
  if cache.isSome then
    logReuse (#[s!"kernel proofs ({known.size} known)", "alone pair checks"] ++
        (if envReused then #["Lean environment"] else #[]))
      #["read", "analysis", "items", "kernel proofs not known", "report"]
  logLine s!"done in {(← IO.monoMsNow) - t0} ms: {done}; report in {out}"
  return if conflicts > 0 then 1 else 0

end MetaOntology
