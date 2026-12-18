import MetaOntology.Engine.Incremental

/-!
# What a check keeps for the next one

Every `check` writes `cache.json` next to its report. `check --baseline <dir>
--incremental` reads the baseline's and reuses a result only under a key that
is the SHA-256 of everything the result was computed from plus the engine's
source hash (`engineHash`): never a file name or a time, so a result whose
inputs changed is never used.

* **The whole run** (`runKey`): the workspace as read, without the SHA-256 of
  its files (`Workspace.digestText`), the mappings the baseline kept (they
  order the candidates), the language, whether the kernel runs and whether it
  can. An edit that changes no rule, mapping, decision or case (a comment, a
  blank line) changes only the file hashes, so the report of the baseline is
  the report: its `sources` are replaced, its `changes` are empty and its
  `impact` is computed again from the kept input (`ImpactInput`).
* **Kernel proofs** (`kernelUnitKey`): one key per theorem (or closed-world
  source), so the theorems of a group whose ontologies, mappings, decisions and
  cases did not change are not checked again.
* **Pair checks of one ontology alone** (`aloneKey`): which two of its classes
  it makes disjoint depends on its rules alone, so they are kept under the
  SHA-256 of its rules and stay valid when only mappings change.

The class closures of one ontology alone are not kept: they cost 64 ms of the
98 s joint Conference check, and their order of iteration depends on how the
map was built, which a copy read back would not keep.
-/

namespace MetaOntology

open Lean (Json)

/-! ## The workspace as read -/

private def rl {α : Type} [Repr α] (tag : String) (xs : Array α) : String :=
  String.join (xs.toList.map fun x => tag ++ " " ++ reprStr x ++ "\n")

private def sortedBy {α : Type} (xs : Array (String × α)) : Array (String × α) :=
  xs.qsort (fun a b => a.1 < b.1)

/-- Everything the symbol table holds, as text. Every field is named, so a new
field is a build error here until the digest covers it. -/
def Sig.digestText (g : Sig) : String :=
  let ⟨ids, terms, inds, indNames, spellings, labelKeys, synonymKeys⟩ := g
  String.join [
    rl "id" (sortedBy ids.toArray), rl "term" terms, rl "ind" (sortedBy inds.toArray), rl "indName" indNames,
    rl "spelling" (sortedBy spellings.toArray),
    rl "labelKeys" (labelKeys.toArray.qsort (fun a b => a.1 < b.1)),
    rl "synonymKeys" (synonymKeys.toArray.qsort (fun a b => a.1 < b.1))]

def CwInput.digestText (x : CwInput) : String :=
  let ⟨label, graph, shapes, shapeSrc, shapeFile, nodeFile, nodeName⟩ := x
  let byVal (m : Std.HashMap CW.Val String) : Array (String × String) :=
    sortedBy (m.toArray.map fun (k, v) => (reprStr k, v))
  String.join [rl "cwLabel" #[label], rl "cwFact" graph, rl "cwShape" shapes, rl "cwShapeSrc" shapeSrc,
    rl "cwShapeFile" shapeFile, rl "cwNodeFile" (byVal nodeFile), rl "cwNodeName" (byVal nodeName)]

def Onto.digestText (o : Onto) : String :=
  let ⟨name, style, isLayer, files, terms, rules, unread, unreadFiles, decls, cases, punned, title, version,
       held, heldTotal, heldSkipped, shadow, shadowTotal, shadowSkipped, accepted,
       observedRdf, graphAttrs, graphKeys, queryIssue, facts, retired, indLabels,
       schemaJson, constraintRules, closedWorld, imports⟩ := o
  String.join [
    rl "onto" #[name, style], rl "layer" #[isLayer], rl "file" files, rl "terms" terms, rl "rule" rules,
    rl "unread" unread, rl "unreadFile" unreadFiles, rl "decl" decls, rl "case" cases, rl "punned" punned,
    rl "title" #[title, version], rl "held" held, rl "heldTotal" #[heldTotal], rl "heldSkipped" heldSkipped,
    rl "shadow" shadow, rl "shadowTotal" #[shadowTotal], rl "shadowSkipped" shadowSkipped,
    rl "rdf" observedRdf, rl "attrs" graphAttrs, rl "keys" graphKeys, rl "queryIssue" #[queryIssue],
    rl "accepted" accepted, rl "fact" facts, rl "retired" #[retired], rl "indLabel" indLabels,
    rl "schema" #[schemaJson.compress], rl "constraint" constraintRules,
    String.join (closedWorld.toList.map CwInput.digestText), rl "import" imports]

/-- The working folder as read, without the SHA-256 of its files: what every
step after reading depends on. Two folders that differ only in comments or
blank lines read the same. -/
def Workspace.digestText (ws : Workspace) : String :=
  let ⟨root, sig, ontos, proposals, decisions, humanCases, rejectedAiDecisions, warnings, external, limits,
       _sources⟩ := ws
  String.join [
    rl "root" #[root], sig.digestText, String.join (ontos.toList.map Onto.digestText),
    rl "proposal" proposals, rl "decision" decisions, rl "humanCase" humanCases,
    rl "rejected" rejectedAiDecisions, rl "warning" warnings, rl "external" external, rl "limits" #[limits]]

/-- The key of a whole run (see the module note). -/
def runKey (engine : String) (ws : Workspace) (prior : Std.HashSet String) (lang : Lang)
    (kernel toolFound : Bool) : String :=
  sha256Hex (String.join [
    "run\n", engine, "\nlang ", lang.code, "\nkernel ", toString kernel, "\ntool ", toString toolFound, "\n",
    rl "prior" (prior.toArray.qsort (· < ·)), ws.digestText])

/-! ## Pair checks of one ontology alone -/

/-- The key of the pair checks of one ontology alone: its rules (term ids
included, so a renumbered ontology gets another key). -/
def aloneKey (engine : String) (o : Onto) : String :=
  sha256Hex (String.join ["alone\n", engine, "\n", rl "onto" #[o.name], rl "rule" o.rules])

/-- The pair checks a cache holds for the ontologies of `c` whose key it
holds. A pair counts only when its first class still belongs to that
ontology, so the check is made in the same rules it was made in. -/
def aloneSeedOf (engine : String) (stored : Json) (c : Ctx) : Array (Nat × Nat × Bool) := Id.run do
  let mut out : Array (Nat × Nat × Bool) := #[]
  for o in c.ws.ontos do
    let e := stored.getObjValD (aloneKey engine o)
    if e matches .null then continue
    for (tag, b) in [("t", true), ("f", false)] do
      let ns := (jArr e tag).filterMap fun x => (x.getNat?).toOption
      for i in [0:ns.size / 2] do
        let cl := ns[2 * i]!
        let d := ns[2 * i + 1]!
        if (c.term cl).onto == o.name then out := out.push (cl, d, b)
  return out

/-- The pair checks of the run, by the key of the ontology they were made in. -/
def aloneDump (engine : String) (c : Ctx) : IO Json := do
  let some shards := c.aloneDisjMemo | return Json.mkObj []
  let mut per : Std.HashMap String (Array Nat × Array Nat) := {}
  for ref in shards do
    for ((cl, d), b) in (← ref.get).toList do
      let o := (c.term cl).onto
      let (t, f) := per.getD o (#[], #[])
      per := per.insert o (if b then (t.push cl |>.push d, f) else (t, f.push cl |>.push d))
  let mut kvs : Array (String × Json) := #[]
  for o in c.ws.ontos do
    let some (t, f) := per.get? o.name | continue
    -- pairs in a fixed order, so the same run writes the same file
    let sortPairs (xs : Array Nat) : Array Nat :=
      let ps := (Array.range (xs.size / 2)).map fun i => (xs[2 * i]!, xs[2 * i + 1]!)
      (ps.qsort (fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 < b.2))).foldl (fun acc (x, y) => acc.push x |>.push y) #[]
    kvs := kvs.push (aloneKey engine o, Json.mkObj [
      ("t", Json.arr ((sortPairs t).map fun n => Json.num (Lean.JsonNumber.fromNat n))),
      ("f", Json.arr ((sortPairs f).map fun n => Json.num (Lean.JsonNumber.fromNat n)))])
  return Json.mkObj kvs.toList

/-! ## The cache file -/

/-- The fingerprint of an output file the cache relies on: its length and a
64-bit hash of its bytes (`ByteArray.hash`, run in C). It tells an output
edited after the run from the one written; the keys of what is reused are
SHA-256. -/
def outputPrint (b : ByteArray) : String :=
  s!"{b.size}:{String.ofList (Nat.toDigits 16 (hash b).toNat)}"

/-- What a run keeps to be reused whole. -/
structure RunRecord where
  key : String
  /-- the exit code's conflict count and the counts of the last log line -/
  conflicts : Nat
  done : String
  impact : ImpactInput
  /-- byte offset and length of the changes section in `report.md` -/
  mdChangesAt : Nat
  mdChangesLen : Nat
  /-- output files under the output folder with their fingerprint (`outputPrint`) -/
  files : Array (String × String)

def RunRecord.toJson (x : RunRecord) : Json := Json.mkObj [
  ("key", Json.str x.key), ("conflicts", Json.num x.conflicts), ("done", Json.str x.done),
  ("impact", x.impact.toJson), ("md_changes", Json.arr #[Json.num x.mdChangesAt, Json.num x.mdChangesLen]),
  ("files", Json.arr (x.files.map fun (f, h) => Json.arr #[Json.str f, Json.str h]))]

def RunRecord.ofJson? (j : Json) : Option RunRecord := do
  let key ← (jStr j "key")
  let conflicts ← (j.getObjValAs? Nat "conflicts").toOption
  let md := jArr j "md_changes"
  let at_ ← (md[0]?.bind fun x => x.getNat?.toOption)
  let len ← (md[1]?.bind fun x => x.getNat?.toOption)
  let files := (jArr j "files").filterMap fun x => match x with
    | .arr #[.str f, .str h] => some (f, h)
    | _ => none
  return { key := key, conflicts := conflicts, done := (jStr j "done").getD "",
           impact := ImpactInput.ofJson (j.getObjValD "impact"), mdChangesAt := at_, mdChangesLen := len,
           files := files }

/-- A baseline's `cache.json`, when it was written by this engine. -/
def readCache (baseDir : System.FilePath) (engine : String) : IO (Option Json) := do
  match ← (readJsonFile (baseDir / "cache.json")).toBaseIO with
  | .ok (.ok j) =>
    if jStr j "engine" == some engine then return some j
    logLine s!"baseline cache {baseDir / "cache.json"} was written by another engine; nothing is reused"
    return none
  | _ => return none

/-- The key of the Lean a run resolved: the tool folder and the files `lake env`
reads there. -/
def leanEnvKey (engine : String) (root : System.FilePath) : IO String := do
  let mut s := s!"leanenv\n{engine}\n{root}\n"
  for f in ["lakefile.toml", "lakefile.lean", "lake-manifest.json", "lean-toolchain"] do
    let t ← try IO.FS.readFile (root / f) catch _ => pure ""
    s := s ++ s!"{f} {t.length}\n{t}\n"
  return sha256Hex s

def leanEnvJson (key : String) : Option LeanEnv → Json
  | some e => Json.mkObj [("key", Json.str key), ("lean", Json.str e.lean),
      ("lean_path", Json.str e.leanPath), ("sysroot", Json.str e.sysroot)]
  | none => Json.null

/-- The Lean the baseline resolved, when its key is `key` and the binary is still there. -/
def leanEnvOf (cache : Json) (key : String) : IO (Option LeanEnv) := do
  let j := cache.getObjValD "lean_env"
  if jStr j "key" != some key then return none
  let some l := jStr j "lean" | return none
  if !(← (l : System.FilePath).pathExists) then return none
  return some { lean := l, leanPath := (jStr j "lean_path").getD "", sysroot := (jStr j "sysroot").getD "" }

def cacheJson (engine : String) (kernel kernelFailed : Array String) (alone : Json) (run : Option RunRecord)
    (leanEnv : Json := Json.null) : Json :=
  Json.mkObj [("format", Json.num 1), ("engine", Json.str engine), ("lean_env", leanEnv),
    ("kernel", jsonStrs (kernel.qsort (· < ·))), ("kernel_failed", jsonStrs (kernelFailed.qsort (· < ·))),
    ("alone", alone),
    ("run", match run with | some r => r.toJson | none => Json.null)]

end MetaOntology
