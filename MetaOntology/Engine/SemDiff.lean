import MetaOntology.Engine.Patch

/-!
# Semantic diff of two versions of an ontology

`meta-ontology semdiff <old> <new>` reads both versions, each in its own
notation (they may differ: an OWL file and its LinkML successor), into one rule
model, aligned the way `conversion` aligns a converter's output (same IRI, else
one name key). It answers four questions, each with a proof where the engine
gives one:

- **Rules lost**: a rule of the old version the new one no longer entails
  (a countermodel of the new rules breaks it).
- **Rules added**: a rule of the new version the old one did not entail.
- **Classes that became empty**: a class nothing can belong to under the new
  rules but could under the old (`Entails new (empty C)`).
- **Data and mappings it breaks**: the facts of the old version (and of any
  `--data` file) that contradict the new rules, and with `--workspace`, the
  mappings of that workspace whose verdict a check gives differently once the
  file is replaced.

Rules both versions state word for word are counted as unchanged and not asked
again, so a small edit of a large ontology is quick. The verdict, like a
version number: **breaking** when anything was lost, became empty or broke;
**additive** when rules were only added; **no rule change** otherwise. Each lost
rule comes with a patch, in the new file's notation, that restores it
(`Patch.emitChecked`, read back before it is offered).
-/

namespace MetaOntology

namespace SemDiff

open Lean Conversion

/-- A fact about individuals: data, not a rule. -/
def isFact : Rule → Bool
  | .isA .. | .notA .. | .edge .. | .attr .. | .diffInd .. => true
  | _ => false

/-- A class that became empty, with the rules that make it so. -/
structure Emptied where
  cls : Nat
  row : Row
  deriving Inhabited

/-- A mapping whose verdict the change moves. -/
structure MappingChange where
  source : String
  target : String
  before : String
  after : String
  sentenceBefore : String
  sentenceAfter : String
  level : String
  theorem_ : String
  deriving Inhabited

structure Result where
  old : SideInfo
  new : SideInfo
  renamed : Array (String × String)
  unaligned : Array String
  unchanged : Nat
  /-- lost (side original) and added (side converted) rows, and the undecided ones -/
  rows : Array Row
  emptied : Array Emptied := #[]
  /-- the facts that contradict the new rules (none: they still fit) -/
  dataBroken : Option Row := none
  factsChecked : Nat := 0
  mappings : Array MappingChange := #[]
  mappingsChecked : Nat := 0
  workspaceNote : String := ""
  patches : Array (Rule × Except String (Patch.Snippet × Patch.Check)) := #[]
  kernelNote : String := ""
  kernelProved : Nat := 0
  kernelRefuted : Nat := 0
  audited : Nat := 0
  refusedAxioms : Nat := 0
  oAll : Array Rule := #[]
  cAll : Array Rule := #[]
  deriving Inhabited

def Result.lost (r : Result) : Array Row := r.rows.filter fun x => x.side == "original" && x.status == "lost"
def Result.added (r : Result) : Array Row := r.rows.filter fun x => x.side == "converted" && x.status == "added"
def Result.undecided (r : Result) : Array Row := r.rows.filter (·.status == "undecided")

def Result.verdict (r : Result) : String :=
  if !r.lost.isEmpty || !r.emptied.isEmpty || r.dataBroken.isSome || !r.mappings.isEmpty then "breaking"
  else if !r.added.isEmpty then "additive"
  else "no rule change"

/-- A proved claim as a row: the rules a proof needs, the proof where the prover finds one. -/
def provedRow (side : String) (r : Rule) (c : Claim) (rules : List Rule) : Option Row :=
  let (v, d) := judgeProgressive rules c (affordableDepths rules progressiveDepths)
  match v with
  | .proved =>
    let recs := rules.toArray.map (⟨·, side⟩ : Rule → RuleRec)
    let (prs, pf, dd) := match minimizeWithProver recs c with
      | some (m, pf) => (m.map (·.rule), some pf, witnessDepth)
      | none => match minimizeWithDepth recs c [d] with
        | some (m, d') => (m.map (·.rule), none, d')
        | none => (#[], none, d)
    some { side, rule := r, status := "follows", method := "judge", claim := some c, proofRules := prs,
           proof := pf, depth := dd }
  | _ => none

/-- Run a check on a workspace folder and give its mapping verdicts by `source|target`. -/
def mappingVerdicts (dir : System.FilePath) : IO (Std.HashMap String Json) := do
  let ws ← loadWorkspace dir
  let a ← analyze ws
  let r : Run := { a := a, items := buildItems a, lang := .en }
  return (jArr r.json "mappings").foldl (fun m x =>
    m.insert s!"{(jStr x "source").getD ""}|{(jStr x "target").getD ""}" x) {}

/-- Copy a folder (for the variant of a workspace with one file replaced). -/
def copyDir (src dst : System.FilePath) : IO Unit := do
  if ← dst.pathExists then IO.FS.removeDirAll dst
  let out ← IO.Process.output { cmd := "cp", args := #["-R", src.toString, dst.toString] }
  if out.exitCode != 0 then throw (IO.userError s!"cannot copy {src}: {out.stderr}")

/-- The mappings of `ws` whose verdict moves when the file that equals one
version is replaced by the other. -/
def mappingChanges (wsDir : System.FilePath) (oldF newF : System.FilePath) (work : System.FilePath) :
    IO (Array MappingChange × Nat × String) := do
  let oldB ← IO.FS.readBinFile oldF
  let newB ← IO.FS.readBinFile newF
  let (oldH, newH) := (sha256HexOfBytes oldB, sha256HexOfBytes newB)
  let ws ← loadWorkspace wsDir
  let root : System.FilePath := ws.root
  let some src := ws.sources.find? (fun s => s.sha256 == oldH || s.sha256 == newH)
    | return (#[], 0, s!"no file of {wsDir} equals either version, so no mapping was checked")
  let holdsNew := src.sha256 == newH
  let other := if holdsNew then oldB else newB
  let variant := work / "workspace-variant"
  IO.FS.createDirAll work
  copyDir root variant
  IO.FS.writeBinFile (variant / src.file) other
  let (beforeDir, afterDir) := if holdsNew then (variant, root) else (root, variant)
  let t0 ← IO.monoMsNow
  let before ← mappingVerdicts beforeDir
  let after ← mappingVerdicts afterDir
  logLine s!"semdiff: checked the workspace before and after in {(← IO.monoMsNow) - t0} ms ({src.file} {if holdsNew then "holds the new version" else "holds the old version"})"
  let good (st : String) := st == "match" || st == "difference"
  let mut out : Array MappingChange := #[]
  for (k, b) in before.toArray.qsort (fun x y => x.1 < y.1) do
    let sb := (jStr b "status").getD ""
    if !good sb then continue
    let a := after.getD k .null
    let sa := (jStr a "status").getD "gone"
    let rb := (jStr b "relation").getD ""
    let ra := (jStr a "relation").getD ""
    if sa == sb && ra == rb then continue
    out := out.push { source := (jStr b "source").getD "", target := (jStr b "target").getD "",
                      before := s!"{sb} {rb}", after := if a.isNull then "gone" else s!"{sa} {ra}",
                      sentenceBefore := (jStr b "sentence").getD "", sentenceAfter := (jStr a "sentence").getD "",
                      level := (jStr a "level").getD "", theorem_ := (jStr a "theorem").getD "" }
  let checked := (before.toArray.filter fun (_, b) => good ((jStr b "status").getD "")).size
  return (out, checked, s!"{src.file} replaced by the other version; {checked} proved mappings checked again")

/-- Compare two versions. -/
def run (oldF newF : System.FilePath) (data : Array System.FilePath) (wsDir : Option System.FilePath)
    (work : System.FilePath) (withPatches : Bool := true) : IO (Result × Sig) := do
  let pr ← prepare oldF newF data
  let aux := pr.sig.isAux
  let oTbox := pr.oRules.filter (!isFact ·)
  let cTbox := pr.cRules.filter (!isFact ·)
  let oSet : Std.HashSet Rule := oTbox.foldl (·.insert ·) {}
  let cSet : Std.HashSet Rule := cTbox.foldl (·.insert ·) {}
  let oDiff := oTbox.filter (!cSet.contains ·)
  let cDiff := cTbox.filter (!oSet.contains ·)
  let unchanged := (oTbox.filter cSet.contains).size
  logLine s!"semdiff: {oTbox.size} old rules, {cTbox.size} new rules, {unchanged} unchanged; asking about {oDiff.size} + {cDiff.size}"
  let t0 ← IO.monoMsNow
  let (g1, rowsO) := compareSide pr.sig "original" oDiff oTbox cTbox aux 0
  let (g2, rowsC) := compareSide g1 "converted" cDiff cTbox oTbox aux 100000
  let rows := (rowsO ++ rowsC).filter fun r => r.status != "preserved" && r.status != "follows"
  logLine s!"semdiff: judged {rowsO.size + rowsC.size} rules in {(← IO.monoMsNow) - t0} ms"
  -- classes that became empty
  let t1 ← IO.monoMsNow
  let kbNew := KB.ofRules (cTbox.map (⟨·, "new"⟩))
  let kbOld := KB.ofRules (oTbox.map (⟨·, "old"⟩))
  let mut classes : Std.HashSet Nat := {}
  for t in pr.c.terms do
    let i := pr.alignMap.getD t t
    if !aux i && (g2.term i).kind.isClass then classes := classes.insert i
  let mut emptied : Array Emptied := #[]
  for cl in classes.toArray.qsort (· < ·) do
    if kbNew.isUnsat cl && !kbOld.isUnsat cl then
      if let some row := provedRow "emptied" (.sub cl cl) (.empty cl) cTbox.toList then
        emptied := emptied.push { cls := cl, row := row }
  logLine s!"semdiff: {classes.size} classes of the new version, {emptied.size} became empty ({(← IO.monoMsNow) - t1} ms)"
  -- facts: the old version's and the data files', against the new rules
  let facts := (pr.oRules.filter isFact) ++
    (pr.ws.ontos.extract 2 pr.ws.ontos.size).foldl (fun acc on => acc ++ (on.rules.map (·.rule)).filter isFact) #[]
  let mut dataBroken : Option Row := none
  if !facts.isEmpty then
    let kbF := KB.ofRules ((cTbox ++ facts).map (⟨·, "new"⟩))
    let kbFo := KB.ofRules ((oTbox ++ facts).map (⟨·, "old"⟩))
    if (kbF.incons).isSome && (kbFo.incons).isNone then
      dataBroken := provedRow "data" (.sub 0 0) .incons (cTbox ++ facts).toList
  logLine s!"semdiff: {facts.size} facts checked against the new rules: {if dataBroken.isSome then "they contradict them" else "they fit"}"
  -- mappings of a workspace
  let (mappings, mChecked, wsNote) ← match wsDir with
    | some d => mappingChanges d oldF newF work
    | none => pure (#[], 0, "")
  -- patches that restore each lost rule, in the new file's notation
  let newText ← IO.FS.readFile newF
  let newForm := Patch.formFor ((pr.ws.sources.find? (fun s => s.file.endsWith (newF.fileName.getD ""))).map (·.form) |>.getD "") pr.c.style
  let mut patches := #[]
  if withPatches then
    let mut k := 0
    for row in (rows.filter fun x => x.side == "original" && x.status == "lost").toList.take 20 do
      k := k + 1
      if row.rule.terms.any aux then continue
      let nr := Patch.NRule.ofRule g2 row.rule
      -- name the terms as the new file names them
      let nr := { nr with terms := nr.terms.map fun t =>
        match (pr.alignMap.toArray.find? fun (cId, oId) => (g2.term oId).iri == t.iri && cId != oId) with
        | some (cId, _) => let ct := g2.term cId; { t with iri := ct.iri, name := ct.name }
        | none => t }
      let r ← Patch.emitChecked (work / s!"patch{k}") { form := newForm, text := newText } nr
      patches := patches.push (row.rule, r)
  let info (on : Onto) (file : System.FilePath) : SideInfo :=
    let src := pr.ws.sources.find? (fun s => s.file.endsWith (file.fileName.getD "")) |>.getD default
    { file := file.toString, form := src.form, sha256 := src.sha256, terms := on.terms.size,
      rules := on.rules.size, unread := on.unread }
  return ({ old := info pr.o oldF, new := info pr.c newF, renamed := pr.byName, unaligned := pr.unaligned,
            unchanged, rows, emptied, dataBroken, factsChecked := facts.size, mappings, mappingsChecked := mChecked,
            workspaceNote := wsNote, patches, oAll := oTbox, cAll := cTbox }, g2)

/-- Have the kernel check the proofs and countermodels. -/
def runKernel (res : Result) (outDir : System.FilePath) : IO Result := do
  let extra := res.emptied.map (·.row) ++ res.dataBroken.toArray
  let conv : Conversion.Result := { (default : Conversion.Result) with rows := res.rows ++ extra }
  let conv ← Conversion.runKernel conv outDir res.oAll res.cAll
  let n := res.rows.size
  let rows := conv.rows.extract 0 n
  let more := conv.rows.extract n conv.rows.size
  let emptied := res.emptied.mapIdx fun i e => { e with row := more.getD i e.row }
  let dataBroken := res.dataBroken.map fun d => more.getD emptied.size d
  return { res with rows, emptied, dataBroken, kernelNote := conv.kernelNote, kernelProved := conv.kernelProved,
                    kernelRefuted := conv.kernelRefuted, audited := conv.audited, refusedAxioms := conv.refusedAxioms }

/-! ## Output -/

def Result.summary (r : Result) : String :=
  let parts := [(r.lost.size, "rule lost", "rules lost"), (r.emptied.size, "class became empty", "classes became empty"),
    (if r.dataBroken.isSome then 1 else 0, "data contradiction", "data contradictions"),
    (r.mappings.size, "mapping broken", "mappings broken"), (r.added.size, "rule added", "rules added"),
    (r.undecided.size, "rule undecided", "rules undecided")]
  let shown := parts.filter (·.1 > 0) |>.map fun (n, one, many) => s!"{n} {if n == 1 then one else many}"
  let body := if shown.isEmpty then "no rule changed" else ", ".intercalate shown
  s!"{body}; {r.unchanged} unchanged"

def Result.toJson (r : Result) (g : Sig) : Json :=
  let aux := g.isAux
  let defs := r.oAll ++ r.cAll
  let text (x : Rule) := ruleSentence g defs aux x
  let rowJ (x : Row) : Json := Json.mkObj ([
    ("text", Json.str (text x.rule)), ("kind", Json.str (ruleKind x.rule)), ("level", Json.str (level x)),
    ("rule", x.rule.toJson)] ++ (if x.theoremName.isEmpty then [] else [("theorem", Json.str x.theoremName)]))
  let patchJ (x : Rule) : Json :=
    match r.patches.find? (·.1 == x) with
    | some (_, .ok (s, c)) => Json.mkObj [("form", Json.str s.form), ("text", Json.str s.text), ("how", Json.str s.how),
        ("read_back", Json.str (if c.ok then "exactly this rule" else c.why))]
    | some (_, .error e) => Json.mkObj [("none", Json.str e)]
    | none => Json.null
  let side (s : SideInfo) : Json := Json.mkObj [
    ("file", Json.str s.file), ("notation", Json.str s.form), ("sha256", Json.str s.sha256),
    ("terms", Lean.toJson s.terms), ("rules", Lean.toJson s.rules), ("unread_count", Lean.toJson s.unread.size),
    ("unread", Json.arr (s.unread.map Json.str))]
  Json.mkObj [
    ("verdict", Json.str r.verdict), ("summary", Json.str r.summary),
    ("old", side r.old), ("new", side r.new),
    ("renamed", Json.arr (r.renamed.map fun (a, b) => Json.arr #[Json.str b, Json.str a])),
    ("new_terms_without_old", Json.arr (r.unaligned.map Json.str)),
    ("unchanged_rules", Lean.toJson r.unchanged),
    ("lost", Json.arr (r.lost.map fun x => (rowJ x).setObjVal! "restore" (patchJ x.rule))),
    ("added", Json.arr (r.added.map rowJ)),
    ("undecided", Json.arr (r.undecided.map fun x => (rowJ x).setObjVal! "side" (Json.str (if x.side == "original" then "old" else "new")))),
    ("emptied", Json.arr (r.emptied.map fun e => Json.mkObj ([
      ("class", Json.str (g.term e.cls).name), ("iri", Json.str (g.term e.cls).iri),
      ("text", Json.str s!"Nothing can be a {(g.term e.cls).name} any more."), ("level", Json.str (level e.row)),
      ("because", Json.arr (e.row.proofRules.map (Json.str ∘ text)))] ++
      (if e.row.theoremName.isEmpty then [] else [("theorem", Json.str e.row.theoremName)])))),
    ("facts_checked", Lean.toJson r.factsChecked),
    ("data_broken", match r.dataBroken with
      | some d => Json.mkObj ([("text", Json.str "The facts contradict the new rules."), ("level", Json.str (level d)),
          ("because", Json.arr (d.proofRules.map (Json.str ∘ text)))] ++
          (if d.theoremName.isEmpty then [] else [("theorem", Json.str d.theoremName)]))
      | none => Json.null),
    ("mappings_checked", Lean.toJson r.mappingsChecked), ("workspace", Json.str r.workspaceNote),
    ("mappings_broken", Json.arr (r.mappings.map fun m => Json.mkObj [
      ("source", Json.str m.source), ("target", Json.str m.target), ("before", Json.str m.before),
      ("after", Json.str m.after), ("was", Json.str m.sentenceBefore), ("now", Json.str m.sentenceAfter),
      ("level", Json.str m.level), ("theorem", Json.str m.theorem_)])),
    ("kernel", Json.mkObj [
      ("proofs", Lean.toJson r.kernelProved), ("countermodels", Lean.toJson r.kernelRefuted),
      ("axiom_audit_read", Lean.toJson r.audited), ("axiom_audit_refused", Lean.toJson r.refusedAxioms),
      ("note", Json.str r.kernelNote)])]

/-- At most `n` lines, then how many more. -/
def capped (n : Nat) (xs : Array String) : Array String :=
  if xs.size ≤ n then xs else (xs.extract 0 n).push s!"- … and {xs.size - n} more (see the JSON report)"

/-- A short Markdown report: the verdict first, then only what changed. -/
def Result.markdown (r : Result) (g : Sig) (title : String := "") : String := Id.run do
  let aux := g.isAux
  let defs := r.oAll ++ r.cAll
  let text (x : Rule) := ruleSentence g defs aux x
  let how (x : Row) : String :=
    if x.kernel then (if x.status == "lost" || x.status == "added" then "countermodel checked by the Lean kernel" else "proof checked by the Lean kernel")
    else if x.method == "judge" then "decided by the judge" else x.method
  let badge := match r.verdict with | "breaking" => "🔴 breaking" | "additive" => "🟡 additive" | _ => "🟢 no rule change"
  let name := if title.isEmpty then s!"`{r.old.file}` → `{r.new.file}`" else s!"`{title}`"
  let mut out := s!"#### {name}: **{badge}**\n\n{r.summary}.\n"
  if !r.lost.isEmpty then
    out := out ++ "\n**Lost** — the new version no longer says:\n"
    let ls := r.lost.map fun x =>
      let p := match r.patches.find? (·.1 == x.rule) with
        | some (_, .ok (s, c)) => if c.ok then s!" · restore ({s.form}, {s.how}):\n  ```\n{String.intercalate "\n" ((s.text.trimAscii.toString.splitOn "\n").map ("  " ++ ·))}\n  ```" else ""
        | _ => ""
      s!"- {text x.rule} _({how x})_{p}"
    out := out ++ "\n".intercalate (capped 10 ls).toList ++ "\n"
  if !r.emptied.isEmpty then
    out := out ++ "\n**Became empty**:\n" ++ "\n".intercalate (capped 10 (r.emptied.map fun e =>
      s!"- Nothing can be a {(g.term e.cls).name} any more _({how e.row})_")).toList ++ "\n"
  if let some d := r.dataBroken then
    let facts := (d.proofRules.filter isFact).map text
    out := out ++ s!"\n**Data** — these facts contradict the new rules _({how d})_: {" ".intercalate facts.toList}\n"
  if !r.mappings.isEmpty then
    out := out ++ "\n**Mappings broken**:\n" ++ "\n".intercalate (capped 10 (r.mappings.map fun m =>
      s!"- {m.sentenceBefore} — was {m.before.trimAscii}, now {m.after.trimAscii}")).toList ++ "\n"
  if !r.added.isEmpty then
    out := out ++ "\n**Added**:\n" ++ "\n".intercalate (capped 10 (r.added.map fun x => s!"- {text x.rule}")).toList ++ "\n"
  if !r.undecided.isEmpty then
    out := out ++ s!"\n{r.undecided.size} changed rules the judge could not decide are listed in the JSON report.\n"
  return out

end SemDiff

end MetaOntology
