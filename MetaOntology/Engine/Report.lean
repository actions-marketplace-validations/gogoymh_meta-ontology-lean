import MetaOntology.Engine.Schema
import MetaOntology.Engine.Facts
import MetaOntology.Engine.ClosedWorldProofs
import MetaOntology.Logic.Memo
import MetaOntology.Logic.Sha256
import MetaOntology.Logic.Preserve
import MetaOntology.Logic.ProofJson

/-!
# Reports: JSON for programs, Markdown for people, kernel proofs

Every sentence comes from `Ctx.ruleText`, `Ctx.claimText` or `Ctx.relText`.
-/

namespace MetaOntology

open Lean (Json)

def toolVersion := "0.2.0"

structure ConsistencyComponent where
  /-- Component index (0-based) within the target ontology or merge -/
  index : Nat
  /-- Deduplicated rules in this connected component -/
  rules : Array Rule
  /-- Distinct concept term IDs in this component -/
  concepts : Array Nat
  /-- Finite witness model if found and accepted by `FinModel.checkAll` -/
  model : Option FinModel := none
  /-- Lean theorem name in `Proofs.lean` when scheduled for kernel verification -/
  leanName : String := ""
  /-- Whether `lake env lean` verified this component's `witness_consistent` theorem -/
  kernelVerified : Bool := false
  /-- Detected infinite-model-only rule pattern when no finite model exists -/
  infiniteModelPattern : Option InfiniteModelPattern := none
  deriving Inhabited

structure ConsistencyProof where
  /-- Ontology name or `"merged"` -/
  target : String
  /-- `"ontology"`, `"layer"`, or `"merged"` -/
  kind : String
  /-- `"connected_components"` when split into multiple components, `"full"` otherwise -/
  scope : String
  /-- Total rules in this target -/
  ruleCount : Nat
  components : Array ConsistencyComponent := #[]
  deriving Inhabited

/-! ## Axiom audit

Lean ends with status 0 on a file whose theorem uses `sorry`, or rests on an
axiom someone declared: both only warn. So a clean exit alone does not make a
kernel proof. Every generated theorem gets a `#print axioms` line, and a
theorem counts as kernel-proved only when Lean prints for it nothing beyond
its three standard axioms. -/

/-- Lean's three standard axioms: a kernel proof may rest on these and nothing else. -/
def standardAxioms : List String := ["propext", "Classical.choice", "Quot.sound"]

/-- What the axiom audit of one `Proofs.lean` found. -/
structure AxiomAudit where
  /-- theorems whose axioms Lean printed and the audit read -/
  audited : Nat := 0
  /-- theorems refused, with the axioms beyond the standard ones (or
  `(not printed)` when Lean printed nothing for them) -/
  refused : Array (String × Array String) := #[]
  deriving Inhabited, Repr

/-- The theorems declared at the start of a line of generated source. -/
def declaredTheorems (src : String) : Array String :=
  (src.splitOn "\n").toArray.filterMap fun l =>
    if l.startsWith "theorem " then
      match ((l.drop 8).toString.splitOn " ")[0]? with
      | some n => if n.isEmpty then none else some n
      | none => none
    else none

/-- Read Lean's `#print axioms` lines: theorem name and the axioms it rests on. -/
def parseAxioms (out : String) : Std.HashMap String (Array String) := Id.run do
  let mut m : Std.HashMap String (Array String) := {}
  for l in out.splitOn "\n" do
    let parts := l.splitOn "' depends on axioms: ["
    if parts.length == 2 then
      let nm := ((parts[0]!.splitOn "'").getLast?.getD "")
      let axs := ((parts[1]!.splitOn "]")[0]!.splitOn ",").map (·.trimAscii.toString) |>.filter (· != "")
      m := m.insert nm axs.toArray
    else
      let q := l.splitOn "' does not depend on any axioms"
      if q.length == 2 then
        m := m.insert ((q[0]!.splitOn "'").getLast?.getD "") #[]
  return m

/-- `src` with one `#print axioms` line per theorem it declares. -/
def withAxiomPrints (src : String) : String :=
  let names := declaredTheorems src
  if names.isEmpty then src
  else src ++ "/-! Axiom audit: each theorem must rest on propext, Classical.choice and Quot.sound only. -/\n" ++
    String.join (names.toList.map fun n => s!"#print axioms {n}\n")

/-- The audit of Lean's output for the theorems of `src`: which may be called
kernel-proved, and what was refused. -/
def auditAxioms (src out : String) : Std.HashSet String × AxiomAudit := Id.run do
  let m := parseAxioms out
  let mut ok : Std.HashSet String := {}
  let mut refused : Array (String × Array String) := #[]
  let mut audited := 0
  for n in declaredTheorems src do
    match m.get? n with
    | some axs =>
      audited := audited + 1
      let extra := axs.filter (!standardAxioms.contains ·)
      if extra.isEmpty then ok := ok.insert n else refused := refused.push (n, extra)
    | none => refused := refused.push (n, #["(not printed)"])
  return (ok, { audited := audited, refused := refused })

/-- Where Lean runs from: the `lean` binary and the search path `lake env`
gives it. Resolved once per process from `lake env printenv` (or taken from the
baseline's cache when the tool folder's lakefile, manifest and toolchain did
not change), then `lean` runs on its own, which is what `lake env lean` does. -/
structure LeanEnv where
  lean : String
  leanPath : String
  sysroot : String
  deriving Inhabited, BEq

initialize leanEnvRef : IO.Ref (Option LeanEnv) ← IO.mkRef none

/-- `LEAN`, `LEAN_PATH` and `LEAN_SYSROOT` of `lake env printenv` in the tool
folder; none when lake is missing or one of them is not set. -/
def resolveLeanEnv (root : System.FilePath) : IO (Option LeanEnv) := do
  let out ← (IO.Process.output { cmd := "lake", args := #["env", "printenv"], cwd := some root }).toBaseIO
  match out with
  | .ok o =>
    if o.exitCode != 0 then return none
    let get (n : String) : Option String :=
      ((o.stdout.splitOn "\n").find? (·.startsWith s!"{n}=")).map fun l => (l.drop (n.length + 1)).toString
    match get "LEAN", get "LEAN_PATH", get "LEAN_SYSROOT" with
    | some l, some p, some r =>
      if ← (l : System.FilePath).pathExists then return some { lean := l, leanPath := p, sysroot := r }
      return none
    | _, _, _ => return none
  | .error _ => return none

/-- Write `src` (with its axiom prints) to `file` and have Lean check it from
the tool folder `root`. `.ok` holds the theorems that passed the kernel and
the axiom audit; `.error` says why Lean gave no result, with Lean's output
when Lean ran and failed. -/
def checkWithLeanOut (root file : System.FilePath) (src : String) :
    IO (Except (String × String) (Std.HashSet String × AxiomAudit)) := do
  let full := withAxiomPrints src
  IO.FS.writeFile file full
  let absFile ← IO.FS.realPath file
  let env ← match ← leanEnvRef.get with
    | some e => pure (some e)
    | none =>
      let e ← resolveLeanEnv root
      if e.isSome then leanEnvRef.set e
      pure e
  let cfg : IO.Process.SpawnArgs := match env with
    | some e =>
      { cmd := e.lean, args := #[absFile.toString], cwd := some root,
        env := #[("LEAN_PATH", some e.leanPath), ("LEAN_SYSROOT", some e.sysroot)] : IO.Process.SpawnArgs }
    | none => { cmd := "lake", args := #["env", "lean", absFile.toString], cwd := some root }
  let out ← (IO.Process.output cfg).toBaseIO
  match out with
  | .ok o =>
    if o.exitCode == 0 then
      let (ok, audit) := auditAxioms full (o.stdout ++ o.stderr)
      for (n, axs) in audit.refused do
        logLine s!"kernel: axiom audit refused {n}: {", ".intercalate axs.toList}"
      return .ok (ok, audit)
    else
      logLine s!"kernel: lean failed ({o.exitCode}): {takeS (o.stdout ++ o.stderr) 400}"
      return .error ("lean failed", o.stdout ++ o.stderr)
  | .error e =>
    logLine s!"kernel: could not run lean: {e}"
    return .error ("lean not available", "")

def checkWithLean (root file : System.FilePath) (src : String) :
    IO (Except String (Std.HashSet String × AxiomAudit)) := do
  return (← checkWithLeanOut root file src).mapError (·.1)

/-- The lines Lean reported an error on (`file:line:col: error`). -/
def leanErrorLines (out : String) : Array Nat :=
  (out.splitOn "\n").toArray.filterMap fun l =>
    match l.splitOn ": error" with
    | pre :: _ :: _ =>
      let parts := pre.splitOn ":"
      if parts.length ≥ 3 then parts[parts.length - 2]!.toNat? else none
    | _ => none

structure KernelResult where
  /-- item ids whose primary verdict (`verdicts[0]`) the Lean kernel checked -/
  items : Std.HashSet String := {}
  /-- `(itemId, verdictIdx) -> Lean theorem name` for every kernel-checked verdict -/
  verdicts : Std.HashMap (String × Nat) String := {}
  /-- fact conflict ids whose `fact_conflict_<id>` theorem the Lean kernel checked -/
  factConflicts : Std.HashSet String := {}
  /-- item ids whose `item_<id>_minimal` theorem the Lean kernel checked -/
  minimality : Std.HashSet String := {}
  /-- consistency proofs per conflict-free ontology and merged KB -/
  consistency : Array ConsistencyProof := #[]
  provedCount : Nat := 0
  refutedCount : Nat := 0
  consistentCount : Nat := 0
  minimalityCount : Nat := 0
  note : String := ""
  /-- closed-world theorems (`CwSource.theorems`) the kernel checked and the audit passed -/
  closedWorld : Std.HashSet String := {}
  axioms : AxiomAudit := {}
  deriving Inhabited

structure Run where
  a : Analysis
  items : Array Item
  lang : Lang
  /-- item ids whose primary verdict the Lean kernel checked -/
  kernel : Std.HashSet String := {}
  /-- `(itemId, verdictIdx) -> Lean theorem name` for kernel-checked proved/refuted verdicts -/
  verdictKernel : Std.HashMap (String × Nat) String := {}
  /-- fact conflict ids whose `fact_conflict_<id>` theorem the Lean kernel checked -/
  factConflictKernel : Std.HashSet String := {}
  /-- item ids whose `item_<id>_minimal` theorem the Lean kernel checked -/
  minimality : Std.HashSet String := {}
  /-- consistency proofs per conflict-free ontology and merged KB -/
  consistency : Array ConsistencyProof := #[]
  kernelProved : Nat := 0
  kernelRefuted : Nat := 0
  kernelConsistent : Nat := 0
  minimalityCount : Nat := 0
  kernelNote : String := ""
  /-- changes against a baseline -/
  changes : Array Json := #[]
  review : SchemaReview := {}
  /-- revised schemas written, as paths under the output folder -/
  schemaFiles : Array String := #[]
  /-- cross-source instance fact conflicts -/
  factConflicts : Array FactConflict := detectFactConflicts a
  /-- the closed-world sources, checked (`CW.violations`, `CW.locate`) -/
  closedWorld : Array CwSource := closedWorldSources a.ctx.ws.ontos
  /-- cases that break a constraint, checked in closed world -/
  constraintViolations : Array ConstraintViolation := sourceViolations closedWorld
  /-- closed-world theorems the kernel checked and the axiom audit passed -/
  cwKernel : Std.HashSet String := {}
  axiomAudit : AxiomAudit := {}
  deriving Inhabited

def Analysis.count (a : Analysis) (s : Status) : Nat := (a.decisions.filter (·.status == s)).size
def Analysis.residualCount (a : Analysis) : Nat := (a.decisions.filter (·.residual)).size
def Analysis.considered (a : Analysis) : Nat := (a.decisions.filter (·.status != .discarded)).size

def pct (n d : Nat) : String := if d == 0 then "0.0%" else
  let x := (n * 1000 + d / 2) / d
  s!"{x / 10}.{x % 10}%"

/-- Theorem name for a mapping row. -/
def Decision.theorem_ (d : Decision) : String :=
  match d.status with
  | .matched => "MetaOntology.question_transfer"
  | .difference => "MetaOntology.question_transfer"
  | .conflict | .discarded => if d.findings.isEmpty then "" else theoremProved
  | .unconfirmed => ""

def Decision.scope (d : Decision) : String :=
  if d.findings.any Finding.usesCwa then scopeCwa
  else if d.cand.dataRel.isSome || d.findings.any (·.kind == .data) then "this data"
  else "all cases"

def Run.itemLevel (r : Run) (it : Item) : String :=
  match it.verdicts[0]?.map (·.verdict) with
  | some "proved" | some "refuted" =>
    if r.kernel.contains it.id then "kernel proof" else "execution check"
  | _ => "execution check"

/-! ## Kernel proofs -/

def Item.leanName (it : Item) : String := s!"item_{it.id}"

def Item.minimalLeanName (it : Item) : String := s!"{it.leanName}_minimal"

def Item.verdictLeanName (it : Item) (idx : Nat) : String :=
  if idx == 0 then it.leanName else s!"{it.leanName}_refuted_{idx}"

def ruleInds : Rule → List Nat
  | .isA i _ | .notA i _ | .attr _ i _ | .hasVal _ _ i | .hasValRev _ _ i => [i]
  | .edge _ i j | .diffInd i j => [i, j]
  | .oneOf _ is => is
  | _ => []

def sanitizeIdent (s : String) : String := Id.run do
  let mut out := ""
  for ch in s.toList do
    if ch.isAlphanum && ch.toNat < 128 then out := out.push ch
    else out := out.push '_'
  if out.isEmpty then out := "x"
  if (out.toList.headD 'a').isDigit then out := "n_" ++ out
  return out

/-- Partition a rule array into connected components by shared concepts and
individuals, deduplicating rules within each component. -/
def splitRuleComponents (rules0 : Array Rule) : Array (Array Rule × Array Nat) := Id.run do
  let mut seen : Std.HashSet Rule := {}
  let mut rules : Array Rule := #[]
  for r in rules0 do
    if !seen.contains r then
      seen := seen.insert r
      rules := rules.push r
  if rules.isEmpty then return #[(#[], #[])]
  let n := rules.size
  let mut parent : Array Nat := Array.range n
  let findRoot (p : Array Nat) (x0 : Nat) : Nat := Id.run do
    let mut cur := x0
    for _ in [0:n] do
      let next := p.getD cur cur
      if next == cur then break
      cur := next
    return cur
  let mut owner : Std.HashMap Nat Nat := {}
  for idx in [0:n] do
    let r := rules[idx]!
    let nodes := (ruleTerms r).map (2 * ·) ++ (ruleInds r).map (2 * · + 1)
    for u in nodes do
      match owner.get? u with
      | some first =>
        let ra := findRoot parent idx
        let rb := findRoot parent first
        if ra != rb then
          let lo := min ra rb
          let hi := max ra rb
          parent := parent.set! hi lo
      | none =>
        owner := owner.insert u idx
  let mut order : Array Nat := #[]
  let mut groups : Std.HashMap Nat (Array Rule) := {}
  for idx in [0:n] do
    let root := findRoot parent idx
    if !groups.contains root then order := order.push root
    groups := groups.insert root ((groups.getD root #[]).push rules[idx]!)
  let mut out : Array (Array Rule × Array Nat) := #[]
  for root in order do
    let rs := groups.getD root #[]
    let mut cset : Std.HashSet Nat := {}
    for r in rs do
      for t in ruleTerms r do cset := cset.insert t
    out := out.push (rs, cset.toArray.qsort (· < ·))
  return out

/-- Maximum number of rules inlined into a single kernel model-checking theorem. -/
def maxKernelRules : Nat := 500

/-- Maximum total serialized countermodel characters in a single minimality kernel theorem. -/
def maxMinimalityKernelText : Nat := 6000

/-- Work budget guard for kernel `decide +kernel` model checking. -/
def kernelWorkOk (m : FinModel) (ruleCount : Nat) : Bool :=
  ruleCount ≤ maxKernelRules &&
  m.toLean.length ≤ maxWitnessText &&
  (m.cls.length + m.rel.length + 1) * ruleCount ≤ 50000

/-- Guard for scheduling an item's `minimal_of_check` theorem in `Proofs.lean`. -/
def minimalityKernelOk (it : Item) : Bool :=
  match it.minimality.models? with
  | some ms =>
    ms.length == it.rules.size &&
    ms.foldl (fun acc m => acc + m.toLean.length) 0 ≤ maxMinimalityKernelText &&
    ms.all fun m => kernelWorkOk m it.rules.size
  | none => false

def buildConsistencyFor (target kind prefix_ : String) (rules : Array Rule) : ConsistencyProof := Id.run do
  let raw := splitRuleComponents rules
  let mut comps : Array ConsistencyComponent := #[]
  let emptyModel : FinModel := { cls := [], rel := [], inds := [], units := [] }
  for (rs, cs) in raw do
    let idx := comps.size
    let rsList := rs.toList
    let m? :=
      if emptyModel.checkAll rsList then some emptyModel
      else if rs.size > 200 then none
      else match consistencyModel rsList with
        | some m => some m
        | none => findConsistencyModel rsList
    let infPat? := match m? with
      | some _ => none
      | none => if rs.size > 200 then none else detectInfiniteModelPattern rsList .incons
    let ln := match m? with
      | some m => if kernelWorkOk m rs.size then s!"consistent_{prefix_}_c{idx}" else ""
      | none => ""
    comps := comps.push { index := idx, rules := rs, concepts := cs, model := m?, leanName := ln, infiniteModelPattern := infPat? }
  let scope := if comps.size ≤ 1 then "full" else "connected_components"
  return { target := target, kind := kind, scope := scope, ruleCount := rules.size, components := comps }

/-- Build connected-component consistency proofs for every conflict-free
ontology/layer and the merged KB. -/
def buildConsistencyProofs (a : Analysis) : Array ConsistencyProof := Id.run do
  let c := a.ctx
  let mut out : Array ConsistencyProof := #[]
  let mut usedPrefixes : Std.HashSet String := {}
  let nextPrefix (used : Std.HashSet String) (raw : String) : String × Std.HashSet String :=
    let base := sanitizeIdent raw
    if !used.contains base then (base, used.insert base)
    else Id.run do
      let mut k := 1
      while used.contains s!"{base}_{k}" do k := k + 1
      let p := s!"{base}_{k}"
      return (p, used.insert p)
  for o in c.ws.ontos do
    if c.broken.contains o.name then continue
    let (pref, used') := nextPrefix usedPrefixes o.name
    usedPrefixes := used'
    let kind := if o.isLayer then "layer" else "ontology"
    out := out.push (buildConsistencyFor o.name kind pref (o.rules.map (·.rule)))
  if !c.ws.ontos.isEmpty then
    if out.size == 1 && c.ws.ontos.size == 1 && a.kb.rules.size == c.ws.ontos[0]!.rules.size then
      let (pref, used') := nextPrefix usedPrefixes "merged"
      usedPrefixes := used'
      let prev := out[0]!
      let comps := prev.components.map fun comp =>
        let ln := match comp.model with
          | some m => if kernelWorkOk m comp.rules.size then s!"consistent_{pref}_c{comp.index}" else ""
          | none => ""
        { comp with leanName := ln }
      out := out.push { prev with target := "merged", kind := "merged", components := comps }
    else if a.kb.incons.isNone then
      let (pref, used') := nextPrefix usedPrefixes "merged"
      usedPrefixes := used'
      out := out.push (buildConsistencyFor "merged" "merged" pref (a.kb.rules.map (·.rule)))
  return out

/-- The first lines of every proofs file `kernelSource` writes. -/
def kernelHeader : String := "import MetaOntology\nopen MetaOntology\n\n"

/-- Self-contained pieces of a proofs file after `kernelHeader`: one theorem per
item, minimality, fact-conflict or consistency proof, followed by one unit per
closed-world source (`cwKernelUnits`). Keeping units intact from generation
prevents comment text or multiline filenames from breaking unit isolation. -/
def kernelSourceUnits (items : Array Item) (consistency : Array ConsistencyProof := #[])
    (factConflicts : Array FactConflict := #[]) (closedWorld : Array CwSource := #[]) : Array String := Id.run do
  let mut units : Array String := #[]
  for it in items do
    for idx in [0:it.verdicts.size] do
      let v := it.verdicts[idx]!
      if idx == 0 && v.verdict == "proved" then
        let rs := ", ".intercalate (it.rules.toList.map (·.rule.toLean))
        let proofCall :=
          match it.proof with
          | some pf =>
            s!"checkProof_sound (pf := {pf.toLean}) (by decide +kernel)"
          | none =>
            if it.proofDepth == witnessDepth then
              "proved_sound' (by decide +kernel)"
            else
              s!"proved_sound_with' (d := {it.proofDepth}) (by decide +kernel)"
        units := units.push s!"theorem {it.leanName} : Entails [{rs}] ({it.claim.toLean}) :=\n  {proofCall}\n\n"
        if minimalityKernelOk it then
          if let some ms := it.minimality.models? then
            let msLean := ", ".intercalate (ms.map FinModel.toLean)
            units := units.push s!"theorem {it.minimalLeanName} : ∀ T, (∀ x ∈ T, x ∈ [{rs}]) → (∃ r ∈ [{rs}], r ∉ T) → ¬ Entails T ({it.claim.toLean}) :=\n  minimal_of_check (ms := [{msLean}]) (by decide +kernel)\n\n"
      else if v.verdict == "refuted" then
        if let some m := v.model then
          let rArr := if idx == 0 && v.rules.isEmpty then it.rules.map (·.rule) else v.rules
          if kernelWorkOk m rArr.size then
            let rs := ", ".intercalate (rArr.toList.map Rule.toLean)
            let ms := m.toLean
            let nm := it.verdictLeanName idx
            units := units.push s!"theorem {nm} : Sat {ms}.toModel [{rs}] ∧ ¬ (({it.claim.toLean} : Claim).holds {ms}.toModel) :=\n  refuted_sound' (by decide +kernel)\n\n"
  for fc in factConflicts do
    if !fc.rules.isEmpty then
      let rs := ", ".intercalate (fc.rules.toList.map (·.rule.toLean))
      let proofCall :=
        match fc.proof with
        | some pf =>
          s!"checkProof_sound (pf := {pf.toLean}) (by decide +kernel)"
        | none =>
          if fc.proofDepth == witnessDepth then
            "proved_sound' (by decide +kernel)"
          else
            s!"proved_sound_with' (d := {fc.proofDepth}) (by decide +kernel)"
      units := units.push s!"theorem {fc.leanName} : Entails [{rs}] .incons :=\n  {proofCall}\n\n"
  for cp in consistency do
    for comp in cp.components do
      if !comp.leanName.isEmpty then
        if let some m := comp.model then
          let rs := ", ".intercalate (comp.rules.toList.map Rule.toLean)
          let ms := m.toLean
          units := units.push s!"theorem {comp.leanName} : Consistent [{rs}] ∧ ¬ Entails [{rs}] .incons :=\n  witness_consistent (m := {ms}) (by decide +kernel)\n\n"
  return units ++ cwKernelUnits closedWorld

def kernelSource (items : Array Item) (consistency : Array ConsistencyProof := #[])
    (factConflicts : Array FactConflict := #[]) (closedWorld : Array CwSource := #[]) : String :=
  kernelHeader ++ String.join (kernelSourceUnits items consistency factConflicts closedWorld).toList

/-- Find the folder of this tool (it holds `lakefile.toml`). -/
def toolRoot : IO (Option System.FilePath) := do
  if let some h ← IO.getEnv "META_ONTOLOGY_HOME" then return some h
  let app ← IO.appPath
  let mut p := app
  for _ in [0:6] do
    match p.parent with
    | some q =>
      p := q
      if ← (p / "lakefile.toml").pathExists then return some p
    | none => break
  return none

/-- The cache key of one piece of a proofs file: SHA-256 of the engine's
source hash, the header and the piece. The kernel's verdict on a piece depends
on nothing else (the header imports the engine's library). -/
def kernelUnitKey (engine unit : String) : String :=
  sha256Hex s!"kernel\n{engine}\n{kernelHeader}{unit}"

/-- Locate which 0-based unit indices of `units` contain all `leanErrorLines out`.
Returns `none` when Lean printed no `file:line:col: error` line or when any error
line falls outside every unit and its `#print axioms` line (e.g. OOM or crash). -/
def locateBadUnits (units : Array String) (out : String) : Option (Std.HashSet Nat) := Id.run do
  let errs := leanErrorLines out
  if errs.isEmpty then return none
  let mut line := (kernelHeader.splitOn "\n").length
  let mut bad : Std.HashSet Nat := {}
  let mut placed := 0
  let mut thmOwners : Array Nat := #[]
  for i in [0:units.size] do
    let u := units[i]!
    let n := (u.splitOn "\n").length - 1
    let inside := errs.filter fun e => line ≤ e && e < line + n
    placed := placed + inside.size
    if !inside.isEmpty then bad := bad.insert i
    for _ in declaredTheorems u do
      thmOwners := thmOwners.push i
    line := line + n
  if !thmOwners.isEmpty then
    for j in [0:thmOwners.size] do
      let axLine := line + 1 + j
      let inside := errs.filter (· == axLine)
      placed := placed + inside.size
      if !inside.isEmpty then bad := bad.insert thmOwners[j]!
  if placed == errs.size && !bad.isEmpty then return some bad
  else return none

/-- Isolate passing and failing unit indices after a combined check on `idxs`
failed with output `out`. First tries `locateBadUnits` to drop only the failing
units and verify the rest in one Lean run; when error lines are absent or cannot
all be placed (OOM, crash, exit without location), falls back to binary splitting. -/
partial def isolateAfterFailure
    (checkSrc : String → IO (Except (String × String) (Std.HashSet String × AxiomAudit)))
    (units : Array String) (idxs : Array Nat) (out : String) :
    IO (Except String (Array Nat × Array Nat × Std.HashSet String × AxiomAudit)) := do
  if idxs.isEmpty then
    return .ok (#[], #[], {}, {})
  if idxs.size == 1 then
    return .ok (#[], idxs, {}, {})
  let curUnits := idxs.map (units[·]!)
  if let some badLocal := locateBadUnits curUnits out then
    let mut keepIdx : Array Nat := #[]
    let mut dropIdx : Array Nat := #[]
    for j in [0:idxs.size] do
      if badLocal.contains j then dropIdx := dropIdx.push idxs[j]!
      else keepIdx := keepIdx.push idxs[j]!
    if keepIdx.isEmpty then
      return .ok (#[], dropIdx, {}, {})
    let keepSrc := kernelHeader ++ String.join (keepIdx.toList.map (units[·]!))
    match ← checkSrc keepSrc with
    | .ok (okKeep, audKeep) =>
      return .ok (keepIdx, dropIdx, okKeep, audKeep)
    | .error (reason, outKeep) =>
      if reason == "lean not available" then return .error reason
      match ← isolateAfterFailure checkSrc units keepIdx outKeep with
      | .error e => return .error e
      | .ok (p, f, okP, audP) =>
        return .ok (p, (dropIdx ++ f).qsort (· < ·), okP, audP)
  let mid := idxs.size / 2
  let leftIdx := idxs.extract 0 mid
  let rightIdx := idxs.extract mid idxs.size
  let runHalf (half : Array Nat) :
      IO (Except String (Array Nat × Array Nat × Std.HashSet String × AxiomAudit)) := do
    if half.isEmpty then return .ok (#[], #[], {}, {})
    let hSrc := kernelHeader ++ String.join (half.toList.map (units[·]!))
    match ← checkSrc hSrc with
    | .ok (okH, audH) => return .ok (half, #[], okH, audH)
    | .error (reason, outH) =>
      if reason == "lean not available" then return .error reason
      isolateAfterFailure checkSrc units half outH
  match ← runHalf leftIdx with
  | .error e => return .error e
  | .ok (pL, fL, okL, audL) =>
    match ← runHalf rightIdx with
    | .error e => return .error e
    | .ok (pR, fR, okR, audR) =>
      let okAll := okR.fold (fun s n => s.insert n) okL
      let audAll : AxiomAudit := { audited := audL.audited + audR.audited, refused := audL.refused ++ audR.refused }
      return .ok (pL ++ pR, fL ++ fR, okAll, audAll)

/-- Check `units` together first, isolating failing units via `isolateAfterFailure`
only when Lean fails. -/
def checkUnitsWithIsolation
    (checkSrc : String → IO (Except (String × String) (Std.HashSet String × AxiomAudit)))
    (units : Array String) :
    IO (Except String (Array Nat × Array Nat × Std.HashSet String × AxiomAudit)) := do
  if units.isEmpty then return .ok (#[], #[], {}, {})
  let allIdx := Array.range units.size
  let fullSrc := kernelHeader ++ String.join units.toList
  match ← checkSrc fullSrc with
  | .ok (okAll, audAll) => return .ok (allIdx, #[], okAll, audAll)
  | .error (reason, out) =>
    if reason == "lean not available" then return .error reason
    isolateAfterFailure checkSrc units allIdx out

/-- Write the proofs and have the Lean kernel check them. A theorem counts
only when the kernel checked it and the axiom audit passed it. With `known`
(keys of pieces an earlier run saw pass, `kernelUnitKey`) and `knownFailed`
(keys of pieces Lean failed on) plus the engine hash, cached pieces are not
checked again: Lean checks only the remaining pieces, and when Lean fails on a
batch, failing pieces are isolated so passing pieces keep `kernel proof` and
`Proofs.lean` holds only passing proofs. -/
def runKernelWith (a : Analysis) (items : Array Item) (outDir : System.FilePath)
    (factConflicts : Array FactConflict := #[]) (known : Std.HashSet String := {})
    (engine : String := "") (knownFailed : Std.HashSet String := {}) :
    IO (KernelResult × Array String × Array String) := do
  let cons := buildConsistencyProofs a
  let cwSrcs := (closedWorldSources a.ctx.ws.ontos).filter (·.kernelOk)
  let mut verdictEntries : Array (String × Nat × String × Bool) := #[]
  let mut minimalEntries : Array (String × String) := #[]
  for it in items do
    for idx in [0:it.verdicts.size] do
      let v := it.verdicts[idx]!
      if idx == 0 && v.verdict == "proved" then
        verdictEntries := verdictEntries.push (it.id, idx, it.leanName, true)
        if minimalityKernelOk it then
          minimalEntries := minimalEntries.push (it.id, it.minimalLeanName)
      else if v.verdict == "refuted" then
        if let some m := v.model then
          let rArr := if idx == 0 && v.rules.isEmpty then it.rules.map (·.rule) else v.rules
          if kernelWorkOk m rArr.size then
            let nm := it.verdictLeanName idx
            verdictEntries := verdictEntries.push (it.id, idx, nm, false)
  let fcScheduled := factConflicts.filter fun fc => !fc.rules.isEmpty
  let consScheduled := cons.foldl (fun acc cp => acc + (cp.components.filter fun c => !c.leanName.isEmpty && c.model.isSome).size) 0
  let cwScheduled := cwSrcs.foldl (fun acc s => acc + s.theorems.size) 0
  let totalScheduled := verdictEntries.size + minimalEntries.size + fcScheduled.size + consScheduled + cwScheduled
  if totalScheduled == 0 then
    return ({ consistency := cons }, #[], #[])
  let units := kernelSourceUnits items cons fcScheduled cwSrcs
  let src := kernelHeader ++ String.join units.toList
  IO.FS.createDirAll (outDir / "proofs")
  let file := outDir / "proofs" / "Proofs.lean"
  let some root ← toolRoot | do
    IO.FS.writeFile file (withAxiomPrints src)
    logLine "kernel: tool folder not found, results stay at execution check"
    return ({ consistency := cons, note := "tool folder not found" }, #[], #[])
  let whole := !engine.isEmpty
  let keys := if whole then units.map (kernelUnitKey engine ·) else #[]
  let mut reusedIdx : Array Nat := #[]
  let mut reusedBadIdx : Array Nat := #[]
  let mut todoIdx : Array Nat := #[]
  for i in [0:units.size] do
    if whole && known.contains keys[i]! then reusedIdx := reusedIdx.push i
    else if whole && knownFailed.contains keys[i]! then reusedBadIdx := reusedBadIdx.push i
    else todoIdx := todoIdx.push i
  let reusedNames : Std.HashSet String :=
    reusedIdx.foldl (fun s i => (declaredTheorems units[i]!).foldl (·.insert ·) s) {}
  let t0 ← IO.monoMsNow
  let sub := outDir / "proofs" / "Recheck.lean"
  let hasCacheHit := whole && (!reusedIdx.isEmpty || !reusedBadIdx.isEmpty)
  if !reusedBadIdx.isEmpty then
    logLine s!"kernel: {reusedBadIdx.size} proof piece(s) Lean failed on in the baseline are still there; Lean is not run on them again"
  if whole then
    logLine s!"kernel: {reusedIdx.size} of {units.size} proof pieces reused from the baseline, {todoIdx.size} checked again"
  let checkRes : Except String (Array Nat × Array Nat × Std.HashSet String × AxiomAudit) ← do
    if !hasCacheHit then
      match ← checkWithLeanOut root file src with
      | .ok (okAll, audAll) => pure (.ok (Array.range units.size, #[], okAll, audAll))
      | .error (reason, out0) =>
        if reason == "lean not available" then pure (.error reason)
        else
          let r ← isolateAfterFailure (checkWithLeanOut root sub) units (Array.range units.size) out0
          try IO.FS.removeFile sub catch _ => pure ()
          pure r
    else if todoIdx.isEmpty then
      pure (.ok (#[], #[], {}, {}))
    else
      let todoUnits := todoIdx.map (units[·]!)
      let r ← checkUnitsWithIsolation (checkWithLeanOut root sub) todoUnits
      try IO.FS.removeFile sub catch _ => pure ()
      pure (r.map fun (pLoc, fLoc, okT, audT) =>
        (pLoc.map (todoIdx[·]!), fLoc.map (todoIdx[·]!), okT, audT))
  match checkRes with
  | .error note =>
    return ({ consistency := cons, note := note }, #[], #[])
  | .ok (_, failedTodoIdx, okNew, auditNew) =>
    let ok := okNew.fold (fun s n => s.insert n) reusedNames
    let audit : AxiomAudit := { audited := reusedNames.size + auditNew.audited, refused := auditNew.refused }
    let failedSet : Std.HashSet Nat := (reusedBadIdx ++ failedTodoIdx).foldl (·.insert ·) {}
    let mut goodUnits : Array String := #[]
    let mut badUnits : Array String := #[]
    let mut passedKeys : Array String := #[]
    let mut failedKeys : Array String := #[]
    for i in [0:units.size] do
      let u := units[i]!
      if failedSet.contains i then
        badUnits := badUnits.push u
        if whole then failedKeys := failedKeys.push keys[i]!
      else if (declaredTheorems u).all ok.contains then
        goodUnits := goodUnits.push u
        if whole then passedKeys := passedKeys.push keys[i]!
    if hasCacheHit || goodUnits.size != units.size then
      IO.FS.writeFile file (withAxiomPrints (kernelHeader ++ String.join goodUnits.toList))
    let note :=
      if badUnits.isEmpty then ""
      else if badUnits.size == units.size then "lean failed"
      else
        let failedNames := badUnits.flatMap declaredTheorems
        let namesPart := if failedNames.isEmpty then ""
          else s!" ({", ".intercalate (failedNames.toList.take 5)}{if failedNames.size > 5 then ", ..." else ""})"
        s!"lean failed on {badUnits.size} of {units.size} proof piece(s){namesPart}"
    let ms := (← IO.monoMsNow) - t0
    let mut itemSet : Std.HashSet String := {}
    let mut vMap : Std.HashMap (String × Nat) String := {}
    let mut fcSet : Std.HashSet String := {}
    let mut minSet : Std.HashSet String := {}
    let mut provedN := 0
    let mut refutedN := 0
    let mut minN := 0
    for (id, idx, nm, isProved) in verdictEntries do
      if !ok.contains nm then continue
      vMap := vMap.insert (id, idx) nm
      if idx == 0 then itemSet := itemSet.insert id
      if isProved then provedN := provedN + 1 else refutedN := refutedN + 1
    for (id, nm) in minimalEntries do
      if !ok.contains nm then continue
      minSet := minSet.insert id
      minN := minN + 1
    for fc in fcScheduled do
      if !ok.contains fc.leanName then continue
      fcSet := fcSet.insert fc.id
      provedN := provedN + 1
    let consVerified := cons.map fun cp =>
      { cp with components := cp.components.map fun comp =>
          if !comp.leanName.isEmpty && comp.model.isSome && ok.contains comp.leanName then
            { comp with kernelVerified := true } else comp }
    let consN := consVerified.foldl (fun acc cp => acc + (cp.components.filter (·.kernelVerified)).size) 0
    let mut cwSet : Std.HashSet String := {}
    for s in cwSrcs do
      for n in s.theorems do
        if ok.contains n then cwSet := cwSet.insert n
    logLine s!"kernel: {totalScheduled} proofs checked ({provedN} proved, {refutedN} refuted, {consN} consistency, {minN} minimality, {cwSet.size} closed world) in {ms} ms; axiom audit read {audit.audited}, refused {audit.refused.size}"
    return ({ items := itemSet, verdicts := vMap, factConflicts := fcSet, minimality := minSet,
              consistency := consVerified, provedCount := provedN, refutedCount := refutedN,
              consistentCount := consN, minimalityCount := minN, note := note,
              closedWorld := cwSet, axioms := audit }, passedKeys, failedKeys)

/-- `runKernelWith` with nothing reused. -/
def runKernel (a : Analysis) (items : Array Item) (outDir : System.FilePath)
    (factConflicts : Array FactConflict := #[]) : IO KernelResult :=
  (·.1) <$> runKernelWith a items outDir factConflicts

/-! ## JSON -/

/-- Table and column names as Ontology Anything writes them for auto-ontology-mcp. -/
def aomIdent (name : String) : String := Id.run do
  let mut spaced := ""
  let mut prevLow := false
  for ch in name.toList do
    if ch.isUpper && prevLow then spaced := spaced.push ' '
    prevLow := ch.isLower || ch.isDigit
    spaced := spaced.push ch
  let mut out := ""
  for ch in spaced.toList do
    if ch.isAlphanum && ch.toNat < 128 then out := out.push ch.toLower
    else if !out.endsWith "_" then out := out.push '_'
  while out.startsWith "_" do out := (out.drop 1).toString
  while out.endsWith "_" do out := String.ofList (out.toList.dropLast)
  if out.isEmpty then out := "entity"
  if (out.toList.headD 'a').isDigit then out := "t_" ++ out
  return out

def aomTable (name : String) : String :=
  let b := aomIdent name
  if b.endsWith "ss" || b.endsWith "x" || b.endsWith "ch" || b.endsWith "sh" then b ++ "es"
  else if b.endsWith "s" then b
  else
    let cs := b.toList
    if cs.length ≥ 2 && b.endsWith "y" && !(['a', 'e', 'i', 'o', 'u'].contains cs[cs.length - 2]!) then
      String.ofList cs.dropLast ++ "ies"
    else b ++ "s"

/-- Key columns of a type, by property name. -/
def Ctx.keyCols (c : Ctx) (t : Nat) : Array String :=
  let kb := c.alone.getD (c.term t).onto {}
  (kb.rules.filterMap fun rr => match rr.rule with
    | .key a p => if a == t then some (((c.term p).name.splitOn ".").getLast!) else none
    | _ => none).qsort (· < ·)

/-- A name the Ontology Anything rule turns into the same table or column
name auto-ontology-mcp uses: ASCII letters, digits, spaces, `_` and `-` only,
at least one letter or digit, and at most 60 characters. -/
def aomPlain (s : String) : Bool :=
  s.length ≤ 60 && s.any (fun ch => ch.isAlphanum) &&
    s.all fun ch => ch.toNat < 128 && (ch.isAlphanum || ch == ' ' || ch == '_' || ch == '-')

/-- Table and column of a type's key property in auto-ontology-mcp: read from
the output when it names them (contract 1.1), else made by rule when the rule
gives the exact name, else the reason no join is given. -/
def Ctx.storeCol (c : Ctx) (t : Nat) (key : String) : Except String (String × String) :=
  let ti := c.term t
  if ti.store != "" then
    match ti.storeCols.lookup key with
    | some col => .ok (ti.store, col)
    | none => .error s!"{c.label t}: the output names table {ti.store} but no column for key {key}"
  else if !(aomPlain ti.name) then
    .error s!"{c.label t}: the output gives no table name (contract 1.0) and the type name is not plain ASCII of at most 60 characters"
  else if key == "id" then
    .error s!"{c.label t}: the output gives no column name (contract 1.0) and auto-ontology-mcp stores a key named id under another name"
  else if !(aomPlain key) then
    .error s!"{c.label t}: the output gives no column name (contract 1.0) and the key {key} is not plain ASCII of at most 60 characters"
  else .ok (aomTable ti.name, aomIdent key)

/-- A join for auto-ontology-mcp: only for `same` with keys that correspond.
`some (.error reason)` when the keys correspond but the store's names are not known. -/
def Ctx.join? (c : Ctx) (x y : Nat) : Option (Except String (String × String)) :=
  let kx := c.keyCols x
  let ky := c.keyCols y
  if kx.isEmpty || kx.size != ky.size then none
  else
    let pairs := if kx == ky then kx.zip ky
      else if kx.size == 1 then #[(kx[0]!, ky[0]!)] else #[]
    match pairs[0]? with
    | some (a, b) => some do
      let (tx, cx) ← c.storeCol x a
      let (ty, cy) ← c.storeCol y b
      pure (s!"{tx}.{cx}", s!"{ty}.{cy}")
    | none => none

def jsonStrs (xs : Array String) : Json := Json.arr (xs.map Json.str)

def authorityJson (auth : Authority) : Json :=
  Json.mkObj ([("source", Json.str auth.source)] ++
    (if auth.quote.isEmpty then [] else [("quote", Json.str auth.quote)]) ++
    (if auth.version.isEmpty then [] else [("version", Json.str auth.version)]))

def rejectedAiDecisionJson (d : RejectedAiDecision) : Json :=
  Json.mkObj [
    ("kind", Json.str d.kind),
    ("file", Json.str d.file),
    ("by", Json.str d.by_),
    ("target", Json.str d.target),
    ("reason", Json.str d.reason)]

structure LayerAuthorityRow where
  /-- `"concept"` or `"mapping"` -/
  kind : String
  layer : String
  target : String
  authority : Authority
  deriving Inhabited, Repr

def layerAuthorityJson (row : LayerAuthorityRow) : Json :=
  Json.mkObj [
    ("kind", Json.str row.kind),
    ("layer", Json.str row.layer),
    ("target", Json.str row.target),
    ("authority", authorityJson row.authority)]

def Run.layerAuthorityRows (r : Run) : Array LayerAuthorityRow := Id.run do
  let c := r.a.ctx
  let mut rows : Array LayerAuthorityRow := #[]
  let layerNames : Std.HashSet String :=
    (c.ws.ontos.filter (·.isLayer)).foldl (fun s o => s.insert o.name) {}
  for o in c.ws.ontos do
    if !o.isLayer then continue
    for ti in o.terms do
      if let some auth := (c.term ti).authority then
        rows := rows.push { kind := "concept", layer := o.name, target := c.label ti, authority := auth }
  for d in r.a.decisions do
    if let some auth := d.cand.authority then
      let os := c.ontoOfTerm d.cand.src
      let od := c.ontoOfTerm d.cand.dst
      let layer := if layerNames.contains os then os else if layerNames.contains od then od else os
      let rel := d.rel.getD d.cand.rel
      rows := rows.push { kind := "mapping", layer := layer, target := s!"{c.label d.cand.src} {rel.name} {c.label d.cand.dst}", authority := auth }
  return rows.qsort fun a b =>
    s!"{a.layer}|{a.kind}|{a.target}" < s!"{b.layer}|{b.kind}|{b.target}"

/-- The name of the part of `MatchRule.check` a mapping fails. -/
def indepFailName : MatchRule.Fail → String
  | .noOtherGround => "no_other_ground" | .rival _ => "rival" | .noNeighbourRefuted _ => "no_neighbour_refuted"

/-- The side the failed part is about: `true` the target, `false` the source. -/
def indepFailSide : MatchRule.Fail → Option Bool
  | .noOtherGround => none | .rival t => some t | .noNeighbourRefuted t => some t

/-- Fields shared by the published mapping and its cached baseline comparison. -/
def Run.mappingComparisonFields (r : Run) (d : Decision) : List (String × Json) :=
  [("source", Json.str (r.a.ctx.label d.cand.src)), ("target", Json.str (r.a.ctx.label d.cand.dst)),
    ("evidence_hash", Json.str d.hash),
    ("relation", match d.rel with | some x => Json.str x.name | none => Json.null),
    ("status", Json.str d.status.name),
    ("power", match d.power with
      | some (a, b) => Json.mkObj [("caught", Json.num a), ("tried", Json.num b)]
      | none => Json.null),
    ("power_data", if d.power.isSome then Json.num d.powerData else Json.null),
    ("power_structure", if d.power.isSome then Json.num d.powerStructure else Json.null),
    ("power_near", if d.power.isSome then Json.mkObj [("caught", Json.num d.powerNear.1), ("tried", Json.num d.powerNear.2), ("data", Json.num d.powerNearData)] else Json.null)]

def Run.mappingJson (r : Run) (d : Decision) : Json :=
  let c := r.a.ctx
  let rivalJson : Option (Nat × Bool) → Json
    | some (t, onTarget) => Json.mkObj [("class", Json.str (c.label t)), ("side", Json.str (if onTarget then "target" else "source"))]
    | none => Json.null
  let k := d.cand
  let rel := d.rel.getD k.rel
  let join := if d.status == .matched && d.rel == some .same then c.join? k.src k.dst else none
  Json.mkObj ([
    ("id", Json.str (shortHash s!"{c.label k.src}|{c.label k.dst}")),
    ("source_iri", Json.str (c.term k.src).iri),
    ("target_iri", Json.str (c.term k.dst).iri),
    ("proposed_relation", Json.str k.rel.name),
    ("residual", Json.bool d.residual),
    ("trusted", Json.bool d.trusted),
    ("sentence", Json.str (c.relText r.lang k.src k.dst rel)),
    ("evidence", Json.mkObj [
      ("from", jsonStrs k.sources), ("declared_by", jsonStrs k.declaredBy),
      ("confidence", if k.conf == 0 then Json.null else Json.num ⟨k.conf, 3⟩),
      ("data", Json.mkObj [("both", Json.num k.data.both), ("only_source", Json.num k.data.onlyX),
                           ("only_target", Json.num k.data.onlyY), ("relation", match k.dataRel with | some x => Json.str x.name | none => Json.null)])]),
    ("rival", rivalJson d.rival),
    ("same_cases_rival", rivalJson d.sameCases),
    ("cases_typed_by_ai", if d.power.isSome then Json.bool d.casesAi else Json.null),
    ("neighbours_refuted", if d.casesAi then
        Json.mkObj [("source", Json.mkObj [("refuted", Json.num d.nbSrc.1), ("tried", Json.num d.nbSrc.2)]),
                    ("target", Json.mkObj [("refuted", Json.num d.nbDst.1), ("tried", Json.num d.nbDst.2)])]
      else Json.null),
    ("independence", match d.indep with
      | some f => Json.mkObj [("failed", Json.str (indepFailName f)),
          ("side", match indepFailSide f with | some true => Json.str "target" | some false => Json.str "source" | none => Json.null)]
      | none => Json.null),
    ("level", Json.str "execution check"),
    ("scope", Json.str d.scope),
    ("theorem", Json.str d.theorem_),
    ("reason", Json.str d.reason),
    ("twin", match d.twin with | some t => Json.str (c.label t) | none => Json.null),
    ("join", match join with
      | some (.ok (a, b)) => Json.mkObj [("source", Json.str a), ("target", Json.str b)]
      | _ => Json.null)] ++ r.mappingComparisonFields d ++
    (match k.authority with | some auth => [("authority", authorityJson auth)] | none => []) ++
    -- only where they hold, so reports without AI-typed cases keep their bytes (`DataRule`)
    (if DataRule.aiOnly d.dataIn then [("ai_cases_only", Json.bool true)] else []) ++
    (match d.aiSuggest with
      | some sug => [("ai_cases_suggest", match sug with | some x => Json.str x.name | none => Json.str "none")]
      | none => []) ++
    (match join with | some (.error e) => [("join_skipped", Json.str e)] | _ => []))

def Run.caseJson (r : Run) (cs : CaseInfo) : Json :=
  let c := r.a.ctx
  Json.mkObj [
    ("kind", Json.str (if cs.real then "real" else "virtual")),
    ("id", Json.str cs.id),
    ("facts", Json.arr (cs.facts.map fun (o, ins, nots) => Json.mkObj [
      ("ontology", Json.str o),
      ("in", jsonStrs (ins.map c.label)), ("not_in", jsonStrs (nots.map c.label)),
      ("sentence", Json.str (if cs.real then
        (if nots.isEmpty then (match r.lang with | .en => s!"In {o}'s data the case is a member of {", ".intercalate (ins.toList.map c.disp)}." | .ko => s!"{o} 데이터에서 이 사례는 {", ".intercalate (ins.toList.map (q ∘ c.disp))}에 속한다.")
         else (match r.lang with | .en => s!"In {o}'s data the case is not a member of {", ".intercalate (nots.toList.map c.disp)}." | .ko => s!"{o} 데이터에서 이 사례는 {", ".intercalate (nots.toList.map (q ∘ c.disp))}에 속하지 않는다."))
        else if let some pr := cs.pair then c.casePair r.lang pr
        else if ins.isEmpty then (match r.lang with | .en => "any case that meets these rules" | .ko => "이 규칙을 모두 지키는 어떤 사례")
        else c.caseVirtual r.lang ins nots))]))]

/-- Why an item's rule set is not shown minimal, or none when it is. -/
def Run.minimalityNote (r : Run) (it : Item) : Option String :=
  let mn := it.minimality
  if mn.proved then none
  else if mn.notProved then some (match r.lang with
    | .en => "Not shown that every rule is needed: the claim itself is not proved."
    | .ko => "모든 규칙이 필요한지 확인하지 않았다: 주장 자체가 증명되지 않았다.")
  else
    let open_ := (mn.witnesses.zipIdx.filterMap fun (w, i) => match w with
      | .error _ => some (toString (i + 1)) | .ok _ => none).toList
    some (match r.lang with
      | .en => s!"Not shown that every rule is needed: no countermodel for rule {", ".intercalate open_}."
      | .ko => s!"모든 규칙이 필요한지 확인하지 못했다: {", ".intercalate open_}번 규칙의 반례 모델이 없다.")

def Run.itemJson (r : Run) (it : Item) : Json :=
  let c := r.a.ctx
  let l := r.lang
  let f : Finding := { kind := it.kind, onto := it.ontos.toList.head?.getD "", claim := it.claim }
  let own := if it.kind == .selfContra || it.kind == .unsatAlone || it.kind == .heldFact then (it.verdicts[0]?.map (·.where_)).getD f.onto
    else ((it.verdicts.toList.drop 1).head?.map (·.where_)).getD f.onto
  let f := { f with onto := own }
  Json.mkObj [
    ("id", Json.str it.id),
    ("kind", Json.str it.kind.name),
    ("status", Json.str it.status.name),
    ("title", Json.str (c.itemTitle l f)),
    ("claim", Json.str (c.claimText l it.claim)),
    ("concepts", jsonStrs ((it.concepts.qsort (· < ·)).foldl (fun acc x => if acc.contains x then acc else acc.push x) #[] |>.map c.label)),
    ("ontologies", jsonStrs it.ontos),
    ("mapping", match it.mapping with
      | some (x, y, rel) => Json.mkObj [("source", Json.str (c.label x)), ("target", Json.str (c.label y)),
          ("relation", Json.str rel.name), ("sentence", Json.str (c.relText l x y rel))]
      | none => Json.null),
    ("case", r.caseJson it.case_),
    ("verdicts", Json.arr (it.verdicts.zipIdx.map fun (v, idx) =>
      let ln := r.verdictKernel.get? (it.id, idx)
      let lvl := if ln.isSome then "kernel proof" else "execution check"
      Json.mkObj ([
        ("where", Json.str v.where_), ("verdict", Json.str v.verdict), ("scope", Json.str v.scope),
        ("theorem", Json.str v.theorem_),
        ("level", Json.str lvl),
        ("lean_name", match ln with | some n => Json.str n | none => Json.null)] ++
        (match v.infiniteModelPattern with
         | some p => [
             ("infinite_model_pattern", Json.str p.kind),
             ("infinite_model_note", Json.str (match l with | .en => p.en | .ko => p.ko))]
         | none => []) ++
        (match v.undecidedWhy with
         | some w => [("undecided_reason", Json.str (undecidedText l w))]
         | none => [])))),
    ("rules", Json.arr (it.rules.zipIdx.map fun (rr, i) => Json.mkObj ([
      ("sentence", Json.str (c.ruleText l rr.rule)), ("from", Json.str rr.src), ("rule", rr.rule.toJson)] ++
      (match it.minimality.witnesses[i]? with
       | some (.ok m) => [("countermodel", m.toJson)]
       | some (.error why) => [("countermodel", Json.null), ("unchecked_reason", Json.str (why.text l))]
       | none => [])))),
    ("minimality", Json.str (if it.minimality.proved then "proved" else "unchecked")),
    ("minimality_level", if it.minimality.proved then
      Json.str (if r.minimality.contains it.id then "kernel proof" else "execution check") else Json.null),
    ("minimality_theorem", if it.minimality.proved then Json.str theoremMinimal else Json.null),
    ("minimality_note", match r.minimalityNote it with | some t => Json.str t | none => Json.null),
    ("claim_form", it.claim.toJson),
    ("declared_by", jsonStrs it.declaredBy),
    ("candidate_from", jsonStrs it.sources),
    ("same_cause", jsonStrs (it.also.map fun (x, y) => s!"{c.label x} / {c.label y}")),
    ("action", Json.str (c.actionText l it)),
    ("level", Json.str (r.itemLevel it)),
    ("theorem", Json.str ((it.verdicts[0]?.map (·.theorem_)).getD "")),
    ("lean_name", if r.kernel.contains it.id then Json.str s!"{it.leanName}" else Json.null)]

/-- What the schema review read, proved and proposes. -/
def Run.schemaReviewJson (r : Run) : Json := Id.run do
  let c := r.a.ctx
  let rv := r.review
  let mut reasons : Array (String × Nat) := #[]
  for (_, _, why) in rv.skipped do
    match reasons.findIdx? (·.1 == why) with
    | some i => reasons := reasons.modify i fun (w, n) => (w, n + 1)
    | none => reasons := reasons.push (why, 1)
  let nm (i : Nat) : Json := Json.str (c.term i).name
  let factJson (j : HeldJudged) : Json := Json.mkObj ([
    ("at", Json.str j.h.at_), ("source", Json.str j.h.src), ("target", Json.str j.h.tgt),
    ("source_type", nm j.h.srcType), ("target_type", nm j.h.tgtType), ("quote", Json.str j.h.quote),
    ("item", Json.str j.item.id), ("level", Json.str (r.itemLevel j.item))] ++
    (if j.h.fromShadow then [("origin", Json.str "shadow")] else []))
  let blindSpotJson (b : BlindSpot) : Json := Json.mkObj [
    ("ontology", Json.str b.onto),
    ("relation", nm b.rel),
    ("pattern", Json.str b.pattern),
    ("schema_source", match b.schemaSource with | some t => nm t | none => Json.null),
    ("schema_target", match b.schemaTarget with | some t => nm t | none => Json.null),
    ("observed_source", nm b.observedSource),
    ("observed_target", nm b.observedTarget),
    ("supporting", Json.num b.supporting),
    ("distinct_quotes", Json.num b.distinctQuotes),
    ("accepted", Json.num b.accepted),
    ("quotes", jsonStrs b.quotes),
    ("facts", Json.arr (b.facts.map factJson))]
  let shadowFields : List (String × Json) :=
    if rv.shadowTotal == 0 && rv.blindSpots.isEmpty then []
    else [
      ("shadow", Json.num rv.shadowTotal),
      ("shadow_used", Json.num rv.shadowUsed),
      ("shadow_proved", Json.num rv.shadowProved),
      ("shadow_not_used", Json.num rv.shadowSkipped.size),
      ("blind_spots", Json.arr (rv.blindSpots.map blindSpotJson))]
  return Json.mkObj ([
    ("held", Json.num rv.heldTotal), ("used", Json.num rv.used), ("proved", Json.num rv.proved),
    ("not_used", Json.num rv.skipped.size),
    ("not_used_reasons", Json.arr (reasons.map fun (w, n) => Json.mkObj [("reason", Json.str w), ("count", Json.num n)])),
    ("not_used_facts", Json.arr (rv.skipped.map fun (o, at_, w) =>
      Json.mkObj [("ontology", Json.str o), ("at", Json.str at_), ("reason", Json.str w)])),
    ("rules", Json.arr (rv.rules.map fun x => Json.mkObj [
      ("ontology", Json.str x.onto), ("relation", nm x.rel), ("end", Json.str x.side), ("type", nm x.ruleType),
      ("breaking", Json.num x.facts.size), ("accepted", Json.num x.accepted),
      ("seen", Json.mkObj (x.seen.toList.map fun (t, n) => ((c.term t).name, Json.num n))),
      ("quotes", jsonStrs (x.facts.map (·.h.quote))),
      ("proposal", match x.proposal with | some t => nm t | none => Json.null),
      ("facts", Json.arr (x.facts.map factJson))])),
    ("proposals", Json.arr (rv.proposals.map fun x => Json.mkObj [
      ("ontology", Json.str x.onto), ("relation", nm x.rel), ("end", Json.str x.side),
      ("from", nm x.ruleType), ("to", match x.proposal with | some t => nm t | none => Json.null),
      ("breaking", Json.num x.facts.size), ("accepted", Json.num x.accepted)])),
    ("schema_files", jsonStrs r.schemaFiles)] ++ shadowFields)

def factSideJson (f : FactRec) : Json :=
  Json.mkObj <| (f.recordedAt.map fun s => ("recorded_at", Json.str s)).toList ++
    (f.supersededAt.map fun s => ("superseded_at", Json.str s)).toList ++ [
    ("source", Json.str f.onto),
    ("file", Json.str f.file),
    ("entity_type", Json.str f.entityType),
    ("property", Json.str f.prop),
    ("value", Json.str f.value),
    ("quote", Json.str f.quote),
    ("valid_from", match f.validFrom with | some s => Json.str s | none => Json.null),
    ("valid_until", match f.validUntil with | some s => Json.str s | none => Json.null)]

def Run.factConflictJson (r : Run) (fc : FactConflict) : Json :=
  let c := r.a.ctx
  let lvl := if r.factConflictKernel.contains fc.id then "kernel proof" else "execution check"
  Json.mkObj [
    ("id", Json.str fc.id),
    ("kind", Json.str fc.kind),
    ("entity_key", Json.str fc.entityKey),
    ("property", Json.str fc.property),
    ("cardinality", Json.str fc.cardinality),
    ("left", factSideJson fc.left),
    ("right", factSideJson fc.right),
    ("proof_id", Json.str fc.leanName),
    ("theorem", Json.str fc.theorem_),
    ("level", Json.str lvl),
    ("scope", Json.str fc.scope),
    ("rules", Json.arr (fc.rules.map fun rr => Json.mkObj [
      ("sentence", Json.str (c.ruleText r.lang rr.rule)),
      ("from", Json.str rr.src),
      ("rule", rr.rule.toJson)]))]

def consistencyCompJson (lang : Lang) (comp : ConsistencyComponent) : Json :=
  Json.mkObj ([
    ("index", Json.num comp.index),
    ("rules", Json.num comp.rules.size),
    ("concepts", Json.num comp.concepts.size),
    ("level", Json.str (if comp.kernelVerified then "kernel proof" else "execution check")),
    ("lean_name", if comp.kernelVerified && !comp.leanName.isEmpty then Json.str comp.leanName else Json.null)] ++
    (match comp.infiniteModelPattern with
     | some p => [
         ("infinite_model_pattern", Json.str p.kind),
         ("infinite_model_note", Json.str (match lang with | .en => p.en | .ko => p.ko))]
     | none => []))

def consistencyProofJson (lang : Lang) (cp : ConsistencyProof) : Json :=
  let total := cp.components.size
  let modeled := (cp.components.filter (·.model.isSome)).size
  let checked := (cp.components.filter (·.kernelVerified)).size
  let allChecked := total > 0 && checked == total
  let hasInfOnly := cp.components.any (·.infiniteModelPattern.isSome)
  let status := if total > 0 && modeled == total then "consistent"
    else if modeled > 0 then "partial"
    else "unchecked"
  let scopeDesc := if cp.scope == "connected_components" then
    s!"connected components ({checked}/{total} verified)"
  else
    "full rule set"
  Json.mkObj ([
    ("target", Json.str cp.target),
    ("kind", Json.str cp.kind),
    ("status", Json.str status),
    ("level", Json.str (if allChecked then "kernel proof" else "execution check")),
    ("scope", Json.str scopeDesc),
    ("theorem", Json.str theoremWitness),
    ("rules", Json.num cp.ruleCount),
    ("components_total", Json.num total),
    ("components_checked", Json.num checked),
    ("components", Json.arr (cp.components.map (consistencyCompJson lang)))] ++
    (if hasInfOnly then [("infinite_model_only", Json.bool true)] else []))

def Run.levelOf (r : Run) (theorem_ : String) : String :=
  if r.cwKernel.contains theorem_ then "kernel proof" else "execution check"

/-- A break with its level and the witness of where it sits: the shape (its
position among the shapes read), the focus node's position among the shape's
focus nodes, the break's position among those listed for that node, and the
position of the fact that links the focus node to the value. -/
def Run.constraintViolationJson (r : Run) (v : ConstraintViolation) : Json := Json.mkObj [
  ("kind", Json.str v.kind), ("focus", Json.str v.focus),
  ("path", if v.path.isEmpty then Json.null else Json.str v.path),
  ("value", match v.value with | some x => Json.str x | none => Json.null),
  ("rule_source", Json.str v.ruleSource), ("file", Json.str v.file), ("ontology", Json.str v.ontology),
  ("level", Json.str (r.levelOf v.theorem_)),
  ("witness", Json.mkObj [
    ("shape", Json.num v.loc.shape), ("focus_index", Json.num v.loc.focusAt),
    ("position", Json.num v.loc.pos),
    ("fact", match v.loc.fact with | some n => Json.num n | none => Json.null),
    ("source", Json.str v.source), ("theorem", Json.str v.theorem_)])]

/-- One closed-world source: the verdict, and the level of the theorem that
states its whole list of breaks. -/
def Run.closedWorldJson (r : Run) (s : CwSource) : Json :=
  let proved := r.cwKernel.contains s.listTheorem && r.cwKernel.contains s.name
  Json.mkObj [
    ("ontology", Json.str s.ontology), ("source", Json.str s.label), ("name", Json.str s.name),
    ("facts", Json.num s.graph.length), ("shapes", Json.num s.shapes.length),
    ("violations", Json.num s.located.length), ("conforms", Json.bool s.located.isEmpty),
    ("level", Json.str (if proved then "kernel proof" else "execution check")),
    ("theorem", Json.str s.listTheorem)]

def axiomAuditJson (a : AxiomAudit) : Json := Json.mkObj [
  ("audited", Json.num a.audited),
  ("allowed", jsonStrs standardAxioms.toArray),
  ("refused", Json.arr (a.refused.map fun (n, axs) =>
    Json.mkObj [("theorem", Json.str n), ("axioms", jsonStrs axs)]))]

/-- Every file read, with the SHA-256 of its bytes: what a report, certificate
or export was made from. -/
def sourcesJson (srcs : Array SourceRec) : Json :=
  Json.arr (srcs.map fun x => Json.mkObj [
    ("file", Json.str x.file), ("sha256", Json.str x.sha256), ("bytes", Json.num x.bytes),
    ("form", Json.str x.form), ("statements", Json.num x.statements)])

/-- The fingerprints a JSON list of sources gives: file and SHA-256. -/
def fingerprintsOf (j : Json) : List (String × String) :=
  (match j with | .arr a => a.toList | _ => []).map fun x =>
    ((jStr x "file").getD "", (jStr x "sha256").getD "")

def Run.json (r : Run) : Json := Id.run do
  let a := r.a
  let c := a.ctx
  let ontos := c.ws.ontos.map fun o => Json.mkObj ([
    ("name", Json.str o.name), ("title", Json.str o.title), ("version", Json.str o.version),
    ("style", Json.str o.style), ("layer", Json.bool o.isLayer),
    ("terms", Json.num o.terms.size),
    ("external_terms", Json.num (o.externalIn c.ws.sig.isAux).size), ("rules", Json.num o.rules.size),
    ("constraint_rules", Json.num o.constraintRules.size),
    ("declarations", Json.num o.decls.size), ("cases", Json.num o.cases.size),
    ("contradicts_itself", Json.bool (c.broken.contains o.name)),
    ("unread_count", Json.num o.unread.size), ("unread", jsonStrs o.unread),
    ("unread_files", jsonStrs o.unreadFiles),
    ("imports_not_fetched", jsonStrs o.imports),
    ("punned", jsonStrs o.punned)] ++
    -- contract 1.3: facts marked superseded or retracted, left out of every check
    (if o.retiredFacts == 0 then [] else [("retired_facts", Json.mkObj [
      ("total", Json.num o.retiredFacts), ("entities", Json.num o.retired.1),
      ("relations", Json.num o.retired.2.1), ("relations_with_retired_end", Json.num o.retired.2.2)])]))
  let declared := a.decisions.filter fun d => d.cand.sources.contains "declared"
  let both := declared.filter fun d => d.cand.declaredBoth c
  let conn := a.conn
  let decisions := a.decisions.qsort fun x y =>
    let kx := s!"{c.label x.cand.src}|{c.label x.cand.dst}"
    let ky := s!"{c.label y.cand.src}|{c.label y.cand.dst}"
    kx < ky
  return Json.mkObj [
    ("tool", Json.mkObj [("name", "meta-ontology"), ("version", Json.str toolVersion)]),
    ("lang", Json.str r.lang.code),
    ("summary", Json.mkObj [
      ("connection", Json.mkObj [
        ("concepts", Json.num conn.concepts), ("connected", Json.num conn.connected),
        ("rate", Json.str (pct conn.connected conn.concepts)),
        ("via_same", Json.num conn.viaSame), ("via_same_rate", Json.str (pct conn.viaSame conn.concepts)),
        ("via_broader", Json.num conn.viaBroader), ("via_broader_rate", Json.str (pct conn.viaBroader conn.concepts)),
        ("per_ontology", Json.arr (conn.perOnto.map fun (o, n, t) => Json.mkObj [
          ("ontology", Json.str o), ("connected", Json.num n), ("concepts", Json.num t), ("rate", Json.str (pct n t))])),
        ("groups", Json.arr (conn.components.map jsonStrs))]),
      ("residual", Json.mkObj [("count", Json.num a.residualCount), ("of", Json.num a.considered),
                               ("rate", Json.str (pct a.residualCount a.considered))]),
      ("status", Json.mkObj [
        ("match", Json.num (a.count .matched)), ("difference", Json.num (a.count .difference)),
        ("conflict", Json.num (a.count .conflict)), ("unconfirmed", Json.num (a.count .unconfirmed)),
        ("discarded", Json.num (a.count .discarded))]),
      ("new_rules_after_selection", Json.num a.newRulesAfter),
      ("constraint_violations", Json.num r.constraintViolations.size),
      ("problems", Json.num (r.items.filter (fun it => it.mapping.isNone && it.status == .conflict)).size),
      ("kernel",
        let totalChecked := r.kernelProved + r.kernelRefuted + r.kernelConsistent + r.minimalityCount
        let checkedN := if totalChecked > 0 then totalChecked else r.kernel.size
        Json.mkObj [
          ("checked", Json.num checkedN),
          ("proved", Json.num r.kernelProved),
          ("refuted", Json.num r.kernelRefuted),
          ("consistent", Json.num r.kernelConsistent),
          ("minimality", Json.num r.minimalityCount),
          ("closed_world", Json.num (r.closedWorld.filter fun s => r.cwKernel.contains s.listTheorem).size),
          ("axioms", axiomAuditJson r.axiomAudit),
          ("note", Json.str r.kernelNote)])]),
    ("ontologies", Json.arr ontos),
    ("sources", sourcesJson c.ws.sources),
    ("consistency", Json.arr (r.consistency.map (consistencyProofJson r.lang))),
    ("iri_spellings", Json.arr (a.spellings.map fun (w, s, o) => Json.mkObj [
      ("written", Json.str w), ("read_as", Json.str s), ("in", Json.str o)])),
    ("declarations", Json.mkObj [
      ("between_loaded", Json.num declared.size), ("both_sides", Json.num both.size),
      ("one_side", Json.num (declared.size - both.size)),
      ("both_sides_pairs", jsonStrs ((both.map fun d => s!"{c.label d.cand.src} / {c.label d.cand.dst}").qsort (· < ·))),
      ("to_unloaded", Json.num a.external.size)]),
    ("items", Json.arr (r.items.map r.itemJson)),
    ("schema_review", r.schemaReviewJson),
    ("fact_conflicts", Json.arr (r.factConflicts.map r.factConflictJson)),
    ("closed_world", Json.arr (r.closedWorld.map r.closedWorldJson)),
    ("constraint_violations", Json.arr (r.constraintViolations.map r.constraintViolationJson)),
    ("mappings", Json.arr (decisions.map r.mappingJson)),
    ("lost_distinctions", Json.arr (a.lost.map fun (z, xs) => Json.mkObj [("into", Json.str z), ("concepts", jsonStrs xs)])),
    ("changes", Json.arr r.changes)] |> fun j =>
      let j := if c.ws.rejectedAiDecisions.isEmpty then j
        else j.setObjVal! "rejected_ai_decisions" (Json.arr (c.ws.rejectedAiDecisions.map rejectedAiDecisionJson))
      let authRows := r.layerAuthorityRows
      let j := if authRows.isEmpty then j
        else j.setObjVal! "layer_authorities" (Json.arr (authRows.map layerAuthorityJson))
      -- lines of the input that were not read or missing-authority warnings
      if c.ws.warnings.isEmpty then j else j.setObjVal! "warnings" (jsonStrs c.ws.warnings)

/-- The rules each mapping rests on, for change detection. -/
def Run.evidenceJson (r : Run) : Json :=
  let c := r.a.ctx
  Json.mkObj [("mappings", Json.arr (r.a.decisions.map fun d =>
    Json.mkObj [("id", Json.str (shortHash s!"{c.label d.cand.src}|{c.label d.cand.dst}")),
                ("source", Json.str (c.label d.cand.src)), ("target", Json.str (c.label d.cand.dst)),
                ("status", Json.str d.status.name), ("relation", match d.rel with | some x => Json.str x.name | none => Json.null),
                ("hash", Json.str d.hash), ("basis", jsonStrs d.basis)]))]

/-! ## Markdown -/

/-- Where a rule came from, in the report's language. -/
def srcText (l : Lang) (src : String) : String :=
  match l with
  | .en => src
  | .ko =>
    if src == "the candidate mapping" then "검사한 후보 매핑"
    else if src.startsWith "mapping " then
      let parts := (src.drop 8).toString.splitOn " "
      match parts with
      | [a, r, b] => s!"매핑 {a} {((Rel.parse r).map Rel.nameKo).getD r} {b}"
      | _ => src
    else if src.startsWith "data of " then
      let rest := (src.drop 8).toString
      let onto := rest.splitOn " " |>.head!
      if (rest.splitOn "closed-world assumption").length > 1 then
        s!"{onto}의 데이터 (닫힌 세계 가정(CWA: 해당 온톨로지 데이터에 키가 없으면 소속되지 않은 것으로 간주))"
      else
        s!"{onto}의 데이터"
    else if src.startsWith "decisions (" then
      let onto := ((src.drop 11).toString.splitOn ")").head!
      s!"결정 파일 ({onto})"
    else src

def Run.t (r : Run) (en ko : String) : String := match r.lang with | .en => en | .ko => ko

def Run.itemMd (r : Run) (it : Item) : String := Id.run do
  let c := r.a.ctx
  let j := r.itemJson it
  let title := (jStr j "title").getD ""
  let mut s := s!"### {title}\n\n"
  if let some (x, y, rel) := it.mapping then
    s := s ++ r.t s!"Candidate: {c.relText .en x y rel} (from {", ".intercalate it.sources.toList})\n\n"
                  s!"후보: {c.relText .ko x y rel} (출처: {", ".intercalate it.sources.toList})\n\n"
  for cf in jArr (j.getObjValD "case") "facts" do
    let kind := (jStr (j.getObjValD "case") "kind").getD ""
    let label := if kind == "real" then r.t s!"Case (real data, id {it.case_.id})" s!"사례 (실제 데이터, id {it.case_.id})"
      else r.t "Case (virtual, built from the rules)" "사례 (규칙에서 만든 가상 사례)"
    s := s ++ s!"- {label}: {(jStr cf "sentence").getD ""}\n"
  for (v, idx) in it.verdicts.zipIdx do
    let vt := match v.verdict, v.infiniteModelPattern, r.lang with
      | "proved", _, .en => "proved" | "proved", _, .ko => "증명됨"
      | "refuted", _, .en => "does not follow" | "refuted", _, .ko => "따라 나오지 않음 (반증됨)"
      | "undecided", some p, .en => s!"undecided ({p.en})"
      | "undecided", some p, .ko => s!"미정 ({p.ko})"
      | "undecided", none, .en => "undecided" | "undecided", none, .ko => "미정"
      | "case in class", _, .en => "the case is in the class" | "case in class", _, .ko => "사례가 클래스에 속함"
      | "case not in class", _, .en => "the case is not in the class" | "case not in class", _, .ko => "사례가 클래스에 속하지 않음"
      | x, _, _ => x
    let scope := match v.scope, r.lang with
      | "all cases", .ko => "모든 경우에 성립"
      | "this data", .ko => "이 데이터에서 성립"
      | "rules near these terms", .ko => "이 용어 주변 규칙 기준"
      | s, .ko =>
        if s == scopeCwa then "닫힌 세계 가정(CWA: 해당 온톨로지 데이터에 키가 없으면 소속되지 않은 것으로 간주)"
        else s
      | x, _ => x
    let w := if v.where_ == "merged" then r.t "the merge" "병합" else v.where_
    let kTag := if r.verdictKernel.contains (it.id, idx) && (v.verdict == "refuted" || v.verdict == "proved") then
      r.t ", kernel proof" ", 커널 증명"
    else ""
    s := s ++ r.t s!"- Verdict in {w}: {vt}{if scope == "" then "" else s!", {scope}"}{kTag}\n" s!"- {w}의 판정: {vt}{if scope == "" then "" else s!", {scope}"}{kTag}\n"
    if let some why := v.undecidedWhy then s := s ++ s!"  - {undecidedText r.lang why}\n"
  s := s ++ r.t "- Rules behind it:\n" "- 원인이 된 규칙:\n"
  for rr in it.rules do
    s := s ++ s!"  - {c.ruleText r.lang rr.rule} ({srcText r.lang rr.src})\n"
  if it.minimality.proved then
    s := s ++ r.t "- Remove any one of these rules and this item goes away (Lean proof).\n"
                  "- 규칙 하나만 빼도 이 항목은 사라진다 (Lean 증명).\n"
  else if let some t := r.minimalityNote it then
    s := s ++ s!"- {t}\n"
  if !it.declaredBy.isEmpty then
    s := s ++ r.t s!"- Declared by: {", ".intercalate it.declaredBy.toList}\n" s!"- 선언한 곳: {", ".intercalate it.declaredBy.toList}\n"
  if !it.also.isEmpty then
    s := s ++ r.t s!"- Same cause: {", ".intercalate (it.also.toList.map fun (x, y) => s!"{c.disp x} / {c.disp y}")}\n"
                  s!"- 원인이 같은 항목: {", ".intercalate (it.also.toList.map fun (x, y) => s!"{c.disp x} / {c.disp y}")}\n"
  let lvl := r.itemLevel it
  s := s ++ r.t s!"- Level: {lvl}\n" s!"- 검증 수준: {if lvl == "kernel proof" then "커널 증명" else "실행 검사"}\n"
  s := s ++ r.t s!"- Action: {c.actionText .en it}\n\n" s!"- 처리: {c.actionText .ko it}\n\n"
  return s

/-- The schema review section, when the input has held or shadow facts. -/
def Run.schemaReviewMd (r : Run) : String := Id.run do
  let rv := r.review
  if rv.heldTotal == 0 && rv.shadowTotal == 0 then return ""
  let c := r.a.ctx
  let nm (i : Nat) : String := (c.term i).name
  let kernelN := (rv.judged.filter fun j => r.itemLevel j.item == "kernel proof").size
  let mut s := r.t "\n## Schema review\n\n" "\n## 스키마 점검\n\n"
  s := s ++ r.t s!"Held facts that break the schema: {rv.heldTotal}. Used: {rv.used}. Proved to break a rule: {rv.proved} ({rv.judged.size} proofs, {kernelN} checked by the kernel).\n\n"
                s!"스키마에 맞지 않아 보류된 사실 {rv.heldTotal}건 가운데 {rv.used}건을 썼고, {rv.proved}건이 규칙을 깬다는 것을 증명했다 (증명 {rv.judged.size}개, 커널 확인 {kernelN}개).\n\n"
  if rv.shadowTotal > 0 then
    s := s ++ r.t s!"Shadow (open) relations compared: {rv.shadowTotal}. Used: {rv.shadowUsed}. Proved to break a rule: {rv.shadowProved}. Blind spots detected: {rv.blindSpots.size}.\n\n"
                  s!"자유 추출(shadow) 대조 관계 {rv.shadowTotal}건 가운데 {rv.shadowUsed}건을 썼고, {rv.shadowProved}건이 규칙을 깬다는 것을 증명했다. 탐지된 사각지대: {rv.blindSpots.size}건.\n\n"
  if !rv.blindSpots.isEmpty then
    s := s ++ r.t "### Blind spots (shadow comparison)\n\n" "### 사각지대 (자유 추출 대조)\n\n"
    for b in rv.blindSpots do
      let sSrc := (b.schemaSource.map nm).getD "?"
      let sTgt := (b.schemaTarget.map nm).getD "?"
      let patTxt := match b.pattern, r.lang with
        | "reversed_direction", .en => "reversed direction"
        | "reversed_direction", .ko => "관계 방향 반전"
        | _, .en => "type mismatch"
        | _, .ko => "타입 불일치"
      s := s ++ r.t
        s!"- {b.onto}:{nm b.rel} ({patTxt}): schema says `{sSrc} -> {sTgt}`, shadow shows `{nm b.observedSource} -> {nm b.observedTarget}` ({b.supporting} supporting facts, {b.distinctQuotes} distinct quotes, {b.accepted} accepted)\n"
        s!"- {b.onto}:{nm b.rel} ({patTxt}): 스키마는 `{sSrc} -> {sTgt}`, 자유 추출은 `{nm b.observedSource} -> {nm b.observedTarget}` (지지 사실 {b.supporting}건, 서로 다른 인용 {b.distinctQuotes}건, 받아들인 사실 {b.accepted}건)\n"
      for q in b.quotes.extract 0 5 do
        s := s ++ s!"  - \"{q}\"\n"
    s := s ++ "\n"
  if !rv.rules.isEmpty then
    s := s ++ r.t "| Relation | End | Rule says | Breaking facts | Accepted facts | Types the breaking facts show | Proposal |\n|---|---|---|---:|---:|---|---|\n"
                  "| 관계 | 끝 | 규칙 | 깨는 사실 | 받아들인 사실 | 깨는 사실의 타입 | 제안 |\n|---|---|---|---:|---:|---|---|\n"
    for x in rv.rules do
      let seen := ", ".intercalate (x.seen.toList.map fun (t, n) => s!"{nm t} {n}")
      let prop := match x.proposal with | some t => nm t | none => "-"
      let side := if r.lang == .ko then (if x.side == "source" then "출발" else "도착") else x.side
      s := s ++ s!"| {x.onto}:{nm x.rel} | {side} | {nm x.ruleType} | {x.facts.size} | {x.accepted} | {seen} | {prop} |\n"
    s := s ++ "\n"
    for x in rv.rules do
      s := s ++ r.t s!"Quotes against {nm x.rel} {x.side} = {nm x.ruleType}:\n" s!"{nm x.rel} {if x.side == "source" then "출발" else "도착"} = {nm x.ruleType}을 깨는 인용문:\n"
      for j in x.facts.extract 0 5 do
        s := s ++ s!"- {j.h.src} -> {j.h.tgt}: \"{j.h.quote}\" ({j.h.at_})\n"
      if x.facts.size > 5 then s := s ++ r.t s!"- and {x.facts.size - 5} more\n" s!"- 외 {x.facts.size - 5}건\n"
      s := s ++ "\n"
  if rv.proposals.isEmpty then
    s := s ++ r.t "No rule to change: no rule is broken by two or more different facts that outnumber the facts it accepted.\n\n"
                  "바꿀 규칙이 없다. 서로 다른 사실 2건 이상이 깨면서 받아들인 사실보다 많은 규칙이 없다.\n\n"
  else
    s := s ++ r.t s!"Rules to change ({rv.proposals.size}):\n" s!"바꿀 규칙 ({rv.proposals.size}개):\n"
    for x in rv.proposals do
      let t := (x.proposal.map nm).getD ""
      s := s ++ r.t s!"- {x.onto}:{nm x.rel} {x.side}: {nm x.ruleType} -> {t} ({x.facts.size} facts against, {x.accepted} accepted)\n"
                    s!"- {x.onto}:{nm x.rel} {if x.side == "source" then "출발" else "도착"}: {nm x.ruleType} -> {t} (깨는 사실 {x.facts.size}건, 받아들인 사실 {x.accepted}건)\n"
    if !r.schemaFiles.isEmpty then
      s := s ++ r.t s!"\nRevised schema for `ontology-anything extract --schema`: {", ".intercalate (r.schemaFiles.toList.map (s!"`{·}`"))}\n\n"
                    s!"\n`ontology-anything extract --schema`에 넣을 고친 스키마: {", ".intercalate (r.schemaFiles.toList.map (s!"`{·}`"))}\n\n"
  if !rv.skipped.isEmpty then
    let mut reasons : Array (String × Nat) := #[]
    for (_, _, why) in rv.skipped do
      match reasons.findIdx? (·.1 == why) with
      | some i => reasons := reasons.modify i fun (w, n) => (w, n + 1)
      | none => reasons := reasons.push (why, 1)
    s := s ++ r.t s!"Held facts not used ({rv.skipped.size}): " s!"쓰지 못한 보류 사실 ({rv.skipped.size}건): "
    s := s ++ "; ".intercalate (reasons.toList.map fun (w, n) => s!"{w} ({n})") ++ "\n\n"
  return s

def fmtValidity (l : Lang) (vf vu : Option String) : String :=
  match vf, vu, l with
  | none, none, _ => ""
  | some a, some b, .en => s!" [{a} .. {b}]"
  | some a, some b, .ko => s!" [{a} ~ {b}]"
  | some a, none, .en => s!" [from {a}]"
  | some a, none, .ko => s!" [{a}부터]"
  | none, some b, .en => s!" [until {b}]"
  | none, some b, .ko => s!" [{b}까지]"

/-- Cross-source instance fact conflicts section, when any are detected. -/
def Run.factConflictsMd (r : Run) : String := Id.run do
  if r.factConflicts.isEmpty then return ""
  let mut s := r.t s!"\n## Fact conflicts ({r.factConflicts.size})\n\n"
                   s!"\n## 사실 충돌 ({r.factConflicts.size})\n\n"
  for fc in r.factConflicts do
    let kindTxt := match fc.kind, r.lang with
      | "relation", .en => "relation"
      | "relation", .ko => "관계"
      | _, .en => "attribute"
      | _, .ko => "속성"
    s := s ++ s!"### {fc.entityKey}: {fc.property} ({kindTxt}, {fc.cardinality})\n\n"
    for side in [fc.left, fc.right] do
      let src := if side.file.isEmpty then side.onto else s!"{side.onto} ({side.file})"
      let period := fmtValidity r.lang side.validFrom side.validUntil
      let quoteTxt := if side.quote.isEmpty then ""
        else r.t s!" (quote: \"{side.quote}\")" s!" (인용: \"{side.quote}\")"
      s := s ++ s!"- {src}: {side.value}{period}{quoteTxt}\n"
    s := s ++ "\n"
  return s

/-- Cases that break a constraint: missing or extra values, values of the
wrong class, datatype or list, and the like. -/
def Run.constraintViolationsMd (r : Run) : String := Id.run do
  let vs := r.constraintViolations
  let proved := r.closedWorld.filter fun src => r.cwKernel.contains src.listTheorem
  if vs.isEmpty then
    if proved.isEmpty then return ""
    let mut s := r.t "\n## Constraints kept\n\n" "\n## 지킨 제약\n\n"
    for src in proved do
      s := s ++ r.t s!"- {src.ontology} ({src.label}): every constraint is kept; the Lean kernel checked that the list of breaks is empty (`{src.listTheorem}`).\n"
                    s!"- {src.ontology} ({src.label}): 제약을 모두 지킨다. 위반 목록이 비었음을 Lean 커널이 확인했다(`{src.listTheorem}`).\n"
    return s ++ "\n"
  let mut s := r.t s!"\n## Constraint violations ({vs.size})\n\nThe data was checked as it is, against the constraints it must keep (SHACL shapes, required properties, counts). A constraint never fills in a missing value or a class.\n\n"
                   s!"\n## 제약 위반 ({vs.size})\n\n데이터를 있는 그대로 두고, 지켜야 하는 제약(SHACL 도형, 필수 속성, 개수)에 맞는지 보았다. 제약은 빠진 값이나 클래스를 채워 넣지 않는다.\n\n"
  for src in proved do
    s := s ++ r.t s!"The Lean kernel checked the whole list of {src.ontology} ({src.label}): {src.located.length} break{if src.located.length == 1 then "" else "s"}, none missing and none extra (`{src.listTheorem}`), each at the node and path shown below.\n\n"
                  s!"{src.ontology} ({src.label})의 위반 목록 전체를 Lean 커널이 확인했다. {src.located.length}건이고, 빠진 것도 더 들어간 것도 없으며(`{src.listTheorem}`), 각 위반은 아래 적은 노드와 경로에서 났다.\n\n"
  let shown := vs.toList.take 50
  for v in shown do
    let what := match v.kind, r.lang with
      | "min_count", .en => "too few values" | "min_count", .ko => "값이 모자람"
      | "max_count", .en => "too many values" | "max_count", .ko => "값이 너무 많음"
      | "class", .en => "a value of another class" | "class", .ko => "다른 클래스의 값"
      | "datatype", .en => "a value of another datatype" | "datatype", .ko => "다른 자료형의 값"
      | "in", .en => "a value outside the allowed list" | "in", .ko => "허용 목록 밖의 값"
      | "has_value", .en => "a required value is missing" | "has_value", .ko => "있어야 할 값이 없음"
      | "node_kind", .en => "a value of another node kind" | "node_kind", .ko => "다른 종류의 노드"
      | k, _ => k.replace "_" " "
    let path := if v.path.isEmpty then "" else s!" {v.path}"
    let value := match v.value with | some x => r.t s!", value {x}" s!", 값 {x}" | none => ""
    let src := if v.file.isEmpty then v.ontology else s!"{v.ontology} ({v.file})"
    s := s ++ s!"- {src}: {v.focus}{path}: {what}{value}. " ++ r.t s!"Rule: {v.ruleSource}\n" s!"규칙: {v.ruleSource}\n"
  if vs.size > shown.length then
    s := s ++ r.t s!"- ... {vs.size - shown.length} more in report.json\n" s!"- ... 나머지 {vs.size - shown.length}건은 report.json에 있다\n"
  return s ++ "\n"

def fmtAuthority (auth : Authority) : String :=
  let ver := if auth.version.isEmpty then "" else s!" (version {auth.version})"
  let qt := if auth.quote.isEmpty then "" else s!" — \"{auth.quote}\""
  s!"{auth.source}{ver}{qt}"

def Run.rejectedAiDecisionsMd (r : Run) : String := Id.run do
  let rej := r.a.ctx.ws.rejectedAiDecisions
  if rej.isEmpty then return ""
  let mut s := r.t s!"\n## Rejected AI decisions ({rej.size})\n\n"
                   s!"\n## 거절된 AI 결정 ({rej.size})\n\n"
  for d in rej do
    s := s ++ s!"- [{d.kind}] `{d.target}` ({d.file}, by `{d.by_}`): {d.reason}\n"
  return s ++ "\n"

def Run.layerAuthoritiesMd (r : Run) : String := Id.run do
  let rows := r.layerAuthorityRows
  if rows.isEmpty then return ""
  let mut s := r.t s!"\n## Layer authorities ({rows.size})\n\n"
                   s!"\n## 권위 문서 근거 ({rows.size})\n\n"
  for row in rows do
    s := s ++ s!"- [{row.kind}] `{row.target}`: {fmtAuthority row.authority}\n"
  return s ++ "\n"

def Run.consistencyMd (r : Run) : String := Id.run do
  if r.consistency.isEmpty then return ""
  let mut s := r.t "\n## Consistency\n\n" "\n## 무모순성\n\n"
  s := s ++ r.t "| Target | Rules | Components | Scope | Level |\n|---|---:|---:|---|---|\n"
                "| 대상 | 규칙 | 연결 컴포넌트 | 스코프 | 검증 수준 |\n|---|---:|---:|---|---|\n"
  for cp in r.consistency do
    let total := cp.components.size
    let checked := (cp.components.filter (·.kernelVerified)).size
    let allChecked := total > 0 && checked == total
    let targetDisp := if cp.target == "merged" then r.t "merged" "병합" else cp.target
    let scopeTxt := match cp.scope, r.lang with
      | "connected_components", .en => s!"connected components ({checked} of {total} verified)"
      | "connected_components", .ko => s!"연결 컴포넌트 분리 ({total}개 중 {checked}개 검증)"
      | _, .en => "full rule set"
      | _, .ko => "전체 규칙 집합"
    let infPats := cp.components.filterMap (·.infiniteModelPattern)
    let lvlTxt := if allChecked then r.t "kernel proof" "커널 증명"
      else if !infPats.isEmpty then r.t "infinite-model-only rule pattern detected" "무한 모델만 허용하는 규칙 패턴 감지"
      else r.t "execution check" "실행 검사"
    s := s ++ s!"| {targetDisp} | {cp.ruleCount} | {checked}/{total} | {scopeTxt} | {lvlTxt} |\n"
  let mut infNotes : Array String := #[]
  for cp in r.consistency do
    let targetDisp := if cp.target == "merged" then r.t "merged" "병합" else cp.target
    for comp in cp.components do
      if let some p := comp.infiniteModelPattern then
        let msg := match r.lang with | .en => p.en | .ko => p.ko
        infNotes := infNotes.push s!"- {targetDisp} (component {comp.index}): {msg}\n"
  if !infNotes.isEmpty then
    s := s ++ "\n" ++ "".intercalate infNotes.toList
  return s ++ "\n"

def Run.markdownHead (r : Run) : String := Id.run do
  let a := r.a
  let c := a.ctx
  let conn := a.conn
  let mut s := r.t "# Meta Ontology report\n\n" "# Meta Ontology 보고서\n\n"
  s := s ++ r.t s!"**Connection** {pct conn.connected conn.concepts} of {conn.concepts} concepts (same: {pct conn.viaSame conn.concepts}, through a broader concept: {pct conn.viaBroader conn.concepts})  \n"
                s!"**연결률** 개념 {conn.concepts}개 중 {pct conn.connected conn.concepts} ('같다'로: {pct conn.viaSame conn.concepts}, 더 넓은 개념을 거쳐: {pct conn.viaBroader conn.concepts})  \n"
  s := s ++ r.t s!"**Residual** {pct a.residualCount a.considered} ({a.residualCount} of {a.considered} candidates)  \n"
                s!"**잔여율** {pct a.residualCount a.considered} (후보 {a.considered}개 중 {a.residualCount}개)  \n"
  s := s ++ r.t s!"**Status** match {a.count .matched}, difference {a.count .difference}, conflict {a.count .conflict}, unconfirmed {a.count .unconfirmed}, discarded {a.count .discarded}\n\n"
                s!"**상태** 일치 {a.count .matched}, 차이 확인 {a.count .difference}, 충돌 {a.count .conflict}, 미확인 {a.count .unconfirmed}, 버림 {a.count .discarded}\n\n"
  let conflicts := r.items.filter (·.status == .conflict)
  s := s ++ r.t s!"## Conflicts ({conflicts.size})\n\n" s!"## 충돌 ({conflicts.size})\n\n"
  if conflicts.isEmpty then s := s ++ r.t "None.\n\n" "없다.\n\n"
  for it in conflicts do s := s ++ r.itemMd it
  let resid := a.decisions.filter (·.residual)
  s := s ++ r.t s!"## Residual ({resid.size})\n\n" s!"## 잔여 ({resid.size})\n\n"
  if resid.isEmpty then s := s ++ r.t "None.\n\n" "없다.\n\n"
  for d in resid do
    let why := match d.reason, r.lang with
      | "symmetric", .en => s!"swapping it with {(d.twin.map c.disp).getD "another concept"} keeps every rule, and no data or definition tells them apart"
      | "symmetric", .ko => s!"{q ((d.twin.map c.disp).getD "다른 개념")}와 서로 바꿔도 규칙이 모두 그대로이고, 데이터와 정의문으로도 가를 수 없다"
      | "name_shared_in_one_ontology", .en => "another class of the same ontology has this name too, so the name does not tell which one is meant"
      | "name_shared_in_one_ontology", .ko => "같은 온톨로지의 다른 클래스도 이 이름을 써서, 이름만으로는 어느 쪽인지 가릴 수 없다"
      | _, .en => "the data and the definitions point different ways"
      | _, .ko => "데이터 근거와 정의문 근거가 엇갈린다"
    s := s ++ s!"- {c.relText r.lang d.cand.src d.cand.dst d.cand.rel}: {why}\n"
  if !resid.isEmpty then
    s := s ++ r.t "\nTo decide one, put a case or a declaration in `decisions/`.\n\n" "\n정하려면 `decisions/`에 사례 한 건이나 선언 한 줄을 넣는다.\n\n"
  let diffs := r.items.filter (·.status == .difference)
  s := s ++ r.t s!"## Differences ({diffs.size})\n\n" s!"## 차이 확인 ({diffs.size})\n\n"
  for it in diffs do s := s ++ r.itemMd it
  let matched := a.decisions.filter (·.status == .matched)
  s := s ++ r.t s!"## Matches ({matched.size})\n\n" s!"## 일치 ({matched.size})\n\n"
  for d in matched do
    let (n, m) := d.power.getD (0, 0)
    s := s ++ r.t s!"- {c.relText .en d.cand.src d.cand.dst .same}: check power {n} of {m} wrong substitutes caught, {d.scope}\n"
                  s!"- {c.relText .ko d.cand.src d.cand.dst .same}: 검사력 틀린 대체 {m}개 중 {n}개 걸림, {if d.scope == "this data" then "이 데이터에서 성립" else "모든 경우에 성립"}\n"
  let rivals := a.decisions.filter (·.reason == "indistinguishable")
  if !rivals.isEmpty then
    s := s ++ r.t s!"\n## Not told apart from a rival ({rivals.size})\n\n" s!"\n## 경쟁 클래스와 가르지 못함 ({rivals.size})\n\n"
    for d in rivals do
      let (t, onTarget) := d.rival.getD (d.cand.dst, true)
      let side := if onTarget then d.cand.dst else d.cand.src
      s := s ++ r.t s!"- {c.relText .en d.cand.src d.cand.dst .same}: {c.disp t} holds the same cases as {c.disp side} and every check accepts it in its place, so this is unconfirmed. One case in one of the two and not the other, in `decisions/`, decides it.\n"
                    s!"- {c.relText .ko d.cand.src d.cand.dst .same}: {q (c.disp t)}도 {q (c.disp side)}와 사례가 같고 그 자리에 넣어도 모든 검사를 통과해 미확인이다. 둘 중 한쪽에만 있는 사례 한 건을 `decisions/`에 넣으면 정해진다.\n"
  let notIndep := a.decisions.filter (·.reason == "cases_not_independent")
  if !notIndep.isEmpty then
    s := s ++ r.t s!"\n## Backed only by AI-typed cases ({notIndep.size})\n\n" s!"\n## AI가 붙인 사례만 받침 ({notIndep.size})\n\n"
    for d in notIndep do
      let side (onTarget : Bool) := c.disp (if onTarget then d.cand.dst else d.cand.src)
      let (en, ko) : String × String := match d.indep with
        | some .noOtherGround => ("only the cases propose it", "사례 말고는 이 매핑을 낸 근거가 없다")
        | some (.rival t) =>
          let u := (d.sameCases.map (c.disp ·.1)).getD "another class"
          (s!"{u} holds the same cases as {side t} and passes every check in its place",
           s!"{q u}도 {q (side t)}와 사례가 같고 그 자리에서 모든 검사를 통과한다")
        | some (.noNeighbourRefuted t) =>
          (s!"the cases refute no parent, child or sibling of {side t}",
           s!"사례가 {q (side t)}의 부모, 자식, 형제를 하나도 반박하지 않는다")
        | none => ("", "")
      s := s ++ r.t s!"- {c.relText .en d.cand.src d.cand.dst .same}: an AI typed the cases, so they test this mapping but cannot ground it, and {en}. One thing a person puts in both classes (`decisions/`), or a person's line for the mapping, decides it.\n"
                    s!"- {c.relText .ko d.cand.src d.cand.dst .same}: 사례를 AI가 붙였으니 사례는 이 매핑을 시험할 뿐 받치지 못하는데, {ko}. 사람이 한 사물을 두 클래스에 함께 넣거나(`decisions/`) 이 매핑을 한 줄로 정하면 결정된다.\n"
  let aiDis := a.decisions.filter (·.reason == "ai_cases_disagree")
  if !aiDis.isEmpty then
    s := s ++ r.t s!"\n## Downgraded only by AI-typed cases ({aiDis.size})\n\n" s!"\n## AI가 붙인 사례만 내림 ({aiDis.size})\n\n"
    for d in aiDis do
      let e := d.cand.data
      let (en, ko) : String × String := match d.aiSuggest with
        | some (some x) => (s!"they suggest {c.relText .en d.cand.src d.cand.dst x}", s!"사례대로면 {c.relText .ko d.cand.src d.cand.dst x}")
        | _ => ("they share no thing", "두 클래스에 함께 든 사물이 없다")
      s := s ++ r.t s!"- {c.relText .en d.cand.src d.cand.dst .same}: an AI typed the cases, so they test this mapping but cannot downgrade it ({e.onlyX} only in {c.disp d.cand.src}, {e.onlyY} only in {c.disp d.cand.dst}, {e.both} in both; {en}). One case a person types, or a person's line for the mapping in `decisions/`, decides it.\n"
                    s!"- {c.relText .ko d.cand.src d.cand.dst .same}: 사례를 AI가 붙였으니 사례는 이 매핑을 시험할 뿐 내리지 못한다({q (c.disp d.cand.src)}에만 {e.onlyX}건, {q (c.disp d.cand.dst)}에만 {e.onlyY}건, 둘 다 {e.both}건. {ko}). 사람이 사례 한 건을 붙이거나 `decisions/`에 이 매핑을 한 줄로 정하면 결정된다.\n"
  let others := r.items.filter fun it => (it.status == .discarded || it.status == .unconfirmed) && it.kind != .heldFact
  if !others.isEmpty then
    s := s ++ r.t s!"\n## Discarded and other findings ({others.size})\n\n" s!"\n## 버린 후보와 그 밖의 발견 ({others.size})\n\n"
    for it in others do s := s ++ r.itemMd it
  s := s ++ r.schemaReviewMd
  s := s ++ r.factConflictsMd
  s := s ++ r.constraintViolationsMd
  s := s ++ r.rejectedAiDecisionsMd
  s := s ++ r.layerAuthoritiesMd
  s := s ++ r.consistencyMd
  s := s ++ r.t "\n## Reading\n\n| Ontology | Style | Terms | External terms | Rules | Unread | Declarations | Cases |\n|---|---|---:|---:|---:|---:|---:|---:|\n"
                "\n## 읽기\n\n| 온톨로지 | 표기 | 용어 | 외부 용어 | 규칙 | 못 읽음 | 선언 | 사례 |\n|---|---|---:|---:|---:|---:|---:|---:|\n"
  for o in c.ws.ontos do
    s := s ++ s!"| {o.title}{if o.version == "" then "" else s!" {o.version}"} | {o.style} | {o.terms.size} | {(o.externalIn c.ws.sig.isAux).size} | {o.rules.size} | {o.unread.size} | {o.decls.size} | {o.cases.size} |\n"
  s := s ++ "\n"
  for o in c.ws.ontos do
    if o.unreadFiles.isEmpty then continue
    s := s ++ r.t s!"Files not read in {o.name} ({o.unreadFiles.size}): " s!"{o.name}에서 읽지 못한 파일 ({o.unreadFiles.size}개): "
    s := s ++ "; ".intercalate o.unreadFiles.toList ++ "\n\n"
  for o in c.ws.ontos do
    if o.unread.isEmpty then continue
    s := s ++ r.t s!"Unread in {o.name} ({o.unread.size}): " s!"{o.name}에서 못 읽은 규칙 ({o.unread.size}개): "
    s := s ++ "; ".intercalate (o.unread.toList.take 12) ++ (if o.unread.size > 12 then " ..." else "") ++ "\n\n"
  if !c.ws.warnings.isEmpty then
    s := s ++ r.t s!"Warnings ({c.ws.warnings.size}): " s!"경고 ({c.ws.warnings.size}개): "
    s := s ++ "; ".intercalate (c.ws.warnings.toList.take 12) ++ (if c.ws.warnings.size > 12 then " ..." else "") ++ "\n\n"
  let j := r.json
  let dj := j.getObjValD "declarations"
  s := s ++ r.t s!"Declarations between the loaded ontologies: {(dj.getObjValAs? Nat "between_loaded").toOption.getD 0}, made by both sides: {(dj.getObjValAs? Nat "both_sides").toOption.getD 0}, by one side only: {(dj.getObjValAs? Nat "one_side").toOption.getD 0}. Declarations pointing outside: {a.external.size}.\n\n"
                s!"불러온 온톨로지 사이의 선언 {(dj.getObjValAs? Nat "between_loaded").toOption.getD 0}건 가운데 양쪽이 모두 한 것 {(dj.getObjValAs? Nat "both_sides").toOption.getD 0}건, 한쪽만 한 것 {(dj.getObjValAs? Nat "one_side").toOption.getD 0}건. 바깥을 가리키는 선언 {a.external.size}건.\n\n"
  if !a.spellings.isEmpty then
    s := s ++ r.t s!"Addresses read as one ({a.spellings.size}):\n" s!"하나로 묶은 주소 ({a.spellings.size}건):\n"
    for (w, rd, o) in a.spellings.toList.take 20 do
      s := s ++ s!"- {w} ({o}) = {rd}\n"
    s := s ++ "\n"
  if !a.lost.isEmpty then
    s := s ++ r.t "## Distinctions lost on the way up\n\n" "## 위로 올라가며 잃는 구분\n\n"
    for (z, xs) in a.lost do
      s := s ++ r.t s!"- {z} holds {", ".intercalate xs.toList}; a question moved through it gets a wider answer.\n"
                    s!"- {q z} 아래로 {", ".intercalate (xs.toList.map q)}가 합쳐진다. 이 길로 옮긴 질문은 답이 넓어진다.\n"
    s := s ++ "\n"
  return s

/-- The changes section of `report.md`: one line per changed verdict, with the
changed files that caused it (`caused_by`). Empty without changes. -/
def changesMarkdown (lang : Lang) (changes : Array Json) : String := Id.run do
  if changes.isEmpty then return ""
  let t (en ko : String) : String := match lang with | .en => en | .ko => ko
  let mut s := t s!"## Changes since the baseline ({changes.size})\n\n" s!"## 기준 실행 뒤 달라진 판정 ({changes.size})\n\n"
  for ch in changes do
    let cb := ch.getObjValD "caused_by"
    let files := (jArr cb "files").filterMap fun f => jStr f "path"
    let nA := (cb.getObjValAs? Nat "rules_added").toOption.getD 0
    let nR := (cb.getObjValAs? Nat "rules_removed").toOption.getD 0
    let why := if files.isEmpty then t "No file of its group changed." "그룹의 파일은 그대로다."
      else t s!"Changed files: {", ".intercalate files.toList} (rules +{nA} -{nR})." s!"변경 파일: {", ".intercalate files.toList} (규칙 +{nA} -{nR})."
    s := s ++ s!"- {(jStr ch "mapping").getD ""}: {(jStr ch "before").getD ""} / {(jStr ch "after").getD ""}. {(jStr ch "cause").getD ""} {why}\n"
  return s ++ "\n"

/-- The end of `report.md`, after the changes section. -/
def Run.markdownTail (r : Run) : String :=
  if r.kernelNote != "" then
    if r.kernelProved + r.kernelRefuted + r.kernelConsistent + r.minimalityCount + r.cwKernel.size > 0 then
      r.t s!"Some kernel proofs failed ({r.kernelNote}); those items stay at the execution check level.\n"
          s!"일부 커널 증명이 실패했다 ({r.kernelNote}). 실패한 항목은 실행 검사 수준으로 남겼다.\n"
    else
      r.t s!"Kernel proofs were not run ({r.kernelNote}); proved items show the execution check level.\n"
          s!"커널 증명을 돌리지 못했다 ({r.kernelNote}). 증명된 항목은 실행 검사 수준으로 표시했다.\n"
  else ""

/-- `report.md`: the head, the changes since the baseline, the tail. -/
def Run.markdown (r : Run) : String :=
  r.markdownHead ++ changesMarkdown r.lang r.changes ++ r.markdownTail

/-- One ontology's report, in its own terms. -/
def Run.ontologyMarkdown (r : Run) (o : String) : String := Id.run do
  let a := r.a
  let c := a.ctx
  let mut s := r.t s!"# {o}: mappings and findings\n\n" s!"# {o}: 매핑과 발견\n\n"
  let mine := a.decisions.filter fun d => c.ontoOfTerm d.cand.src == o || c.ontoOfTerm d.cand.dst == o
  for d in mine do
    if d.status == .discarded then continue
    let (x, y, rel) := if c.ontoOfTerm d.cand.src == o then (d.cand.src, d.cand.dst, d.rel.getD d.cand.rel)
      else (d.cand.dst, d.cand.src, (d.rel.getD d.cand.rel).flip)
    let stName := match d.status, r.lang with
      | .matched, .ko => "일치" | .difference, .ko => "차이 확인" | .conflict, .ko => "충돌"
      | .unconfirmed, .ko => if d.residual then "잔여" else "미확인" | .discarded, .ko => "버림"
      | st, .en => if d.residual then "residual" else st.name
    s := s ++ s!"- {(c.term x).name}: {c.relText r.lang x y rel} ({stName})\n"
  s := s ++ "\n"
  for it in r.items do
    if it.ontos.contains o then s := s ++ r.itemMd it
  return s

/-! ## Changes against a baseline -/

/-- Canonical rule fingerprint string for rule-level diffing. -/
def ruleFingerprint (c : Ctx) (rr : RuleRec) : String :=
  s!"{rr.src}|{c.ruleText .en rr.rule}"

/-- Build per-ontology rule fingerprints for `evidence.json`. -/
def ontologyRulesJson (c : Ctx) : Json :=
  Json.mkObj (c.ws.ontos.toList.map fun o =>
    let fps := (o.rules.map (ruleFingerprint c)).qsort (· < ·)
    (o.name, jsonStrs fps))

/-- The ontologies each ontology is checked together with: two are in one
group when a candidate mapping joins them (connected components). -/
def Run.ontoGroups (r : Run) : Std.HashMap String Nat := Id.run do
  let c := r.a.ctx
  let names := c.ws.ontos.map (·.name)
  let mut parent : Std.HashMap String String := {}
  for n in names do parent := parent.insert n n
  let find (p : Std.HashMap String String) (x : String) : String := Id.run do
    let mut y := x
    for _ in [0:names.size + 1] do
      let z := p.getD y y
      if z == y then break
      y := z
    return y
  for d in r.a.decisions do
    let a := find parent (c.ontoOfTerm d.cand.src)
    let b := find parent (c.ontoOfTerm d.cand.dst)
    if a != b then parent := parent.insert (max a b) (min a b)
  let mut out : Std.HashMap String Nat := {}
  let mut ids : Std.HashMap String Nat := {}
  for n in names do
    let root := find parent n
    let i := ids.getD root ids.size
    ids := ids.insert root i
    out := out.insert n i
  return out

/-- The ontology a file of the working folder belongs to, or `""` for a file
of the whole folder (mappings, decisions). -/
def Run.ontoOfFile (r : Run) : String → String := Id.run do
  let c := r.a.ctx
  let mut m : Std.HashMap String String := {}
  for o in c.ws.ontos do
    for f in o.files do m := m.insert (relPath c.ws.root f) o.name
  let names := c.ws.ontos.map (·.name)
  return fun f => match m.get? f with
    | some o => o
    | none =>
      let parts := f.splitOn "/"
      if (parts[0]? == some "ontologies" || parts[0]? == some "layers") && parts.length > 2 then parts[1]!
      else (names.find? fun n => f.startsWith s!"{n}.").getD ""

/-- Why a verdict changed (issue #115): the changed files of the folder its
verdict can depend on (the files of the ontologies in its group, and the files
of the whole folder: mappings, decisions), each with its SHA-256 in the
baseline and now (`Preserve.sourceChanges`), and the rules those ontologies
gained and lost (`Preserve.diffFast` over the rule fingerprints). -/
def Run.causedBy (r : Run) (base : Json) (baseEvidence : Option Json) (group : Std.HashMap String Nat)
    (ontoOf : String → String) (os od : String) : Json := Id.run do
  let c := r.a.ctx
  let g := group.get? os
  let gd := group.get? od
  let inGroup (o : String) : Bool := o == "" || (g.isSome && group.get? o == g) || (gd.isSome && group.get? o == gd) || o == os || o == od
  let was := fingerprintsOf (base.getObjValD "sources")
  let now := (c.ws.sources.map fun x => (x.file, x.sha256)).toList
  let changes := (Preserve.sourceChanges was now).filter fun ch => inGroup (ontoOf ch.file)
  let files := changes.toArray.map fun ch => match ch with
    | .changed f w n => Json.mkObj [("path", Json.str f), ("old_sha256", Json.str w), ("new_sha256", Json.str n)]
    | .removed f w => Json.mkObj [("path", Json.str f), ("old_sha256", Json.str w), ("new_sha256", Json.null)]
    | .added f n => Json.mkObj [("path", Json.str f), ("old_sha256", Json.null), ("new_sha256", Json.str n)]
  let oldRules := match baseEvidence with
    | some ev => ev.getObjValD "ontology_rules"
    | none => .null
  let mut added : Array String := #[]
  let mut removed : Array String := #[]
  for o in c.ws.ontos do
    if o.name == "" || !inGroup o.name then continue
    let p := Preserve.diffFast (jStrs oldRules o.name).toList (o.rules.map (ruleFingerprint c)).toList
    added := added ++ p.add.toArray
    removed := removed ++ p.del.toArray
  let addedS := added.qsort (· < ·)
  let removedS := removed.qsort (· < ·)
  return Json.mkObj [("files", Json.arr files),
    ("rules_added", Json.num addedS.size), ("rules_removed", Json.num removedS.size),
    ("added", jsonStrs (addedS.extract 0 20)), ("removed", jsonStrs (removedS.extract 0 20))]

/-- Compare the union in label order. A missing side is JSON null. -/
def mappingPairs (base : Json) (current : Array Json) : Array (String × Json × Json) := Id.run do
  let mut pairs : Std.HashMap String (Json × Json) := {}
  let key (m : Json) := s!"{(jStr m "source").getD ""}|{(jStr m "target").getD ""}"
  for m in jArr base "mappings" do pairs := pairs.insert (key m) (m, .null)
  for m in current do
    let k := key m
    pairs := pairs.insert k ((pairs.getD k (.null, .null)).1, m)
  return pairs.toArray.qsort (fun a b => a.1 < b.1)

def mappingVerdict (m : Json) : String :=
  if m == .null then "absent"
  else s!"{(jStr m "status").getD ""} {(jStr m "relation").getD ""}"

def changesAgainst (r : Run) (base : Json) (baseEvidence : Option Json) : Array Json := Id.run do
  let c := r.a.ctx
  let mut oldBasis : Std.HashMap String (Array String) := {}
  if let some ev := baseEvidence then
    for m in jArr ev "mappings" do
      oldBasis := oldBasis.insert s!"{(jStr m "source").getD ""}|{(jStr m "target").getD ""}" (jStrs m "basis")
  let group := r.ontoGroups
  let ontoOf := r.ontoOfFile
  let mut out : Array Json := #[]
  let mut bases : Std.HashMap String (Array String) := {}
  for d in r.a.decisions do
    bases := bases.insert s!"{c.label d.cand.src}|{c.label d.cand.dst}" d.basis
  for (key, was, now) in mappingPairs base (r.a.decisions.map fun d => Json.mkObj (r.mappingComparisonFields d)) do
    let before := mappingVerdict was
    let after := mappingVerdict now
    if before == after then continue
    let basis := bases.getD key #[]
    let added := basis.filter fun b => !((oldBasis.getD key #[]).contains b)
    let removed := (oldBasis.getD key #[]).filter fun b => !basis.contains b
    let cause := if was == .null then r.t "Mapping added." "매핑이 추가됐다."
      else if now == .null then r.t "Mapping removed." "매핑이 삭제됐다."
      else if jStr was "evidence_hash" == jStr now "evidence_hash" then
        r.t "The evidence hash is unchanged." "근거 지문은 그대로다."
      else r.t s!"Its evidence changed: added {added.size}, removed {removed.size}." s!"근거가 바뀌었다: 추가 {added.size}, 삭제 {removed.size}."
    let row := if now == .null then was else now
    let onto (field : String) := (((jStr row field).getD "").splitOn ":").head!
    let cb := r.causedBy base baseEvidence group ontoOf (onto "source") (onto "target")
    out := out.push (Json.mkObj [("mapping", Json.str key), ("before", Json.str before), ("after", Json.str after),
      ("cause", Json.str cause), ("added", jsonStrs (added.extract 0 10)), ("removed", jsonStrs (removed.extract 0 10)),
      ("caused_by", cb)])
  return out

end MetaOntology
