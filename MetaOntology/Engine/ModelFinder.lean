import MetaOntology.Logic.Judge
import Std.Data.HashMap
import Std.Data.HashSet

/-!
# Finite Model Finder (SAT-based) and Infinite-Model Pattern Detector

Encodes a finite domain of size `k = 1, 2, 3, ...` plus any literals mentioned in
the rule set into a propositional CNF formula, solves it via a built-in pure Lean
DPLL/CDCL SAT solver (or an optional external SAT/SMT solver such as `cadical` or
`z3` via DIMACS CNF), and decodes the model into a `FinModel`.

**Trust boundary**: Every candidate `FinModel` produced by either the built-in or
an external solver MUST pass `FinModel.checkAll rules` (and `FinModel.violates c`
when refuting a claim) before being accepted. Soundness therefore relies solely
on `checkAll_sound` / `violates_sound` / `witness_consistent` / `refuted_sound'`.
-/

namespace MetaOntology

/-! ## Trust Boundary -/

/-- Trust boundary for refutation: accept a candidate model only if the verified
checker confirms it satisfies all rules and violates the claim. -/
def verifyCountermodel (rules : List Rule) (c : Claim) (m : FinModel) : Option FinModel :=
  if m.checkAll rules && m.violates c then some m else none

/-- Trust boundary for consistency: accept a candidate model only if the verified
checker confirms it satisfies all rules. -/
def verifyConsistentModel (rules : List Rule) (m : FinModel) : Option FinModel :=
  if m.checkAll rules then some m else none

/-! ## Propositional CNF & Built-in DPLL/CDCL SAT Solver -/

/-- Propositional formula in Conjunctive Normal Form (1-indexed variables;
positive `v` is `x_v`, negative `-v` is `¬x_v`). -/
structure SatCnf where
  numVars : Nat := 0
  clauses : Array (Array Int) := #[]
  deriving Repr, Inhabited

/-- Incremental builder for `SatCnf`. -/
structure CnfBuilder where
  numVars : Nat := 0
  clauses : Array (Array Int) := #[]
  unsat : Bool := false
  deriving Inhabited

namespace CnfBuilder

def freshVar (b : CnfBuilder) : Int × CnfBuilder :=
  let v := b.numVars + 1
  (Int.ofNat v, { b with numVars := v })

def addClause (b : CnfBuilder) (lits : Array Int) : CnfBuilder := Id.run do
  if b.unsat then return b
  -- simplify duplicates and tautologies
  let mut out : Array Int := #[]
  let mut taut := false
  for l in lits do
    if out.contains (-l) then
      taut := true
      break
    if !out.contains l then
      out := out.push l
  if taut then return b
  else if out.isEmpty then return { b with unsat := true, clauses := b.clauses.push #[] }
  else return { b with clauses := b.clauses.push out }

/-- Encode `gate → (at most n of xs are true)` using pairwise or Sinz sequential counter. -/
def addCondAtMost (b : CnfBuilder) (gate : Option Int) (n : Nat) (xs : Array Int) : CnfBuilder := Id.run do
  let m := xs.size
  if n >= m then return b
  let gPrefix : Array Int := match gate with | some g => #[-g] | none => #[]
  if n == 0 then
    let mut b := b
    for x in xs do
      b := b.addClause (gPrefix.push (-x))
    return b
  if n == 1 && m <= 8 then
    let mut b := b
    for i in [0:m] do
      for j in [i + 1 : m] do
        b := b.addClause (gPrefix ++ #[-xs[i]!, -xs[j]!])
    return b
  -- Sinz sequential counter: s[i][j] means among xs[0..i], at least j+1 are true
  let mut b := b
  let mut s : Array (Array Int) := #[]
  for _ in [0:m] do
    let mut row : Array Int := #[]
    for _ in [0:n] do
      let (v, b') := b.freshVar
      b := b'
      row := row.push v
    s := s.push row
  -- i = 0
  b := b.addClause #[-xs[0]!, s[0]![0]!]
  for j in [1:n] do
    b := b.addClause #[-s[0]![j]!]
  -- i = 1 .. m - 1
  for i in [1:m] do
    b := b.addClause #[-xs[i]!, s[i]![0]!]
    b := b.addClause #[-s[i - 1]![0]!, s[i]![0]!]
    for j in [1:n] do
      b := b.addClause #[-xs[i]!, -s[i - 1]![j - 1]!, s[i]![j]!]
      b := b.addClause #[-s[i - 1]![j]!, s[i]![j]!]
    -- overflow guard: gate → ¬(xs[i] ∧ s[i-1][n-1])
    b := b.addClause (gPrefix ++ #[-xs[i]!, -s[i - 1]![n - 1]!])
  return b

/-- Encode `gate → (at least n of xs are true)`. -/
def addCondAtLeast (b : CnfBuilder) (gate : Option Int) (n : Nat) (xs : Array Int) : CnfBuilder :=
  if n == 0 then b
  else if n > xs.size then
    match gate with
    | some g => b.addClause #[-g]
    | none => b.addClause #[]
  else if n == 1 then
    match gate with
    | some g => b.addClause (#[-g] ++ xs)
    | none => b.addClause xs
  else
    b.addCondAtMost gate (xs.size - n) (xs.map (-·))

def build (b : CnfBuilder) : SatCnf :=
  { numVars := b.numVars, clauses := b.clauses }

end CnfBuilder

namespace SatSolver

private def litVar (l : Int) : Nat := l.natAbs

/-- Assignment value: 0 = unassigned, 1 = true, 2 = false. -/
private def evalLit (assign : Array UInt8) (l : Int) : UInt8 :=
  let v := assign.getD (litVar l) 0
  if v == 0 then 0
  else if l > 0 then v
  else if v == 1 then 2 else 1

private def setLit (assign : Array UInt8) (l : Int) : Array UInt8 :=
  let idx := litVar l
  if idx < assign.size then
    assign.set! idx (if l > 0 then 1 else 2)
  else assign

private def clearLit (assign : Array UInt8) (l : Int) : Array UInt8 :=
  let idx := litVar l
  if idx < assign.size then assign.set! idx 0 else assign

/-- Pure Lean iterative DPLL/CDCL SAT solver with occurrence-list unit
propagation, conflict-driven nogood learning, and MOMS branching. -/
def solve (cnf : SatCnf) (maxConflicts : Nat := 10000) : Option (Array Bool) := Id.run do
  let n := cnf.numVars
  let mut clauses := cnf.clauses
  for cl in clauses do
    if cl.isEmpty then return none

  -- Occurrence lists: posOcc[v] holds clauses containing +v, negOcc[v] holds clauses containing -v
  let mut posOcc : Array (Array Nat) := Array.replicate (n + 1) #[]
  let mut negOcc : Array (Array Nat) := Array.replicate (n + 1) #[]
  let mut initUnits : Array Int := #[]
  for ci in [0:clauses.size] do
    let cl := clauses[ci]!
    if cl.size == 1 then
      initUnits := initUnits.push cl[0]!
    for l in cl do
      let v := litVar l
      if v <= n then
        if l > 0 then posOcc := posOcc.modify v (·.push ci)
        else negOcc := negOcc.modify v (·.push ci)

  let mut assign : Array UInt8 := Array.replicate (n + 1) 0
  let mut trail : Array Int := #[]
  let mut propHead : Nat := 0
  -- Decision stack: (trailPos, decisionLit)
  let mut decStack : Array (Nat × Int) := #[]
  let mut conflicts : Nat := 0

  -- Enqueue initial unit clauses at decision level 0
  for l in initUnits do
    let ev := evalLit assign l
    if ev == 2 then return none
    if ev == 0 then
      assign := setLit assign l
      trail := trail.push l

  let maxLearned := 2000
  let mut learnedCount := 0

  while conflicts < maxConflicts do
    -- 1. Unit propagation
    let mut conflict := false
    while propHead < trail.size && !conflict do
      let lit := trail[propHead]!
      propHead := propHead + 1
      let v := litVar lit
      -- Clauses containing `-lit` just lost a literal
      let occ := if lit > 0 then negOcc.getD v #[] else posOcc.getD v #[]
      for ci in occ do
        let cl := clauses[ci]!
        let mut sat := false
        let mut unassignedCount := 0
        let mut lastUnassigned : Int := 0
        for l in cl do
          let ev := evalLit assign l
          if ev == 1 then
            sat := true
            break
          else if ev == 0 then
            unassignedCount := unassignedCount + 1
            lastUnassigned := l
            if unassignedCount > 1 then break
        if !sat then
          if unassignedCount == 0 then
            conflict := true
            break
          else if unassignedCount == 1 then
            assign := setLit assign lastUnassigned
            trail := trail.push lastUnassigned

    if conflict then
      conflicts := conflicts + 1
      if decStack.isEmpty then
        return none
      -- Learn decision-level nogood clause when small enough (sound by construction)
      if learnedCount < maxLearned && decStack.size >= 2 && decStack.size <= 10 then
        let nogood := decStack.map fun (_, dl) => -dl
        let ci := clauses.size
        clauses := clauses.push nogood
        for l in nogood do
          let v := litVar l
          if v <= n then
            if l > 0 then posOcc := posOcc.modify v (·.push ci)
            else negOcc := negOcc.modify v (·.push ci)
        learnedCount := learnedCount + 1
      -- Backtrack to the most recent decision and flip it
      let (tPos, dLit) := decStack.back!
      decStack := decStack.pop
      while trail.size > tPos do
        let top := trail.back!
        trail := trail.pop
        assign := clearLit assign top
      propHead := trail.size
      -- Assert `-dLit` as a forced literal at the lower decision level
      let flipped := -dLit
      if evalLit assign flipped == 2 then
        -- Already false at lower level; keep backtracking on next iteration
        -- by pushing a dummy conflict via re-looping
        let mut ok := false
        while !decStack.isEmpty do
          let (tPos2, dLit2) := decStack.back!
          decStack := decStack.pop
          while trail.size > tPos2 do
            let top := trail.back!
            trail := trail.pop
            assign := clearLit assign top
          propHead := trail.size
          if evalLit assign (-dLit2) != 2 then
            if evalLit assign (-dLit2) == 0 then
              assign := setLit assign (-dLit2)
              trail := trail.push (-dLit2)
            ok := true
            break
        if !ok then return none
      else if evalLit assign flipped == 0 then
        assign := setLit assign flipped
        trail := trail.push flipped
    else
      -- 2. Choose next unassigned variable (prefer shortest unresolved clause / MOMS)
      let mut bestLit : Int := 0
      let mut bestClauseLen : Nat := 1000000
      for cl in clauses do
        let mut sat := false
        let mut unCount := 0
        let mut firstUn : Int := 0
        for l in cl do
          let ev := evalLit assign l
          if ev == 1 then sat := true; break
          else if ev == 0 then
            unCount := unCount + 1
            if firstUn == 0 then firstUn := l
        if !sat && unCount > 0 && unCount < bestClauseLen then
          bestClauseLen := unCount
          bestLit := firstUn
          if bestClauseLen <= 2 then break

      if bestLit == 0 then
        -- All clauses satisfied! Extract model (1-indexed: model[v] for v in 1..n)
        let mut model : Array Bool := Array.replicate (n + 1) false
        for v in [1 : n + 1] do
          model := model.set! v (assign.getD v 0 == 1)
        return some model

      -- Decide `bestLit`
      decStack := decStack.push (trail.size, bestLit)
      assign := setLit assign bestLit
      trail := trail.push bestLit

  return none

end SatSolver

/-! ## External SAT/SMT Solver Adapter (DIMACS CNF) -/

/-- Available SAT solver backends. `.builtin` is pure Lean and always works;
`.cadical` and `.z3` invoke external binaries when installed; `.auto` prefers an
available external solver and falls back to `.builtin`. -/
inductive SolverBackend where
  | builtin
  | cadical
  | z3
  | auto
  deriving Repr, DecidableEq, Inhabited

/-- Render a `SatCnf` in standard DIMACS CNF format. -/
def toDimacs (cnf : SatCnf) : String := Id.run do
  let mut lines : Array String := #[s!"p cnf {cnf.numVars} {cnf.clauses.size}"]
  for cl in cnf.clauses do
    let parts := cl.toList.map toString
    lines := lines.push (" ".intercalate parts ++ " 0")
  return "\n".intercalate lines.toList ++ "\n"

/-- Parse SAT competition (`s SATISFIABLE` / `v ...`) or Z3 `-dimacs` (`sat` /
literal list) output into a 1-indexed boolean assignment array. -/
def parseSolverOutput (out : String) (numVars : Nat) : Option (Array Bool) := Id.run do
  let lines := out.splitOn "\n"
  let mut isSat := false
  let mut sawStatus := false
  let mut model : Array Bool := Array.replicate (numVars + 1) false
  let mut sawLit := false
  for rawLine in lines do
    let line := rawLine.trimAscii.toString
    if line.isEmpty || line.startsWith "c" then continue
    if line == "s SATISFIABLE" || line == "sat" then
      isSat := true
      sawStatus := true
    else if line == "s UNSATISFIABLE" || line == "unsat" then
      return none
    else if line.startsWith "v " || (sawStatus && isSat) then
      let body := if line.startsWith "v " then (line.drop 2).toString else line
      for tok in body.splitOn " " do
        let t := tok.trimAscii.toString
        if t.isEmpty then continue
        if let some l := t.toInt? then
          if l == 0 then continue
          let v := l.natAbs
          if v >= 1 && v <= numVars then
            model := model.set! v (l > 0)
            sawLit := true
  if isSat && (sawLit || numVars == 0) then some model else none

/-- Check whether an external solver executable is available on `PATH`. -/
def hasCommandIO (cmd : String) : IO Bool := do
  let res ← (IO.Process.output { cmd := "which", args := #[cmd] }).toBaseIO
  match res with
  | .ok o => return o.exitCode == 0
  | .error _ => return false

/-- Detect an installed external SAT/SMT solver (`cadical` preferred, then `z3`). -/
def detectExternalSolverIO : IO (Option SolverBackend) := do
  if ← hasCommandIO "cadical" then return some .cadical
  if ← hasCommandIO "z3" then return some .z3
  return none

/-- Solve a `SatCnf` using the requested backend. External backends write a
temporary DIMACS CNF file, invoke the solver, and parse its model; `.auto` falls
back to `.builtin` when no external solver is installed. -/
def solveWithBackendIO (backend : SolverBackend) (cnf : SatCnf) (maxConflicts : Nat := 10000) :
    IO (Option (Array Bool)) := do
  let eff ← match backend with
    | .auto =>
      match ← detectExternalSolverIO with
      | some ext => pure ext
      | none => pure .builtin
    | other => pure other
  match eff with
  | .builtin => return SatSolver.solve cnf maxConflicts
  | .cadical | .z3 =>
    let tmpDir := System.FilePath.mk "/tmp/meta-ontology-sat"
    IO.FS.createDirAll tmpDir
    let stamp ← IO.monoNanosNow
    let cnfFile := tmpDir / s!"q_{stamp}.cnf"
    IO.FS.writeFile cnfFile (toDimacs cnf)
    let (cmd, args) := match eff with
      | .cadical => ("cadical", #["-q", cnfFile.toString])
      | _ => ("z3", #["-dimacs", cnfFile.toString])
    let res ← (IO.Process.output { cmd := cmd, args := args }).toBaseIO
    let _ ← (IO.FS.removeFile cnfFile).toBaseIO
    match res with
    | .ok o =>
      -- cadical returns 10 for SAT, 20 for UNSAT; z3 returns 0
      match parseSolverOutput (o.stdout ++ "\n" ++ o.stderr) cnf.numVars with
      | some m => return some m
      | none =>
        -- If solver definitively said UNSAT, return none; otherwise fallback in auto mode
        let combined := o.stdout ++ "\n" ++ o.stderr
        if (combined.splitOn "UNSATISFIABLE").length > 1 || (combined.splitOn "unsat").length > 1 then
          return none
        if backend == .auto then return SatSolver.solve cnf maxConflicts
        return none
    | .error _ =>
      if backend == .auto then return SatSolver.solve cnf maxConflicts
      return none
  | .auto => return SatSolver.solve cnf maxConflicts

/-! ## OWL-to-SAT Finite Model Encoder -/

/-- Vocabulary and variable mapping for a finite-domain SAT encoding of size `k`. -/
structure ModelEncoding where
  k : Nat
  elts : Array Elt
  classes : Array Nat
  props : Array Nat
  inds : Array Nat
  lits : Array String
  litIndex : Std.HashMap String Nat
  units : List (Nat × String)
  cofinVars : Std.HashMap Nat Int
  clsVars : Std.HashMap (Nat × Nat) Int
  relVars : Std.HashMap (Nat × Nat × Nat) Int
  indVars : Std.HashMap (Nat × Nat) Int
  cnf : SatCnf
  deriving Inhabited

/-- Collect classes, properties, individuals, and string literals from rules and claim. -/
private def collectVocab (rules : List Rule) (c : Claim) :
    Array Nat × Array Nat × Array Nat × Array String := Id.run do
  let mut cSet : Std.HashSet Nat := {}
  let mut pSet : Std.HashSet Nat := {}
  let mut iSet : Std.HashSet Nat := {}
  let mut lSet : Std.HashSet String := {}
  match c with
  | .sub a b | .disj a b => cSet := cSet.insert a |>.insert b
  | .empty a => cSet := cSet.insert a
  | .incons => pure ()
  | .prop r => match r with
    | .dom p a | .rng p a => pSet := pSet.insert p; cSet := cSet.insert a
    | .subProp p q | .disjProp p q => pSet := pSet.insert p |>.insert q
    | .func p | .invFunc p | .symm p | .trans p | .irrefl p | .unusable p => pSet := pSet.insert p
  for r in rules do
    match r with
    | .sub a b | .disj a b | .overlap a b | .comp a b =>
      cSet := cSet.insert a |>.insert b
    | .subProp p q | .inv p q | .sameUnit p q =>
      pSet := pSet.insert p |>.insert q
    | .dom p a | .rng p a | .key a p | .minCard a p _ | .maxCard a p _
    | .minCardRev a p _ | .maxCardRev a p _ | .self a p | .selfRev a p =>
      pSet := pSet.insert p; cSet := cSet.insert a
    | .domAny p as | .rngAny p as =>
      pSet := pSet.insert p
      for a in as do cSet := cSet.insert a
    | .enum p vals =>
      pSet := pSet.insert p
      for v in vals do lSet := lSet.insert v
    | .irrefl p | .trans p | .symm p | .func p | .unit p _ | .refl p =>
      pSet := pSet.insert p
    | .chain p q r =>
      pSet := pSet.insert p |>.insert q |>.insert r
    | .disjProp p q =>
      pSet := pSet.insert p |>.insert q
    | .defn a b p v =>
      cSet := cSet.insert a |>.insert b; pSet := pSet.insert p; lSet := lSet.insert v
    | .isA i a | .notA i a =>
      iSet := iSet.insert i; cSet := cSet.insert a
    | .edge p i j =>
      pSet := pSet.insert p; iSet := iSet.insert i |>.insert j
    | .attr p i v =>
      pSet := pSet.insert p; iSet := iSet.insert i; lSet := lSet.insert v
    | .someVal a p d | .allVal a p d | .someValRev a p d | .allValRev a p d =>
      cSet := cSet.insert a |>.insert d; pSet := pSet.insert p
    | .inter a bs | .union a bs =>
      cSet := cSet.insert a
      for b in bs do cSet := cSet.insert b
    | .hasVal a p i | .hasValRev a p i =>
      cSet := cSet.insert a; pSet := pSet.insert p; iSet := iSet.insert i
    | .hasLit a p v | .hasLitRev a p v =>
      cSet := cSet.insert a; pSet := pSet.insert p; lSet := lSet.insert v
    | .oneOf a is =>
      cSet := cSet.insert a
      for i in is do iSet := iSet.insert i
    | .diffInd i j =>
      iSet := iSet.insert i |>.insert j
  return (cSet.toArray.qsort (· < ·), pSet.toArray.qsort (· < ·),
          iSet.toArray.qsort (· < ·), lSet.toArray.qsort (· < ·))

/-- Deterministic unit assignment (valid whenever `unitClash rules == false`). -/
private def buildUnits (rules : List Rule) : List (Nat × String) :=
  let unitProps := dedup (rules.flatMap fun r => match r with
    | .unit p _ => [p]
    | .sameUnit p q => [p, q]
    | _ => [])
  unitProps.map fun p =>
    let comp := reach (unitEdges rules) [p]
    (p, (rules.findSome? fun r => match r with
      | .unit q u => if q ∈ comp then some u else none
      | _ => none).getD "")

/-- Encode `(rules, claim)` at finite node domain size `k ≥ 1` into a `ModelEncoding`. -/
def encodeModelProblem (rules : List Rule) (c : Claim) (k : Nat) : ModelEncoding := Id.run do
  let (classes, props, inds, lits) := collectVocab rules c
  let mut elts : Array Elt := #[]
  for i in [0:k] do
    elts := elts.push (.node i)
  let mut litIndex : Std.HashMap String Nat := {}
  for s in lits do
    litIndex := litIndex.insert s elts.size
    elts := elts.push (.val s)
  let uSize := elts.size

  let mut b : CnfBuilder := {}
  let mut cofinVars : Std.HashMap Nat Int := {}
  let mut clsVars : Std.HashMap (Nat × Nat) Int := {}
  let mut relVars : Std.HashMap (Nat × Nat × Nat) Int := {}
  let mut indVars : Std.HashMap (Nat × Nat) Int := {}

  for a in classes do
    let (v, b') := b.freshVar; b := b'
    cofinVars := cofinVars.insert a v
    for u in [0:uSize] do
      let (cv, b'') := b.freshVar; b := b''
      clsVars := clsVars.insert (a, u) cv

  for p in props do
    for u in [0:uSize] do
      for v in [0:uSize] do
        let (rv, b') := b.freshVar; b := b'
        relVars := relVars.insert (p, u, v) rv

  for i in inds do
    let mut oneHot : Array Int := #[]
    for u in [0:k] do
      let (iv, b') := b.freshVar; b := b'
      indVars := indVars.insert (i, u) iv
      oneHot := oneHot.push iv
    -- Each individual maps to exactly one node in 0..k-1
    b := b.addCondAtLeast none 1 oneHot
    b := b.addCondAtMost none 1 oneHot

  let cf (a : Nat) : Int := cofinVars.getD a 0
  let cl (a u : Nat) : Int := clsVars.getD (a, u) 0
  let rl (p u v : Nat) : Int := relVars.getD (p, u, v) 0
  let iv (i u : Nat) : Int := indVars.getD (i, u) 0

  -- Claim violation on `.node 0` (matches `FinModel.violates`)
  match c with
  | .sub a bCls =>
    b := b.addClause #[cl a 0]
    b := b.addClause #[-cl bCls 0]
  | .disj a bCls =>
    b := b.addClause #[cl a 0]
    b := b.addClause #[cl bCls 0]
  | .empty a =>
    b := b.addClause #[cl a 0]
  | .incons => pure ()
  | .prop r =>
    -- some pair (or two) breaks the property rule, whatever elements it links
    let mut wits : Array Int := #[]
    let dom := List.range uSize
    let add (bd : CnfBuilder) (ws : Array Int) (lits : Array Int) : CnfBuilder × Array Int :=
      let (w, bd) := bd.freshVar
      (lits.foldl (fun bd l => bd.addClause #[-w, l]) bd, ws.push w)
    for u in dom do
      for v in dom do
        match r with
        | .dom p a => (b, wits) := add b wits #[rl p u v, -cl a u]
        | .rng p a => (b, wits) := add b wits #[rl p u v, -cl a v]
        | .subProp p q => (b, wits) := add b wits #[rl p u v, -rl q u v]
        | .symm p => if u != v then (b, wits) := add b wits #[rl p u v, -rl p v u]
        | .irrefl p => if u == v then (b, wits) := add b wits #[rl p u v]
        | .disjProp p q => (b, wits) := add b wits #[rl p u v, rl q u v]
        | .unusable p => (b, wits) := add b wits #[rl p u v]
        | .func p => for w in dom do if v < w then (b, wits) := add b wits #[rl p u v, rl p u w]
        | .invFunc p => for w in dom do if v < w then (b, wits) := add b wits #[rl p v u, rl p w u]
        | .trans p => for w in dom do (b, wits) := add b wits #[rl p u v, rl p v w, -rl p u w]
    b := b.addClause wits

  -- Encode every rule to match `FinModel.checkRule` exactly
  for r in rules do
    match r with
    | .sub a bCls =>
      b := b.addClause #[-cf a, cf bCls]
      for u in [0:uSize] do
        b := b.addClause #[-cl a u, cl bCls u]
    | .disj a bCls =>
      b := b.addClause #[-cf a, -cf bCls]
      for u in [0:uSize] do
        b := b.addClause #[-cl a u, -cl bCls u]
    | .subProp p q =>
      for u in [0:uSize] do
        for v in [0:uSize] do
          b := b.addClause #[-rl p u v, rl q u v]
    | .dom p a =>
      for u in [0:uSize] do
        for v in [0:uSize] do
          b := b.addClause #[-rl p u v, cl a u]
    | .rng p a =>
      for u in [0:uSize] do
        for v in [0:uSize] do
          b := b.addClause #[-rl p u v, cl a v]
    | .domAny p as =>
      for u in [0:uSize] do
        for v in [0:uSize] do
          let mut clause : Array Int := #[-rl p u v]
          for a in as do clause := clause.push (cl a u)
          b := b.addClause clause
    | .rngAny p as =>
      for u in [0:uSize] do
        for v in [0:uSize] do
          let mut clause : Array Int := #[-rl p u v]
          for a in as do clause := clause.push (cl a v)
          b := b.addClause clause
    | .minCard a p n =>
      b := b.addClause #[-cf a]
      for u in [0:uSize] do
        let succs := (Array.range uSize).map fun v => rl p u v
        b := b.addCondAtLeast (some (cl a u)) n succs
    | .maxCard a p n =>
      b := b.addClause #[-cf a]
      for u in [0:uSize] do
        let succs := (Array.range uSize).map fun v => rl p u v
        b := b.addCondAtMost (some (cl a u)) n succs
    | .enum p vals =>
      for u in [0:uSize] do
        for v in [0:uSize] do
          let ok := match elts[v]! with
            | .val s => vals.contains s
            | .node _ => false
          if !ok then
            b := b.addClause #[-rl p u v]
    | .key a p =>
      for u1 in [0:uSize] do
        for u2 in [u1 + 1 : uSize] do
          for v in [0:uSize] do
            b := b.addClause #[-cl a u1, -cl a u2, -rl p u1 v, -rl p u2 v]
    | .irrefl p =>
      for u in [0:uSize] do
        b := b.addClause #[-rl p u u]
    | .defn a bCls p val =>
      b := b.addClause #[-cf a]
      let vIdx := litIndex.getD val 0
      for u in [0:uSize] do
        b := b.addClause #[-cl a u, cl bCls u]
        b := b.addClause #[-cl a u, rl p u vIdx]
        b := b.addClause #[-cl bCls u, -rl p u vIdx, cl a u]
    | .unit .. | .sameUnit .. =>
      pure () -- handled via `unitClash` + `buildUnits`
    | .overlap a bCls =>
      -- `FinModel.checkRule` accepts overlap if node 0 is in both, or `a ∉ cofin` and some u is in both
      let mut wits : Array Int := #[]
      for u in [0:uSize] do
        let (w, b') := b.freshVar; b := b'
        b := b.addClause #[-w, cl a u]
        b := b.addClause #[-w, cl bCls u]
        if u > 0 then
          b := b.addClause #[-w, -cf a]
        wits := wits.push w
      b := b.addClause wits
    | .isA i a =>
      for u in [0:k] do
        b := b.addClause #[-iv i u, cl a u]
    | .notA i a =>
      for u in [0:k] do
        b := b.addClause #[-iv i u, -cl a u]
    | .edge p i j =>
      for u in [0:k] do
        for v in [0:k] do
          b := b.addClause #[-iv i u, -iv j v, rl p u v]
    | .attr p i val =>
      let vIdx := litIndex.getD val 0
      for u in [0:k] do
        b := b.addClause #[-iv i u, rl p u vIdx]
    | .someVal a p d =>
      b := b.addClause #[-cf a]
      for u in [0:uSize] do
        let mut wits : Array Int := #[-cl a u]
        for v in [0:uSize] do
          let (w, b') := b.freshVar; b := b'
          b := b.addClause #[-w, rl p u v]
          b := b.addClause #[-w, cl d v]
          wits := wits.push w
        b := b.addClause wits
    | .allVal a p d =>
      b := b.addClause #[-cf a]
      for u in [0:uSize] do
        for v in [0:uSize] do
          b := b.addClause #[-cl a u, -rl p u v, cl d v]
    | .inter a bs =>
      -- `FinModel.checkRule` requires at least one `b ∈ bs` with `b ∉ cofin`
      let mut nonCofin : Array Int := #[]
      for bCls in bs do nonCofin := nonCofin.push (-cf bCls)
      b := b.addClause nonCofin
      for u in [0:uSize] do
        let mut clause : Array Int := #[cl a u]
        for bCls in bs do clause := clause.push (-cl bCls u)
        b := b.addClause clause
    | .hasVal a p i =>
      b := b.addClause #[-cf a]
      for u in [0:uSize] do
        for v in [0:k] do
          b := b.addClause #[-cl a u, -iv i v, rl p u v]
    | .hasLit a p val =>
      b := b.addClause #[-cf a]
      let vIdx := litIndex.getD val 0
      for u in [0:uSize] do
        b := b.addClause #[-cl a u, rl p u vIdx]
    | .union a bs =>
      b := b.addClause #[-cf a]
      for u in [0:uSize] do
        let mut clause : Array Int := #[-cl a u]
        for bCls in bs do clause := clause.push (cl bCls u)
        b := b.addClause clause
    | .comp a bCls =>
      b := b.addClause #[cf a, cf bCls]
      b := b.addClause #[-cf a, -cf bCls]
      for u in [0:uSize] do
        b := b.addClause #[cl a u, cl bCls u]
        b := b.addClause #[-cl a u, -cl bCls u]
    | .inv p q =>
      for u in [0:uSize] do
        for v in [0:uSize] do
          b := b.addClause #[-rl p u v, rl q v u]
          b := b.addClause #[-rl q v u, rl p u v]
    | .trans p =>
      for u in [0:uSize] do
        for v in [0:uSize] do
          for w in [0:uSize] do
            b := b.addClause #[-rl p u v, -rl p v w, rl p u w]
    | .symm p =>
      for u in [0:uSize] do
        for v in [0:uSize] do
          b := b.addClause #[-rl p u v, rl p v u]
    | .chain p q r =>
      for u in [0:uSize] do
        for v in [0:uSize] do
          for w in [0:uSize] do
            b := b.addClause #[-rl p u v, -rl q v w, rl r u w]
    | .disjProp p q =>
      for u in [0:uSize] do
        for v in [0:uSize] do
          b := b.addClause #[-rl p u v, -rl q u v]
    | .someValRev a p d =>
      for u in [0:uSize] do
        for v in [0:uSize] do
          b := b.addClause #[-rl p u v, -cl d v, cl a u]
    | .allValRev a p d =>
      b := b.addClause #[cf a]
      for u in [0:uSize] do
        -- ¬cl(a, u) → ∃ v, rl(p, u, v) ∧ ¬cl(d, v)
        let mut wits : Array Int := #[cl a u]
        for v in [0:uSize] do
          let (w, b') := b.freshVar; b := b'
          b := b.addClause #[-w, rl p u v]
          b := b.addClause #[-w, -cl d v]
          wits := wits.push w
        b := b.addClause wits
    | .hasValRev a p i =>
      for u in [0:uSize] do
        for v in [0:k] do
          b := b.addClause #[-rl p u v, -iv i v, cl a u]
    | .hasLitRev a p val =>
      let vIdx := litIndex.getD val 0
      for u in [0:uSize] do
        b := b.addClause #[-rl p u vIdx, cl a u]
    | .minCardRev a p n =>
      if n == 0 then
        b := b.addClause #[cf a]
        for u in [0:uSize] do
          b := b.addClause #[cl a u]
      else
        -- (at least n succs) → cl(a, u), equivalently ¬cl(a, u) → at most (n - 1) succs
        for u in [0:uSize] do
          let succs := (Array.range uSize).map fun v => rl p u v
          b := b.addCondAtMost (some (-cl a u)) (n - 1) succs
    | .func p =>
      for u in [0:uSize] do
        for v1 in [0:uSize] do
          for v2 in [v1 + 1 : uSize] do
            b := b.addClause #[-rl p u v1, -rl p u v2]
    | .maxCardRev a p n =>
      b := b.addClause #[cf a]
      for u in [0:uSize] do
        -- ¬cl(a, u) → at least (n + 1) succs
        let succs := (Array.range uSize).map fun v => rl p u v
        b := b.addCondAtLeast (some (-cl a u)) (n + 1) succs
    | .oneOf a is =>
      b := b.addClause #[-cf a]
      for u in [0:uSize] do
        if u < k then
          let mut clause : Array Int := #[-cl a u]
          for i in is do
            let v := iv i u
            clause := clause.push v
            b := b.addClause #[-v, cl a u]
          b := b.addClause clause
        else
          b := b.addClause #[-cl a u]
    | .diffInd i j =>
      for u in [0:k] do
        b := b.addClause #[-iv i u, -iv j u]
    | .self a p =>
      b := b.addClause #[-cf a]
      for u in [0:uSize] do
        b := b.addClause #[-cl a u, rl p u u]
    | .selfRev a p =>
      for u in [0:uSize] do
        b := b.addClause #[-rl p u u, cl a u]
    -- A finite diagram cannot witness a pair for every individual (`checkRule` is false).
    | .refl _ =>
      let (w, b') := b.freshVar; b := b'
      b := b.addClause #[w]
      b := b.addClause #[-w]

  return {
    k := k
    elts := elts
    classes := classes
    props := props
    inds := inds
    lits := lits
    litIndex := litIndex
    units := buildUnits rules
    cofinVars := cofinVars
    clsVars := clsVars
    relVars := relVars
    indVars := indVars
    cnf := b.build
  }

/-- Decode a SAT assignment into a `FinModel`. -/
def decodeFinModel (enc : ModelEncoding) (assign : Array Bool) : FinModel := Id.run do
  let valOf (v : Int) : Bool := assign.getD v.natAbs false
  let mut cofin : List Nat := []
  let mut cls : List (Nat × Elt) := []
  for a in enc.classes do
    let isCofin := valOf (enc.cofinVars.getD a 0)
    if isCofin then cofin := cofin ++ [a]
    for u in [0:enc.elts.size] do
      let holds := valOf (enc.clsVars.getD (a, u) 0)
      let store := if isCofin then !holds else holds
      if store then
        cls := cls ++ [(a, enc.elts[u]!)]
  let mut rel : List (Nat × Elt × Elt) := []
  for p in enc.props do
    for u in [0:enc.elts.size] do
      for v in [0:enc.elts.size] do
        if valOf (enc.relVars.getD (p, u, v) 0) then
          rel := rel ++ [(p, enc.elts[u]!, enc.elts[v]!)]
  let mut inds : List (Nat × Elt) := []
  for i in enc.inds do
    let mut chosen : Elt := .node 0
    for u in [0:enc.k] do
      if valOf (enc.indVars.getD (i, u) 0) then
        chosen := .node u
        break
    inds := inds ++ [(i, chosen)]
  return { cls := cls, rel := rel, inds := inds, units := enc.units, cofin := cofin }

/-! ## Finite Model Search Entry Points -/

/-- Search for a verified finite countermodel of domain size `k = 1 .. maxK`
using the built-in pure Lean SAT solver. Every returned model is checked by
`verifyCountermodel` (`FinModel.checkAll rules && FinModel.violates c`). -/
def findCountermodel (rules : List Rule) (c : Claim) (maxK : Nat := 5)
    (maxConflicts : Nat := 10000) : Option FinModel := Id.run do
  if unitClash rules then return none
  if rules.length > 80 then return none
  for k in [1 : maxK + 1] do
    let enc := encodeModelProblem rules c k
    if let some assign := SatSolver.solve enc.cnf maxConflicts then
      let cand := decodeFinModel enc assign
      if let some verified := verifyCountermodel rules c cand then
        return some verified
  return none

/-- Search for a verified finite model satisfying `rules` (consistency witness)
for domain size `k = 1 .. maxK` using the built-in SAT solver. Every returned
model passes `verifyConsistentModel` (`FinModel.checkAll rules`). -/
def findConsistencyModel (rules : List Rule) (maxK : Nat := 5)
    (maxConflicts : Nat := 10000) : Option FinModel := Id.run do
  if unitClash rules then return none
  let empty : FinModel := { cls := [], rel := [], inds := [], units := buildUnits rules }
  if let some verified := verifyConsistentModel rules empty then
    return some verified
  if rules.length > 80 then return none
  for k in [1 : maxK + 1] do
    let enc := encodeModelProblem rules .incons k
    if let some assign := SatSolver.solve enc.cnf maxConflicts then
      let cand := decodeFinModel enc assign
      if let some verified := verifyConsistentModel rules cand then
        return some verified
  return none

/-- IO version of `findCountermodel` supporting optional external SAT/SMT solvers
(`cadical`, `z3`, or `.auto`). Always enforces `verifyCountermodel`. -/
def findCountermodelIO (rules : List Rule) (c : Claim) (backend : SolverBackend := .auto)
    (maxK : Nat := 5) (maxConflicts : Nat := 10000) : IO (Option FinModel) := do
  if unitClash rules then return none
  if rules.length > 80 then return none
  for k in [1 : maxK + 1] do
    let enc := encodeModelProblem rules c k
    if let some assign ← solveWithBackendIO backend enc.cnf maxConflicts then
      let cand := decodeFinModel enc assign
      if let some verified := verifyCountermodel rules c cand then
        return some verified
  return none

/-- IO version of `findConsistencyModel` supporting optional external SAT/SMT
solvers. Always enforces `verifyConsistentModel`. -/
def findConsistencyModelIO (rules : List Rule) (backend : SolverBackend := .auto)
    (maxK : Nat := 5) (maxConflicts : Nat := 10000) : IO (Option FinModel) := do
  if unitClash rules then return none
  let empty : FinModel := { cls := [], rel := [], inds := [], units := buildUnits rules }
  if let some verified := verifyConsistentModel rules empty then
    return some verified
  if rules.length > 80 then return none
  for k in [1 : maxK + 1] do
    let enc := encodeModelProblem rules .incons k
    if let some assign ← solveWithBackendIO backend enc.cnf maxConflicts then
      let cand := decodeFinModel enc assign
      if let some verified := verifyConsistentModel rules cand then
        return some verified
  return none

/-! ## Infinite-Model-Only Rule Pattern Detector -/

/-- A statically detected rule pattern that admits no finite model (only infinite
models can satisfy the rules and witness the claim). -/
structure InfiniteModelPattern where
  /-- Machine-readable pattern identifier (`"irrefl_trans_cycle"` or `"injective_proper_subset"`) -/
  kind : String
  /-- Class IDs forming the infinite-chain cycle or proper-subset witness -/
  cycleClasses : List Nat
  /-- Property ID driving the infinite chain -/
  property : Nat
  /-- Human-readable English explanation -/
  en : String
  /-- Human-readable Korean explanation -/
  ko : String
  deriving Repr, Inhabited, DecidableEq

/-- Classes forced to be inhabited by `rules` and the negation of `claim`. -/
private def inhabitedClasses (rules : List Rule) (c : Claim) : Std.HashSet Nat := Id.run do
  let mut inh : Std.HashSet Nat := {}
  match c with
  | .sub a _ | .empty a => inh := inh.insert a
  | .disj a b => inh := inh.insert a |>.insert b
  | .incons => pure ()
  | .prop _ => pure ()
  for r in rules do
    match r with
    | .isA _ a => inh := inh.insert a
    | .overlap a b => inh := inh.insert a |>.insert b
    | .oneOf a (_ :: _) => inh := inh.insert a
    | .minCardRev a _ 0 => inh := inh.insert a
    | .edge p _ _ =>
      for r' in rules do
        match r' with
        | .dom q a => if q ∈ propUp rules p then inh := inh.insert a
        | .rng q a => if q ∈ propUp rules p then inh := inh.insert a
        | _ => pure ()
    | .attr p _ _ =>
      for r' in rules do
        match r' with
        | .dom q a => if q ∈ propUp rules p then inh := inh.insert a
        | _ => pure ()
    | _ => pure ()
  -- Propagate forward along `sub`, `defn`, and `someVal`
  let mut changed := true
  while changed do
    changed := false
    for r in rules do
      match r with
      | .sub a b | .defn a b _ _ =>
        if inh.contains a && !inh.contains b then
          inh := inh.insert b; changed := true
      | .someVal a _ d =>
        if inh.contains a && !inh.contains d then
          inh := inh.insert d; changed := true
      | _ => pure ()
  return inh

/-- BFS reachability over directed edges `(src, dst)`. -/
private def reachableFrom (edges : Array (Nat × Nat)) (start : Nat) : Std.HashSet Nat := Id.run do
  let mut vis : Std.HashSet Nat := ({} : Std.HashSet Nat).insert start
  let mut queue : Array Nat := #[start]
  let mut qi := 0
  while qi < queue.size do
    let u := queue[qi]!
    qi := qi + 1
    for (a, b) in edges do
      if a == u && !vis.contains b then
        vis := vis.insert b
        queue := queue.push b
  return vis

/-- Statically detect typical rule patterns that force every satisfying model
(or countermodel for `claim`) to be infinite:
1. `irrefl_trans_cycle`: an inhabited class reaches a cycle of `sub` / `someVal` /
   `minCard ≥ 1` steps containing at least one existential step along a
   transitive, irreflexive property (or subproperty thereof).
2. `injective_proper_subset`: an inhabited class `a` maps via `someVal a p b`
   into a subclass `b ⊆ a` along an inverse-functional/key property (`key a p`
   or `inv p q` + `func q`) while an element is forced into `a \ b`. -/
def detectInfiniteModelPattern (rules : List Rule) (c : Claim) : Option InfiniteModelPattern := Id.run do
  let inh := inhabitedClasses rules c
  if inh.isEmpty then return none

  -- Pattern 1: irreflexive + transitive existential cycle
  let mut irreflProps : Std.HashSet Nat := {}
  let mut transProps : Std.HashSet Nat := {}
  for r in rules do
    match r with
    | .irrefl p => irreflProps := irreflProps.insert p
    | .trans p => transProps := transProps.insert p
    | _ => pure ()

  -- A property `p` is strictly ordered if `p` is transitive and some superproperty `q` is irreflexive,
  -- OR some superproperty `q` is both transitive and irreflexive.
  let mut strictProps : Array Nat := #[]
  let mut seenStrict : Std.HashSet Nat := {}
  for p in transProps.toArray do
    let ups := propUp rules p
    if ups.any (fun q => irreflProps.contains q) then
      if !seenStrict.contains p then
        seenStrict := seenStrict.insert p
        strictProps := strictProps.push p

  let subEdges : Array (Nat × Nat) := rules.toArray.filterMap fun r => match r with
    | .sub a b | .defn a b _ _ => some (a, b)
    | _ => none

  for q in strictProps do
    let mut stepEdges : Array (Nat × Nat) := #[]
    for r in rules do
      match r with
      | .someVal a p d =>
        if q ∈ propUp rules p then
          stepEdges := stepEdges.push (a, d)
      | .minCard a p n =>
        if n >= 1 && q ∈ propUp rules p then
          -- Find target classes from `rng` or `allVal`
          for r' in rules do
            match r' with
            | .rng p' d => if p' ∈ propUp rules p then stepEdges := stepEdges.push (a, d)
            | .allVal a' p' d =>
              if a' == a && p' ∈ propUp rules p then stepEdges := stepEdges.push (a, d)
            | _ => pure ()
      | _ => pure ()
    if stepEdges.isEmpty then continue
    let allEdges := subEdges ++ stepEdges
    for (u, v) in stepEdges do
      -- Check if `u` is inhabited (or reachable from an inhabited class) and `u` is reachable from `v`
      let inhReachesU := inh.toArray.any fun s => (reachableFrom allEdges s).contains u
      if inhReachesU then
        let fromV := reachableFrom allEdges v
        if fromV.contains u then
          let cyc := if u == v then [u] else [u, v]
          return some {
            kind := "irrefl_trans_cycle"
            cycleClasses := cyc
            property := q
            en := "infinite-model-only rule pattern detected (irreflexive transitive existential cycle)"
            ko := "무한 모델만 허용하는 규칙 패턴 감지 (비반사적·추이적 존재 제약 순환)"
          }

  -- Pattern 2: injective map into a proper subset (`someVal a p b` + `b ⊆ a` + `key a p` / `inv p q + func q` + witness in `a \ b`)
  let isInvFunc (a p : Nat) : Bool :=
    rules.any fun r => match r with
      | .key a' p' => (a' == a || (reachableFrom subEdges a).contains a') && p' ∈ propUp rules p
      | .inv p' q' =>
        (p' ∈ propUp rules p && rules.any (fun r' => match r' with | .func f => f ∈ propUp rules q' | _ => false)) ||
        (q' ∈ propUp rules p && rules.any (fun r' => match r' with | .func f => f ∈ propUp rules p' | _ => false))
      | _ => false

  let hasProperWitness (a b : Nat) : Bool :=
    (match c with | .sub a' b' => a' == a && b' == b | _ => false) ||
    rules.any fun r => match r with
      | .isA i a' =>
        (a' == a || (reachableFrom subEdges a').contains a) &&
        rules.any (fun r' => match r' with
          | .notA j b' => j == i && b' == b
          | .isA j c' => j == i && rules.any (fun r'' => match r'' with
              | .disj x y => (x == b && y == c') || (x == c' && y == b)
              | _ => false)
          | _ => false)
      | .overlap x y =>
        let hasA := x == a || y == a
        let other := if x == a then y else x
        hasA && rules.any (fun r' => match r' with
          | .disj d1 d2 => (d1 == b && d2 == other) || (d1 == other && d2 == b)
          | _ => false)
      | _ => false

  for r in rules do
    if let .someVal a p b := r then
      if inh.contains a && (b == a || (reachableFrom subEdges b).contains a) then
        if isInvFunc a p && hasProperWitness a b then
          return some {
            kind := "injective_proper_subset"
            cycleClasses := [a, b]
            property := p
            en := "infinite-model-only rule pattern detected (injective existential map into a proper subset)"
            ko := "무한 모델만 허용하는 규칙 패턴 감지 (진부분집합으로의 단사 존재 사상)"
          }

  return none

end MetaOntology
