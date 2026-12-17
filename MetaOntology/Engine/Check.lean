import MetaOntology.Engine.KB

/-!
# Checking one candidate mapping

`checkCandidate` adds the mapping's rules to the merged rules and looks for
- a contradiction or a class that becomes necessarily empty (refutation),
- a new rule among one ontology's own terms (subclass or disjointness),
- a rule that a public term would get from a group through an `iri`,
- a disagreement with the data (cases compared by key value).
-/

namespace MetaOntology

inductive FKind where
  | unsat | incons | newSub | newDisj | data | publicRule | selfContra | unsatAlone
  /-- a fact the extractor held back contradicts a schema rule -/
  | heldFact
  deriving BEq, Repr, Inhabited, Hashable

def FKind.name : FKind → String
  | .unsat => "becomes_empty" | .incons => "contradiction" | .newSub => "new_subclass"
  | .newDisj => "new_disjointness" | .data => "data_disagrees" | .publicRule => "public_term_rule"
  | .selfContra => "ontology_contradicts_itself" | .unsatAlone => "empty_in_ontology"
  | .heldFact => "held_fact_breaks_schema"

/-- Indices of the rules of one ontology near some terms: what a derivation from them can
use, the values the terms must have included (`depth` values deep). -/
def KB.sliceIdx (kb : KB) (terms : Array Nat) (limit : Nat := 400) (depth : Nat := witnessDepth) : Option (Array Nat) := Id.run do
  let mut idx : Std.HashSet Nat := {}
  let mut seen : Std.HashSet Nat := {}
  let mut level : Array (Array Nat) := #[terms.map (3 * ·)]
  for _ in [0:depth + 1] do
    let mut next : Array (Array Nat) := #[]
    for seeds in level do
      let S := kb.closeWith depth (seeds.map (·, noRule))
      let mut valProps : Array Nat := #[]
      let mut valSeeds : Array Nat := #[]
      for (a, _) in S.toArray do
        if seen.contains a then continue
        seen := seen.insert a
        for (_, ri) in kb.adj.getD a #[] do idx := idx.insert ri
        for ri in kb.horn.getD a #[] do idx := idx.insert ri
        if a % 3 == 0 then
          for (_, ri) in kb.disj.getD (a / 3) #[] do idx := idx.insert ri
          for (p, n, ri) in kb.minC.getD (a / 3) #[] do
            idx := idx.insert ri
            if n > 0 then valProps := valProps.push p
          for (_, _, ri) in kb.maxC.getD (a / 3) #[] do idx := idx.insert ri
          for (p, d, ri) in kb.someV.getD (a / 3) #[] do
            idx := idx.insert ri; valProps := valProps.push p; valSeeds := valSeeds.push (3 * d)
          for (_, e, ri) in kb.allV.getD (a / 3) #[] do
            idx := idx.insert ri; valSeeds := valSeeds.push (3 * e)
      for p in valProps do
        for (q, _) in kb.propUp p do
          for (_, ri) in kb.supP.getD q #[] do idx := idx.insert ri
      if !valProps.isEmpty then
        next := next.push (valProps.map (3 * · + 2) ++ valSeeds)
      if idx.size > limit then return none
    level := next
    if level.isEmpty then break
  if idx.size > limit then return none
  return some (idx.toArray.qsort (· < ·))

/-- The terms a claim is about. -/
def Claim.termArr : Claim → Array Nat
  | .sub a b | .disj a b => #[a, b]
  | .empty a => #[a]
  | .incons => #[]

/-- The rules near a claim, for confirming it when the rules the search names do
not suffice: every rule of a small rule set, else the rules near the claim's
terms (`sliceIdx`), else none. Indices into `kb.rules`. -/
def KB.widerSupport (kb : KB) (claim : Claim) (limit : Nat := 400) : Array Nat :=
  if kb.rules.size ≤ limit then (List.range kb.rules.size).toArray
  else (kb.sliceIdx claim.termArr limit).getD #[]

/-- Something a check found, with the rules behind it. -/
structure Finding where
  kind : FKind
  /-- the ontology whose terms the finding is about -/
  onto : String
  claim : Claim
  /-- rules (indices into the KB the finding was made in) -/
  support : Array Nat := #[]
  /-- resolved rules, filled when the finding is reported -/
  rules : Array RuleRec := #[]
  /-- a real case key, when the finding comes from data -/
  caseKey : Option String := none
  /-- rules near the claim, computed only when Lean does not confirm the claim
  from `rules` (`confirmClaim`) -/
  wider : Thunk (Array RuleRec) := Thunk.pure #[]
  deriving Inhabited

/-- Per-ontology data: which keys each class holds (subclasses included). -/
structure Data where
  /-- ontology -> keys it classifies -/
  keySpace : Std.HashMap String (Std.HashSet String) := {}
  /-- class -> keys asserted directly -/
  direct : Std.HashMap Nat (Array String) := {}
  /-- class -> keys a person said are not in it -/
  negDirect : Std.HashMap Nat (Array String) := {}
  /-- class -> keys asserted directly by something other than an AI: a cases file
  with no AI `by`, or a person in `decisions/` (`MatchRule`) -/
  factDirect : Std.HashMap Nat (Array String) := {}
  /-- some case was put in its class by an AI -/
  anyAi : Bool := false
  deriving Inhabited

/-- Shards of remembered pair checks: `(cl, d)` → is `cl ⊓ d` empty in the
ontology of `cl` alone. An ontology alone never changes during a run. -/
abbrev AloneDisjMemo := Array (IO.Ref (Std.HashMap (Nat × Nat) Bool))

def AloneDisjMemo.new : IO AloneDisjMemo := do
  let mut out := #[]
  for _ in [0:256] do out := out.push (← IO.mkRef {})
  return out

structure Ctx where
  ws : Workspace
  /-- rules of each ontology or layer alone -/
  alone : Std.HashMap String KB := {}
  ontoOf : Std.HashMap Nat String := {}
  classesOf : Std.HashMap String (Std.HashSet Nat) := {}
  data : Data := {}
  /-- ontologies that contradict themselves -/
  broken : Std.HashSet String := {}
  /-- cached `aloneKb.close (hyp [3 * cl])` for each class in non-broken ontologies -/
  aloneClose : Std.HashMap Nat Atoms := {}
  /-- cached `aloneKb.isUnsat cl` for each class in non-broken ontologies -/
  aloneUnsat : Std.HashMap Nat Bool := {}
  /-- pair disjointness in an ontology alone, remembered for the run (`Ctx.aloneDisj`) -/
  aloneDisjMemo : Option AloneDisjMemo := none
  /-- run independent checks as parallel tasks; `analyze` turns it on for large rule
  sets (`parMinRules`) unless `META_ONTOLOGY_THREADS=1` -/
  par : Bool := false
  /-- how many parallel tasks a step splits into -/
  tasks : Nat := 16
  /-- each task searches its own copy of the rules -/
  copies : Bool := true
  deriving Inhabited

def Ctx.term (c : Ctx) (i : Nat) : TermInfo := c.ws.sig.term i
def Ctx.label (c : Ctx) (i : Nat) : String := c.ws.sig.label i

def Ctx.isProp (c : Ctx) (i : Nat) : Bool := (c.term i).kind.isProp

def Ctx.aloneCloseOf (c : Ctx) (cl : Nat) : Atoms :=
  match c.aloneClose.get? cl with
  | some S => S
  | none => (c.alone.getD (c.term cl).onto {}).close (hyp [3 * cl])

def Ctx.aloneIsUnsat (c : Ctx) (cl : Nat) : Bool :=
  match c.aloneUnsat.get? cl with
  | some b => b
  | none => ((c.alone.getD (c.term cl).onto {}).closeAndClash (hyp [3 * cl])).2.isSome

/-- The rules a mapping stands for. -/
def mappingRules (c : Ctx) (x y : Nat) (rel : Rel) (src : String) : Array RuleRec :=
  let mk (r : Rule) : RuleRec := ⟨r, src⟩
  if c.isProp x || c.isProp y then
    match rel with
    | .same => #[mk (.subProp x y), mk (.subProp y x), mk (.sameUnit x y)]
    | .narrower => #[mk (.subProp x y), mk (.sameUnit x y)]
    | .broader => #[mk (.subProp y x), mk (.sameUnit x y)]
    | _ => #[]
  else
    match rel with
    | .same => #[mk (.sub x y), mk (.sub y x)]
    | .narrower => #[mk (.sub x y)]
    | .broader => #[mk (.sub y x)]
    | .overlaps => #[mk (.overlap x y)]
    | .disjoint => #[mk (.disj x y)]

/-- Classes of `kb` below the given classes. -/
def KB.classesBelow (kb : KB) (cs : Array Nat) : Array Nat :=
  (kb.belowOrdered (cs.map (3 * ·))).filterMap fun a => if a % 3 == 0 then some (a / 3) else none

/-- Keys a class holds by the direct assertions `direct`, subclasses included. -/
def Ctx.keysFrom (c : Ctx) (direct : Std.HashMap Nat (Array String)) (cls : Nat) : Std.HashSet String := Id.run do
  let o := (c.term cls).onto
  let some kb := c.alone.get? o | return {}
  let mut below : Std.HashSet Nat := {}
  let mut out : Std.HashSet String := {}
  for d in kb.classesBelow #[cls] do
    below := below.insert d
    for k in direct.getD d #[] do out := out.insert k
  for (d, ks) in direct.toList do
    if !below.contains d && (c.term d).onto == o then
      if (c.aloneCloseOf d).contains (3 * cls) then
        for k in ks do out := out.insert k
  return out

/-- Keys a class holds in its ontology's data, subclasses included. -/
def Ctx.keysOf (c : Ctx) (cls : Nat) : Std.HashSet String := c.keysFrom c.data.direct cls

/-- Keys a class holds by assertions that are not an AI's typing. -/
def Ctx.factKeysOf (c : Ctx) (cls : Nat) : Std.HashSet String := c.keysFrom c.data.factDirect cls

/-- Keys a person said are not in a class (or in a superclass of it... read
downward: not in `c` means not in any subclass either). -/
def Ctx.negKeysOf (c : Ctx) (cls : Nat) : Std.HashSet String := Id.run do
  let o := (c.term cls).onto
  let some _ := c.alone.get? o | return {}
  let S := c.aloneCloseOf cls
  let mut out : Std.HashSet String := {}
  for d in classAtoms S do
    for k in c.data.negDirect.getD d #[] do out := out.insert k
  return out

/-- Membership of a key in a class from that ontology's data: in, out, or
unknown when the ontology's data does not mention the key. -/
inductive Mem where | yes | no | unknown deriving BEq, Inhabited

def Ctx.mem (c : Ctx) (cls : Nat) (key : String) : Mem :=
  let o := (c.term cls).onto
  if (c.keysOf cls).contains key then .yes
  else if (c.negKeysOf cls).contains key then .no
  else if (c.data.keySpace.getD o {}).contains key then .no
  else .unknown

/-- Compare two classes on the keys both ontologies classify. -/
structure DataEv where
  both : Nat := 0
  onlyX : Nat := 0
  onlyY : Nat := 0
  /-- keys in neither, among the shared ones -/
  neither : Nat := 0
  xCases : Nat := 0
  yCases : Nat := 0
  exX : Option String := none
  exY : Option String := none
  exBoth : Option String := none
  deriving Inhabited, Repr

def Ctx.dataEv (c : Ctx) (x y : Nat) : DataEv := Id.run do
  let kx := c.keysOf x
  let ky := c.keysOf y
  let nx := c.negKeysOf x
  let ny := c.negKeysOf y
  let ox := (c.term x).onto
  let oy := (c.term y).onto
  let spX := c.data.keySpace.getD ox {}
  let spY := c.data.keySpace.getD oy {}
  let memOf (ks ns sp : Std.HashSet String) (k : String) : Mem :=
    if ks.contains k then .yes else if ns.contains k then .no else if sp.contains k then .no else .unknown
  let mut ev : DataEv := { xCases := kx.size, yCases := ky.size }
  let keys := (kx.toArray ++ ky.toArray).qsort (· < ·)
  let mut prev := ""
  for k in keys do
    if k == prev then continue
    prev := k
    match memOf kx nx spX k, memOf ky ny spY k with
    | .yes, .yes => ev := { ev with both := ev.both + 1, exBoth := ev.exBoth <|> some k }
    | .yes, .no => ev := { ev with onlyX := ev.onlyX + 1, exX := ev.exX <|> some k }
    | .no, .yes => ev := { ev with onlyY := ev.onlyY + 1, exY := ev.exY <|> some k }
    | _, _ => pure ()
  return ev

/-- The relation the data supports, if any. -/
def DataEv.rel? (e : DataEv) : Option Rel :=
  if e.both == 0 then none
  else if e.onlyX == 0 && e.onlyY == 0 then some .same
  else if e.onlyX == 0 then some .narrower
  else if e.onlyY == 0 then some .broader
  else some .overlaps

/-- Does the data contradict `x rel y`? Gives the witness key and which side
holds it (`true`: the key is in `x` but not in `y`). -/
def DataEv.against (e : DataEv) (rel : Rel) : Option (String × Bool) :=
  match rel with
  | .same => (e.exX.map (·, true)) <|> (e.exY.map (·, false))
  | .narrower => e.exX.map (·, true)
  | .broader => e.exY.map (·, false)
  | .disjoint => e.exBoth.map (·, true)
  | .overlaps => if e.both == 0 && e.onlyX > 0 && e.onlyY > 0 then e.exX.map (·, true) else none

/-- Rules of the merge, as kept by `merged`. -/
structure Merged where
  kb : KB
  /-- unsat status of classes before the candidate -/
  unsatCache : Std.HashMap Nat Bool := {}
  deriving Inhabited

def KB.isUnsat (kb : KB) (cls : Nat) : Bool := (kb.closeAndClash (hyp [3 * cls])).2.isSome

structure CheckResult where
  refuted : Option Finding := none
  newRules : Array Finding := #[]
  publicRules : Array Finding := #[]
  dataAgainst : Option Finding := none
  deriving Inhabited

def CheckResult.rejected (r : CheckResult) : Bool :=
  r.refuted.isSome || !r.newRules.isEmpty || !r.publicRules.isEmpty || r.dataAgainst.isSome

/-- Is `a ⊓ b` empty by derivation in `kb`? Returns the rules. -/
def KB.disjointBy (kb : KB) (a b : Nat) : Option (Array Nat) :=
  (kb.closeAndClash (hyp [3 * a, 3 * b])).2

/-- `(aloneKb.disjointBy cl d).isSome`, read from and kept in the run's memo. -/
unsafe def Ctx.aloneDisjImpl (c : Ctx) (aloneKb : KB) (cl d : Nat) : Bool :=
  match c.aloneDisjMemo with
  | none => (aloneKb.disjointBy cl d).isSome
  | some shards =>
    match shards[(cl * 31 + d) % shards.size]? with
    | none => (aloneKb.disjointBy cl d).isSome
    | some ref =>
      unsafeBaseIO do
        if let some b := (← ref.get).get? (cl, d) then return b
        let b := (aloneKb.disjointBy cl d).isSome
        ref.modify (·.insert (cl, d) b)
        return b

/-- Is `cl ⊓ d` empty in `aloneKb`, the ontology of `cl` alone? The value of the
check; the compiled code remembers it for the run (`Ctx.aloneDisjMemo`). -/
@[implemented_by Ctx.aloneDisjImpl]
def Ctx.aloneDisj (_c : Ctx) (aloneKb : KB) (cl d : Nat) : Bool := (aloneKb.disjointBy cl d).isSome

/-- Build a `data_disagrees` finding from a single witness key `key` returned by
`DataEv.against`, constructing the minimal logical rule set for the candidate
mapping relation (`same`, `narrower`, `broader`, `disjoint`) so `judge` proves
`Claim.incons` and the Lean kernel can verify it via `proved_sound'`.
For `overlaps`, where contradiction holds only over all observed keys under CWA
and cannot be expressed as a single-witness rule set, it keeps the witness facts
and mapping rule and safely falls back to an execution check. -/
def dataFinding (c : Ctx) (x y : Nat) (rel : Rel) (key : String) (inX : Bool) : Finding := Id.run do
  let sig := c.ws.sig
  let (a, b) := if inX then (x, y) else (y, x)
  let ii := (sig.inds.get? s!"key:{key}").getD 0
  let oa := (c.term a).onto
  let ob := (c.term b).onto
  let aloneA := c.alone.getD oa {}
  let SA := aloneA.close (aloneA.indSeeds.getD ii #[])
  let pathA := (pathRules aloneA SA (3 * a)).map (aloneA.rules[·]!)
  let inA : Array RuleRec := if pathA.isEmpty then #[⟨.isA ii a, s!"data of {oa}"⟩] else pathA
  match rel with
  | .disjoint =>
    let aloneB := c.alone.getD ob {}
    let SB := aloneB.close (aloneB.indSeeds.getD ii #[])
    let pathB := (pathRules aloneB SB (3 * b)).map (aloneB.rules[·]!)
    let inB : Array RuleRec := if pathB.isEmpty then #[⟨.isA ii b, s!"data of {ob}"⟩] else pathB
    let half : RuleRec := ⟨.disj x y, "the candidate mapping"⟩
    return { kind := .data, onto := ob, claim := .incons, caseKey := some key,
             rules := inA ++ inB ++ #[half] }
  | .same | .narrower | .broader =>
    let explicitNeg := (c.negKeysOf b).contains key
    let notB : RuleRec :=
      if explicitNeg then ⟨.notA ii b, s!"decisions ({ob})"⟩
      else ⟨.notA ii b, s!"data of {ob} (closed-world assumption: key absent from class in {ob}'s data)"⟩
    let half : RuleRec := ⟨.sub a b, "the candidate mapping"⟩
    return { kind := .data, onto := ob, claim := .incons, caseKey := some key,
             rules := inA ++ #[notB, half] }
  | .overlaps =>
    let notB : RuleRec := ⟨.notA ii b, s!"data of {ob} (closed-world assumption: key absent from class in {ob}'s data)"⟩
    let half : RuleRec := ⟨.overlap x y, "the candidate mapping"⟩
    return { kind := .data, onto := ob, claim := .incons, caseKey := some key,
             rules := inA ++ #[notB, half] }

/-- `xs.map f`, in chunks run as parallel tasks when there are enough items.
`f` is pure, so the result is the same as the sequential map. -/
def parMap {α β} [Inhabited β] (xs : Array α) (f : α → β) (chunk : Nat := 32) : Array β := Id.run do
  if xs.size ≤ chunk then return xs.map f
  let mut tasks : Array (Task (Array β)) := #[]
  let mut i := 0
  while i < xs.size do
    let part := xs.extract i (i + chunk)
    tasks := tasks.push (Task.spawn fun _ => part.map f)
    i := i + chunk
  let mut out : Array β := Array.mkEmpty xs.size
  for t in tasks do out := out ++ t.get
  return out

/-- `f` on slices of `xs`, one parallel task per slice, at most `tasks` slices
taken in stride (slice `s` holds items `s`, `s + n`, `s + 2n`, ...) so that a run
of slow neighbours is spread over the tasks; the outputs are put back in the
order of `xs`. `f` is pure and maps item by item, so the result is `f xs`. -/
def parSlices {α β} [Inhabited β] (xs : Array α) (tasks : Nat) (f : Array α → Array β)
    (prio : Task.Priority := .default) : Array β := Id.run do
  let n := min xs.size (max 1 tasks)
  if xs.size ≤ 1 || tasks ≤ 1 then return f xs
  let mut ts : Array (Task (Array β)) := #[]
  for s in [0:n] do
    let mut part : Array α := #[]
    let mut i := s
    while h : i < xs.size do
      part := part.push xs[i]
      i := i + n
    ts := ts.push (Task.spawn (prio := prio) fun _ => f part)
  let outs := ts.map Task.get
  let mut out : Array β := Array.mkEmpty xs.size
  for i in [0:xs.size] do
    out := out.push outs[i % n]![i / n]!
  return out

/-- The same rules in maps of their own: a task searching its own copy never
shares reference counts with another task. -/
def KB.private (kb : KB) : KB := KB.ofRules kb.rules

/-- `kb.private` when the run copies rules for its tasks (`Ctx.copies`), else `kb`. -/
def Ctx.own (c : Ctx) (kb : KB) : KB := if c.copies then kb.private else kb

/-- `kb.inconsWith d onlyInds` with the closure of each individual and of each
`overlap` made in parallel tasks, each on its own copy of `kb`; the first
contradiction in the order of the sequential search is returned. -/
def KB.inconsPar (kb : KB) (tasks : Nat) (onlyInds : Option (Array Nat) := none)
    (d : Nat := witnessDepth) (copy : Bool := true) (touched : Option (Std.HashSet Nat) := none) :
    Option (Array Nat) := Id.run do
  if let some r := kb.unitClash then return some r
  let inds := kb.distinctInds (onlyInds.getD kb.individuals)
  let ovs := kb.overlapsTouching touched
  let n := inds.size + ovs.size
  if n ≤ 1 then return kb.inconsWith d onlyInds touched
  let res := parSlices (Array.range n) tasks fun part =>
    let k := if copy then kb.private else kb
    part.map fun j =>
      if h : j < inds.size then
        let i := inds[j]
        let (S, clash?) := k.closeAndClashWith d (k.indSeeds.getD i #[])
        match clash? with
        | some r => some r
        | none => k.clashFact i S
      else
        let (a, b, ri) := ovs[j - inds.size]!
        ((k.closeAndClashWith d #[(3 * a, ri), (3 * b, ri)]).2).map (#[ri] ++ ·)
  return res.findSome? id

/-- What `findNewRules` counts for the log: pair checks made in the merged rules. -/
structure DisjMemo where
  mergedChecks : Nat := 0
  deriving Inhabited

/-- The findings of one class in the order the search makes them, each with the
`(min, max)` pair of a new disjointness (none for a subclass rule). -/
structure ClassNew where
  items : Array (Finding × Option (Nat × Nat)) := #[]
  /-- pair checks made in the merged rules -/
  merged : Nat := 0
  /-- unsatisfiability decided in `kb` on the way -/
  unsat : Array (Nat × Bool) := #[]
  deriving Inhabited

/-- The search of `findNewRules` for one class `cl`, given the pairs `seen` found
before it. It stops once `cap` findings are made, counting only findings whose pair
`maySkip` does not mark: a pair an earlier class may find, which `replayClass` then
leaves out when that class did. `S?` is the closure of `cl` in `kb` when already
made; `unsat0` holds unsatisfiability already decided in `kb`. -/
def newRulesOfClass (c : Ctx) (kb : KB) (cl : Nat) (cap perClass : Nat) (S? : Option Atoms)
    (unsat0 : Std.HashMap Nat Bool) (seen : Std.HashSet (Nat × Nat))
    (maySkip : Nat → Bool := fun _ => false) : ClassNew := Id.run do
  let o := (c.term cl).onto
  let some aloneKb := c.alone.get? o | return {}
  let some own := c.classesOf.get? o | return {}
  if c.aloneIsUnsat cl then return {}
  let mut r : ClassNew := {}
  let mut seenDisj := seen
  let mut kbUnsat := unsat0
  -- findings that count toward the caps
  let mut n := 0
  let Sa := c.aloneCloseOf cl
  let S := match S? with
    | some s => s
    | none => kb.close (hyp [3 * cl])
  for d in classAtoms S do
    if d == cl || !own.contains d then continue
    if Sa.contains (3 * d) then continue
    -- equivalent already in the ontology alone counts as known
    r := { r with items := r.items.push ({ kind := .newSub, onto := o, claim := .sub cl d, support := pathRules kb S (3 * d) }, none) }
    n := n + 1
    if n ≥ cap || n ≥ perClass then break
  -- new disjointness: partners of classes above `cl`
  if n < cap && n < perClass && !kb.disj.isEmpty then
    let zRanked := (S.toArray.filterMap fun (a, _) =>
      if a % 3 == 0 then some ((pathRules kb S a).size, a) else none).qsort
      (fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 < b.2))
    let mut belowOf : Std.HashMap Nat (Array Nat) := {}
    let mut open_ : Std.HashSet Nat := {}
    for (_, z3) in zRanked do
      let z := z3 / 3
      if n ≥ cap || n ≥ perClass then break
      for (w, _) in kb.disj.getD z #[] do
        let ds ← match belowOf.get? w with
          | some ds => pure ds
          | none =>
            let ds := kb.classesBelow #[w]
            belowOf := belowOf.insert w ds
            pure ds
        for d in ds do
          if d == cl || !own.contains d then continue
          if seenDisj.contains (min cl d, max cl d) then continue
          if c.aloneDisj aloneKb cl d then continue
          let dUnsat ← match kbUnsat.get? d with
            | some b => pure b
            | none =>
              let b := kb.isUnsat d
              kbUnsat := kbUnsat.insert d b
              r := { r with unsat := r.unsat.push (d, b) }
              pure b
          if dUnsat then continue
          -- a pair the merged rules leave non-empty stays so for this class
          if open_.contains d then continue
          r := { r with merged := r.merged + 1 }
          if let some rs := kb.disjointBy cl d then
            let pr := (min cl d, max cl d)
            seenDisj := seenDisj.insert pr
            r := { r with items := r.items.push ({ kind := .newDisj, onto := o, claim := .disj cl d, support := rs }, some pr) }
            if !maySkip d then n := n + 1
          else open_ := open_.insert d
          if n ≥ cap || n ≥ perClass then break
        if n ≥ cap || n ≥ perClass then break
  return r

/-- For the class at position `i` of `affected`: is `d` a class before it? -/
def earlierIn (affected : Array Nat) : Nat → Nat → Bool :=
  let pos : Std.HashMap Nat Nat := (Array.range affected.size).foldl (fun m i => m.insertIfNew affected[i]! i) {}
  fun i d => (pos.get? d).any (· < i)

/-- The findings of `newRulesOfClass` that the search in order keeps: those whose
pair an earlier class did not find (`seen`), at most `room` and `perClass`. -/
def replayClass (items : Array (Finding × Option (Nat × Nat))) (room perClass : Nat)
    (seen : Std.HashSet (Nat × Nat)) : Array Finding × Std.HashSet (Nat × Nat) := Id.run do
  let mut out : Array Finding := #[]
  let mut seen := seen
  for (f, pr?) in items do
    if let some pr := pr? then
      if seen.contains pr then continue
      seen := seen.insert pr
    out := out.push f
    if out.size ≥ room || out.size ≥ perClass then break
  return (out, seen)

/-- New rules among one ontology's terms that `kb` derives for the classes in
`affected`: subclass rules missing from the ontology alone, and disjointness
the ontology alone does not have. At most `perClass` findings per class and
`maxNew` in all; `closeMap` and `unsatMap` hold closures already computed.
With `par`, the classes are searched in parallel tasks, each on its own copy of
`kb`, and then taken in order: a class searches past the pairs an earlier class may
find, so leaving out those it did find (`replayClass`) gives the findings of the
search in order. Returns the count of pair checks in the merged rules added to
`memo0`'s. -/
def findNewRulesM (c : Ctx) (kb : KB) (affected : Array Nat) (maxNew perClass : Nat)
    (closeMap : Std.HashMap Nat Atoms := {}) (unsatMap0 : Std.HashMap Nat Bool := {})
    (memo0 : DisjMemo := {}) (par : Bool := false) (pre? : Option (Array ClassNew) := none) :
    Array Finding × DisjMemo := Id.run do
  let mut found : Array Finding := #[]
  let mut seenDisj : Std.HashSet (Nat × Nat) := {}
  let mut nMerged := memo0.mergedChecks
  if (par && c.par && perClass > 0) || pre?.isSome then
    -- `pre?`: the searches of `newRulesOfClass` already made with `maySkip := earlierIn`
    let pre := pre?.getD <| parSlices (Array.range affected.size) c.tasks fun part =>
      let kbL := c.own kb
      let earlier := earlierIn affected
      part.map fun i =>
        let cl := affected[i]!
        newRulesOfClass c kbL cl maxNew perClass (closeMap.get? cl) unsatMap0 {} (earlier i)
    for i in [0:affected.size] do
      if found.size ≥ maxNew then break
      let r := pre[i]!
      nMerged := nMerged + r.merged
      let (fs, seen') := replayClass r.items (maxNew - found.size) perClass seenDisj
      found := found ++ fs
      seenDisj := seen'
    return (found, { mergedChecks := nMerged })
  let mut kbUnsat := unsatMap0
  for cl in affected do
    if found.size ≥ maxNew then break
    let r := newRulesOfClass c kb cl (maxNew - found.size) perClass (closeMap.get? cl) kbUnsat seenDisj
    nMerged := nMerged + r.merged
    for (k, v) in r.unsat do kbUnsat := kbUnsat.insert k v
    let (fs, seen') := replayClass r.items (maxNew - found.size) perClass seenDisj
    found := found ++ fs
    seenDisj := seen'
  return (found, { mergedChecks := nMerged })

def findNewRules (c : Ctx) (kb : KB) (affected : Array Nat) (maxNew perClass : Nat)
    (closeMap : Std.HashMap Nat Atoms := {}) (unsatMap0 : Std.HashMap Nat Bool := {}) : Array Finding :=
  (findNewRulesM c kb affected maxNew perClass closeMap unsatMap0).1

/-- Check a candidate against the merged rules `base`. `maxNew` caps how many
new rules are collected. -/
def checkCandidate (c : Ctx) (base : KB) (x y : Nat) (rel : Rel) (iriFrom : Option Nat := none)
    (maxNew : Nat := 4) (withData : Bool := true) (baseUnsat : Std.HashMap Nat Bool := {})
    (par : Bool := false) (withNew : Bool := true) (prio : Task.Priority := .default)
    (rejectOnly : Bool := false) : CheckResult := Id.run do
  let mrules := mappingRules c x y rel "the candidate mapping"
  let kb := base.addAll mrules
  let mut res : CheckResult := {}
  -- data first: cheap and decisive
  if withData then
    let ev := c.dataEv x y
    if let some (k, inX) := ev.against rel then
      res := { res with dataAgainst := some (dataFinding c x y rel k inX) }
  let isP := c.isProp x || c.isProp y
  if isP then
    -- properties: units first
    if let some rs := kb.unitClash then
      if base.unitClash.isNone then
        res := { res with refuted := some { kind := .incons, onto := "", claim := .incons, support := rs } }
        return res
  -- the atoms the mapping touches: classes, or having and being a value of the properties
  let seeds : Array Nat := if isP then #[3 * x + 1, 3 * x + 2, 3 * y + 1, 3 * y + 2] else #[3 * x, 3 * y]
  -- refutation: a class that becomes empty, or a contradiction
  let affected := (kb.belowOrdered seeds).filterMap fun a => if a % 3 == 0 then some (a / 3) else none
  let mut kbCloseMap : Std.HashMap Nat Atoms := {}
  let mut kbUnsatMap : Std.HashMap Nat Bool := {}
  let par := par && c.par && affected.size > 1
  -- with `par`, every closure is made in parallel tasks and read in order below; the
  -- same task searches the new rules (`newRulesOfClass`, read only when nothing is
  -- refuted) of the classes of the first wave on their closure. A check that reads
  -- one or two new rules mostly stops in that wave; the classes after it are
  -- searched in waves twice as large each, only while too few are found
  let earlier := earlierIn affected
  let wave0 := if maxNew ≤ 2 then min affected.size (2 * c.tasks) else affected.size
  let newOf (k : KB) (i : Nat) (S : Atoms) (clash : Bool) : ClassNew :=
    newRulesOfClass c k affected[i]! maxNew maxNew (some S) (({} : Std.HashMap Nat Bool).insert affected[i]! clash) {} (earlier i)
  let closed : Array ((Atoms × Option (Array Nat)) × ClassNew) :=
    if par then
      parSlices (Array.range affected.size) c.tasks (prio := prio) fun part =>
        let k := c.own kb
        part.map fun i =>
          let (S, clash?) := k.closeAndClash (hyp [3 * affected[i]!])
          ((S, clash?), if withNew && i < wave0 then newOf k i S clash?.isSome else {})
    else #[]
  for i in [0:affected.size] do
    let cl := affected[i]!
    let (S, clash?) := if par then closed[i]!.1 else kb.closeAndClash (hyp [3 * cl])
    kbCloseMap := kbCloseMap.insert cl S
    kbUnsatMap := kbUnsatMap.insert cl clash?.isSome
    if let some rs := clash? then
      let wasUnsat := match baseUnsat.get? cl with
        | some b => b
        | none => base.isUnsat cl
      if !wasUnsat then
        res := { res with refuted := some { kind := .unsat, onto := (c.term cl).onto, claim := .empty cl, support := rs } }
        return res
  -- `rejectOnly`: a caller that reads only `rejected` (the power checks) searches the
  -- new rules before the contradictions of individuals: a new rule rejects either
  -- way, and the search reads only the closures made above, so `rejected` is the same
  let newFirst := rejectOnly && withNew && !par && iriFrom.isNone
  if newFirst then
    let f := (findNewRulesM c kb affected maxNew maxNew kbCloseMap kbUnsatMap).1
    if !f.isEmpty then return { res with newRules := f }
  -- individuals touched by the mapping
  let below := kb.below seeds
  let inds := kb.individuals.filter fun i =>
    (kb.indSeeds.getD i #[]).any fun (a, _) => below.contains a
  -- the overlaps of classes the mapping does not reach are left out the same way
  let incons (k : KB) := if par then k.inconsPar c.tasks (some inds) (copy := c.copies) (touched := some below)
    else k.incons (some inds) (touched := some below)
  -- an `overlaps` of two classes is one `overlap` rule, which adds no edge
  -- (`edgesOf`) and only joins `kb.overlaps`, last (`KB.add`): every closure of an
  -- individual or an older overlap is the one `base` makes (above `deepSearchRules`
  -- the search depth is the same too). So the sweep of `kb` finds a contradiction
  -- `base` has none of only through the new overlap, and only that one is closed
  if rel == .overlaps && !isP && base.rules.size > deepSearchRules then
    let ri := kb.rules.size - 1
    if let some rs := (kb.closeAndClashWith witnessDepth #[(3 * x, ri), (3 * y, ri)]).2 then
      if (incons base).isNone then
        res := { res with refuted := some { kind := .incons, onto := "", claim := .incons, support := #[ri] ++ rs } }
        return res
  else if let some rs := incons kb then
    if (incons base).isNone then
      res := { res with refuted := some { kind := .incons, onto := "", claim := .incons, support := rs } }
      return res
  if rel == .overlaps && !isP then
    if let some rs := (kb.closeAndClash (hyp [3 * x, 3 * y])).2 then
      res := { res with refuted := some { kind := .incons, onto := "", claim := .incons, support := rs ++ #[kb.rules.size - 1] } }
      return res
  -- the new rules were searched first, and none was found
  if newFirst then return res
  -- new rules among one ontology's terms
  -- `withNew := false`: a caller that reads no new rules skips their search
  let found := if !withNew then #[]
    else if par then Id.run do
      -- the replay of `findNewRulesM` with `pre?`, wave by wave
      let mut out : Array Finding := #[]
      let mut seen : Std.HashSet (Nat × Nat) := {}
      let mut pre := (closed.extract 0 wave0).map (·.2)
      let mut start := 0
      let mut size := wave0
      while start < affected.size do
        for r in pre do
          if out.size ≥ maxNew then break
          let (fs, seen') := replayClass r.items (maxNew - out.size) maxNew seen
          out := out ++ fs
          seen := seen'
        start := start + pre.size
        if out.size ≥ maxNew || start ≥ affected.size then break
        size := 2 * size
        let idx := (Array.range (min size (affected.size - start))).map (· + start)
        pre := parSlices idx c.tasks (prio := prio) fun part =>
          let k := c.own kb
          part.map fun i => newOf k i closed[i]!.1.1 closed[i]!.1.2.isSome
      return out
    else (findNewRulesM c kb affected maxNew maxNew kbCloseMap kbUnsatMap).1
  res := { res with newRules := found }
  -- a public term that would get a group's rule through `iri`
  if isP then return res
  if let some gx := iriFrom then
    let (x, y) := if gx == x then (x, y) else (y, x)
    let ox := (c.term x).onto
    let oy := (c.term y).onto
    let some ownX := c.classesOf.get? ox | return res
    let some _ := c.alone.get? oy | return res
    let Sy := match kbCloseMap.get? y with
      | some s => s
      | none => kb.close (hyp [3 * y])
    let SyAlone := c.aloneCloseOf y
    let mut pub : Array Finding := #[]
    for u in classAtoms Sy do
      if !ownX.contains u then continue
      -- fine when `u` is tied both ways to a class the public term already is
      let tied := (classAtoms SyAlone).any fun w =>
        (kb.close (hyp [3 * w])).contains (3 * u) && (kb.close (hyp [3 * u])).contains (3 * w)
      if !tied then
        pub := pub.push { kind := .publicRule, onto := oy, claim := .sub y u, support := pathRules kb Sy (3 * u) }
    res := { res with publicRules := pub }
  return res

end MetaOntology
