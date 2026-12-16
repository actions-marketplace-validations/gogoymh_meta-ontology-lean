import MetaOntology.Read.Workspace
import MetaOntology.Logic.Judge

/-!
# Fast derivation with provenance

The same derivation as `judge` (atoms `3a`, `3p+1`, `3p+2`, edges from
`edgesOf`, several-premise steps from `hornOf`, reverse restriction steps,
complements, unions, and values a thing must have), on hash maps, remembering
which rules produced each step. It is used to search; every finding it reports
is then confirmed by `judge` on the minimal rule set, which is what the
soundness theorems cover.
-/

namespace MetaOntology

structure AtomStep where
  parent : Nat
  rule : Nat
  extra : Array Nat := #[]
  deriving Inhabited

abbrev Atoms := Std.HashMap Nat AtomStep  -- atom -> step that derived it; seeds have parent == self

structure KB where
  rules : Array RuleRec := #[]
  adj : Std.HashMap Nat (Array (Nat × Nat)) := {}
  radj : Std.HashMap Nat (Array (Nat × Nat)) := {}
  disj : Std.HashMap Nat (Array (Nat × Nat)) := {}
  minC : Std.HashMap Nat (Array (Nat × Nat × Nat)) := {}
  maxC : Std.HashMap Nat (Array (Nat × Nat × Nat)) := {}
  subPropD : Std.HashMap (Nat × Nat) Nat := {}
  /-- individual -> (seed atom, rule index) -/
  indSeeds : Std.HashMap Nat (Array (Nat × Nat)) := {}
  /-- individual -> (class, rule index) of `notA` -/
  notA : Std.HashMap Nat (Array (Nat × Nat)) := {}
  /-- (prop, individual, value, rule index) -/
  attrs : Array (Nat × Nat × String × Nat) := #[]
  enums : Std.HashMap Nat (Array (List String × Nat)) := {}
  irrefl : Std.HashMap Nat Nat := {}
  loops : Array (Nat × Nat × Nat) := #[]  -- (prop, individual, rule index) of edge p i i
  units : Array (Nat × String × Nat) := #[]
  sameUnit : Array (Nat × Nat × Nat) := #[]
  overlaps : Array (Nat × Nat × Nat) := #[]
  /-- premise atom -> indices of `inter` rules that have it -/
  horn : Std.HashMap Nat (Array Nat) := {}
  /-- class -> (property, value class, rule index) of `someVal` -/
  someV : Std.HashMap Nat (Array (Nat × Nat × Nat)) := {}
  /-- class -> (property, value class, rule index) of `allVal` -/
  allV : Std.HashMap Nat (Array (Nat × Nat × Nat)) := {}
  /-- directed property graph: `2*p` forward, `2*p+1` backward -> (target, rule index) -/
  propDir : Std.HashMap Nat (Array (Nat × Nat)) := {}
  /-- property -> (superproperty, rule index) -/
  supP : Std.HashMap Nat (Array (Nat × Nat)) := {}
  /-- class -> (property, individual, rule index) of `hasVal` -/
  hasV : Std.HashMap Nat (Array (Nat × Nat × Nat)) := {}
  /-- class -> (property, literal, rule index) of `hasLit` / `defn` -/
  hasL : Std.HashMap Nat (Array (Nat × String × Nat)) := {}
  /-- class -> (branches, rule index) of `union` -/
  unions : Std.HashMap Nat (Array (List Nat × Nat)) := {}
  /-- (a, b, rule index) of `comp` -/
  comps : Array (Nat × Nat × Nat) := #[]
  /-- property -> rule index of `trans` -/
  transP : Std.HashMap Nat Nat := {}
  /-- property -> rule index of `func` -/
  funcP : Std.HashMap Nat Nat := {}
  /-- (prop, u, v, rule index) of `edge` -/
  edges : Array (Nat × Nat × Nat × Nat) := #[]
  /-- (i, j, rule index) of `diffInd` -/
  diffInds : Array (Nat × Nat × Nat) := #[]
  /-- (i, j) -> rule index of `diffInd` (both directions) -/
  diffIndMap : Std.HashMap (Nat × Nat) Nat := {}
  /-- reverse restriction rules -/
  someVRev : Array (Nat × Nat × Nat × Nat) := #[]
  /-- filler class `d` -> indices in `someVRev` of the rules `someValRev _ _ d` -/
  someVRevByE : Std.HashMap Nat (Array Nat) := {}
  /-- property `p` -> indices in `someVRev` of the rules `someValRev _ p _` -/
  someVRevByQ : Std.HashMap Nat (Array Nat) := {}
  allVRev : Array (Nat × Nat × Nat × Nat) := #[]
  hasVRev : Array (Nat × Nat × Nat × Nat) := #[]
  hasLRev : Array (Nat × Nat × String × Nat) := #[]
  minCRev : Array (Nat × Nat × Nat × Nat) := #[]
  maxCRev : Array (Nat × Nat × Nat × Nat) := #[]
  /-- class -> (individuals, rule index) of `oneOf` -/
  oneOfs : Std.HashMap Nat (Array (List Nat × Nat)) := {}
  defns : Array (Nat × Nat × Nat × String × Nat) := #[]
  /-- (p, q, r, rule index) of `chain` (`p ∘ q ⊑ r`) -/
  chains : Array (Nat × Nat × Nat × Nat) := #[]
  /-- (p, q, rule index) of `disjProp` -/
  disjProps : Array (Nat × Nat × Nat) := #[]
  /-- how many rules can make a thing contradict itself (`disj`, `comp`, `maxCard`, `union []`, `enum`) -/
  nClash : Nat := 0
  /-- whether any reverse restriction, complement, union or defn rule is present -/
  hasRev : Bool := false
  /-- cached `propDirReach p` for properties appearing in `propDir` -/
  propDirCache : Std.HashMap Nat (Std.HashMap Nat (Nat × Nat)) := {}
  /-- cached inverse reachable `(q, dirPath)` for properties `p` with `2*q+1` reachable from `2*p` -/
  propInvCache : Std.HashMap Nat (Array (Nat × Array Nat)) := {}
  /-- true when `propDir` was modified since last `refreshPropDirCache` -/
  propDirDirty : Bool := false
  /-- cached `universalAtoms`, valid when `univDirty` is false -/
  univCache : Array (Nat × Nat) := #[]
  /-- true when a rule was added since `univCache` was computed -/
  univDirty : Bool := false
  deriving Inhabited

def pushMap {α} [BEq α] [Hashable α] {β} (m : Std.HashMap α (Array β)) (k : α) (v : β) :
    Std.HashMap α (Array β) :=
  m.insert k ((m.getD k #[]).push v)

def KB.add (kb : KB) (r : RuleRec) : KB := Id.run do
  let i := kb.rules.size
  let mut kb := { kb with rules := kb.rules.push r, univDirty := true }
  for (a, b) in edgesOf r.rule do
    kb := { kb with adj := pushMap kb.adj a (b, i), radj := pushMap kb.radj b (a, i) }
  match r.rule with
  | .disj a b => kb := { kb with disj := pushMap (pushMap kb.disj a (b, i)) b (a, i), nClash := kb.nClash + 1 }
  | .comp a b =>
    kb := { kb with
      disj := pushMap (pushMap kb.disj a (b, i)) b (a, i)
      comps := kb.comps.push (a, b, i)
      nClash := kb.nClash + 1
      hasRev := true }
  | .minCard a p n => kb := { kb with minC := pushMap kb.minC a (p, n, i) }
  | .maxCard a p n => kb := { kb with maxC := pushMap kb.maxC a (p, n, i), nClash := kb.nClash + 1 }
  | .subProp p q =>
    kb := { kb with
      subPropD := kb.subPropD.insert (p, q) i
      supP := pushMap kb.supP p (q, i)
      propDir := pushMap (pushMap kb.propDir (2 * p) (2 * q, i)) (2 * p + 1) (2 * q + 1, i)
      propDirDirty := true }
  | .inv p q =>
    let pd := pushMap (pushMap (pushMap (pushMap kb.propDir (2 * p) (2 * q + 1, i)) (2 * p + 1) (2 * q, i))
      (2 * q) (2 * p + 1, i)) (2 * q + 1) (2 * p, i)
    kb := { kb with propDir := pd, propDirDirty := true }
  | .symm p =>
    kb := { kb with propDir := pushMap (pushMap kb.propDir (2 * p) (2 * p + 1, i)) (2 * p + 1) (2 * p, i), propDirDirty := true }
  | .trans p => kb := { kb with transP := kb.transP.insert p i }
  | .inter _ bs =>
    let mut hs : Std.HashMap Nat (Array Nat) := kb.horn
    for b in bs.eraseDups do hs := pushMap hs (3 * b) i
    kb := { kb with horn := hs }
  | .someVal a p d => kb := { kb with someV := pushMap kb.someV a (p, d, i) }
  | .allVal a p d => kb := { kb with allV := pushMap kb.allV a (p, d, i) }
  | .hasVal a p ind => kb := { kb with hasV := pushMap kb.hasV a (p, ind, i) }
  | .hasLit a p v => kb := { kb with hasL := pushMap kb.hasL a (p, v, i), nClash := kb.nClash + 1 }
  | .defn a b p v =>
    kb := { kb with
      hasL := pushMap kb.hasL a (p, v, i)
      defns := kb.defns.push (a, b, p, v, i)
      hasRev := true }
  | .union a bs =>
    kb := { kb with
      unions := pushMap kb.unions a (bs, i)
      nClash := kb.nClash + (if bs.isEmpty then 1 else 0)
      hasRev := true }
  | .someValRev a p d =>
    let k := kb.someVRev.size
    kb := { kb with someVRev := kb.someVRev.push (a, p, d, i), hasRev := true,
                    someVRevByE := pushMap kb.someVRevByE d k, someVRevByQ := pushMap kb.someVRevByQ p k }
  | .allValRev a p d => kb := { kb with allVRev := kb.allVRev.push (a, p, d, i), hasRev := true }
  | .hasValRev a p ind => kb := { kb with hasVRev := kb.hasVRev.push (a, p, ind, i), hasRev := true }
  | .hasLitRev a p v => kb := { kb with hasLRev := kb.hasLRev.push (a, p, v, i), hasRev := true }
  | .minCardRev a p n => kb := { kb with minCRev := kb.minCRev.push (a, p, n, i), hasRev := true }
  | .func p => kb := { kb with funcP := kb.funcP.insert p i, nClash := kb.nClash + 1 }
  | .maxCardRev a p n => kb := { kb with maxCRev := kb.maxCRev.push (a, p, n, i), hasRev := true }
  | .oneOf a is =>
    let mut isds := kb.indSeeds
    for ind in is do isds := pushMap isds ind (3 * a, i)
    kb := { kb with
      indSeeds := isds
      oneOfs := pushMap kb.oneOfs a (is, i)
      nClash := kb.nClash + (if is.isEmpty then 1 else 0)
      hasRev := true }
  | .isA j a => kb := { kb with indSeeds := pushMap kb.indSeeds j (3 * a, i) }
  | .notA j a => kb := { kb with notA := pushMap kb.notA j (a, i) }
  | .edge p j k =>
    kb := { kb with
      indSeeds := pushMap (pushMap kb.indSeeds j (3 * p + 1, i)) k (3 * p + 2, i)
      edges := kb.edges.push (p, j, k, i) }
    if j == k then kb := { kb with loops := kb.loops.push (p, j, i) }
  | .attr p j v =>
    kb := { kb with indSeeds := pushMap kb.indSeeds j (3 * p + 1, i), attrs := kb.attrs.push (p, j, v, i) }
  | .enum p vals => kb := { kb with enums := pushMap kb.enums p (vals, i), nClash := kb.nClash + 1 }
  | .irrefl p => kb := { kb with irrefl := kb.irrefl.insert p i }
  | .unit p u => kb := { kb with units := kb.units.push (p, u, i) }
  | .sameUnit p q => kb := { kb with sameUnit := kb.sameUnit.push (p, q, i) }
  | .overlap a b => kb := { kb with overlaps := kb.overlaps.push (a, b, i) }
  | .diffInd j k =>
    kb := { kb with
      diffInds := kb.diffInds.push (j, k, i)
      diffIndMap := (kb.diffIndMap.insert (j, k) i).insert (k, j) i }
  | .chain p q r => kb := { kb with chains := kb.chains.push (p, q, r, i), hasRev := true }
  | .disjProp p q => kb := { kb with disjProps := kb.disjProps.push (p, q, i), nClash := kb.nClash + 1 }
  | _ => pure ()
  return kb

/-- Seeds with no rule behind them (a hypothetical thing). -/
def hyp (atoms : List Nat) : Array (Nat × Nat) := (atoms.map fun a => (a, 1000000000)).toArray

def noRule : Nat := 1000000000

/-- Rule indices along a directed property reachability map to `target`. -/
def dirPath (m : Std.HashMap Nat (Nat × Nat)) (target : Nat) : Array Nat := Id.run do
  let mut out := #[]
  let mut cur := target
  let mut fuel := 10000
  while fuel > 0 do
    fuel := fuel - 1
    match m.get? cur with
    | some (par, ri) =>
      if ri != noRule then out := out.push ri
      if par == cur then break
      cur := par
    | none => break
  return out

/-- Directed property reachability BFS from `2 * p`. -/
def KB.propDirReachCompute (kb : KB) (p : Nat) : Std.HashMap Nat (Nat × Nat) := Id.run do
  let start := 2 * p
  let init : Std.HashMap Nat (Nat × Nat) := ({} : Std.HashMap Nat (Nat × Nat)).insert start (start, noRule)
  if !kb.propDir.contains start then return init
  let mut seen := init
  let mut queue := #[start]
  let mut k := 0
  while k < queue.size do
    let u := queue[k]!
    k := k + 1
    for (v, ri) in kb.propDir.getD u #[] do
      if !seen.contains v then
        seen := seen.insert v (u, ri)
        queue := queue.push v
  return seen

/-- Precompute directed property reachability and inverse paths for all properties in `kb.propDir`. -/
def KB.refreshPropDirCache (kb : KB) : KB := Id.run do
  if !kb.propDirDirty then return kb
  let mut cache : Std.HashMap Nat (Std.HashMap Nat (Nat × Nat)) := {}
  let mut invCache : Std.HashMap Nat (Array (Nat × Array Nat)) := {}
  for (k, _) in kb.propDir.toArray do
    if k % 2 == 0 then
      let p := k / 2
      let dr := kb.propDirReachCompute p
      cache := cache.insert p dr
      let keys := (dr.toArray.filterMap fun (dk, _) => if dk % 2 == 1 then some dk else none).qsort (· < ·)
      if !keys.isEmpty then
        let invs := keys.map fun dk => (dk / 2, dirPath dr dk)
        invCache := invCache.insert p invs
  return { kb with propDirCache := cache, propInvCache := invCache, propDirDirty := false }

/-- `a ⊆ c` along subclass edges (`sub`, definition, singleton union). -/
def KB.classImplies (kb : KB) (a c : Nat) : Bool := Id.run do
  if a == c then return true
  let goal := 3 * c
  let mut seen : Std.HashSet Nat := {}
  let mut q := #[3 * a]
  let mut i := 0
  while i < q.size do
    let u := q[i]!
    i := i + 1
    for (v, _) in kb.adj.getD u #[] do
      if v % 3 == 0 && !seen.contains v then
        if v == goal then return true
        seen := seen.insert v
        q := q.push v
  return false

/-- Classes that contain every individual.
`maxCardRev a p 0` and `allValRev a p _` both say that no `p` value implies `a`
(an all-values premise is vacuous when there is no value). A domain of `p` on
`c`, with `a ⊆ c`, says a `p` value implies `c`. Every individual is then in `c`.
When `c ⊆ a` as well, `a` is universal too. -/
def KB.universalAtoms (kb : KB) : Array (Nat × Nat) := Id.run do
  let mut out : Array (Nat × Nat) := #[]
  let mut seen : Std.HashSet Nat := {}
  let mut pairs : Array (Nat × Nat × Nat) := #[]
  for (a, p, n, ri) in kb.maxCRev do
    if n == 0 then pairs := pairs.push (a, p, ri)
  for (a, p, _, ri) in kb.allVRev do
    pairs := pairs.push (a, p, ri)
  for (a, p, ri) in pairs do
    for (tgt, _) in kb.adj.getD (3 * p + 1) #[] do
      if tgt % 3 == 0 then
        let c := tgt / 3
        if kb.classImplies a c then
          if !seen.contains (3 * c) then
            seen := seen.insert (3 * c)
            out := out.push (3 * c, ri)
          if kb.classImplies c a && !seen.contains (3 * a) then
            seen := seen.insert (3 * a)
            out := out.push (3 * a, ri)
  -- `a ≡ ¬b` and `a ⊆ m` put everything in `b ∪ m`. A union of those is universal.
  for (a, b, ri) in kb.comps do
    for (u, alts) in kb.unions.toArray do
      for (bs, _) in alts do
        if bs.any (· == b) && bs.any (fun m => m != b && kb.classImplies a m) then
          if !seen.contains (3 * u) then
            seen := seen.insert (3 * u)
            out := out.push (3 * u, ri)
  -- `R ≡ ∃p.U` with `U` universal, and `∀p._ ⊆ R`, is universal: a thing with no
  -- `p` value would sit in the universal restriction and therefore need a `p` value.
  let isUniv (c : Nat) : Bool := Id.run do
    if seen.contains (3 * c) then return true
    for u in seen do
      if u % 3 == 0 && kb.classImplies (u / 3) c && kb.classImplies c (u / 3) then
        return true
    return false
  let mut guard := kb.rules.size + 1
  while guard > 0 do
    guard := guard - 1
    let mut grew := false
    for (a, p, d, ri) in kb.someVRev do
      if seen.contains (3 * a) || !isUniv d then continue
      let hasSome := (kb.someV.getD a #[]).any fun s =>
        s.1 == p && kb.classImplies s.2.1 d && kb.classImplies d s.2.1
      if !hasSome then continue
      let hasAll := kb.allVRev.any fun t =>
        t.2.1 == p && kb.classImplies a t.1 && kb.classImplies t.1 a
      if hasAll then
        seen := seen.insert (3 * a)
        out := out.push (3 * a, ri)
        grew := true
    if !grew then break
  return out

/-- `universalAtoms`, cached when no rule was added since the last `refresh`. -/
def KB.univ (kb : KB) : Array (Nat × Nat) :=
  if kb.univDirty then kb.universalAtoms else kb.univCache

/-- Recompute the caches that depend on the rules (property reachability and
universal atoms), only when a rule was added since they were computed. -/
def KB.refresh (kb : KB) : KB :=
  let kb := kb.refreshPropDirCache
  if kb.univDirty then { kb with univCache := kb.universalAtoms, univDirty := false } else kb

/-- True when a cache is out of date. -/
def KB.dirty (kb : KB) : Bool := kb.propDirDirty || kb.univDirty

def KB.ofRules (rs : Array RuleRec) : KB := (rs.foldl KB.add {}).refresh

def KB.addAll (kb : KB) (rs : Array RuleRec) : KB := (rs.foldl KB.add kb).refresh

/-- Depth-0 breadth-first closure from seeds (edges + `inter`). -/
def KB.close0 (kb : KB) (seeds : Array (Nat × Nat)) (init : Atoms := {}) : Atoms := Id.run do
  let mut seen : Atoms := init
  let mut queue : Array Nat := #[]
  for (s, ri) in kb.univ ++ seeds do
    if !seen.contains s then
      seen := seen.insert s { parent := s, rule := ri }
      queue := queue.push s
  let mut k := 0
  while k < queue.size do
    let u := queue[k]!
    k := k + 1
    for (v, ri) in kb.adj.getD u #[] do
      if !seen.contains v then
        seen := seen.insert v { parent := u, rule := ri }
        queue := queue.push v
    for ri in kb.horn.getD u #[] do
      if let some { rule := .inter a bs, .. } := kb.rules[ri]? then
        let c := 3 * a
        if !seen.contains c && bs.all (fun b => seen.contains (3 * b)) then
          seen := seen.insert c { parent := u, rule := ri }
          queue := queue.push c
  return seen

/-- Rules on the paths from the seeds to `a`: follows every premise of
intersection steps and collects extra justification rules from reverse steps. -/
def pathRules (kb : KB) (S : Atoms) (a : Nat) : Array Nat := Id.run do
  let mut out : Array Nat := #[]
  let mut todo : Array Nat := #[a]
  let mut done : Std.HashSet Nat := {}
  let mut fuel := 100000
  while fuel > 0 do
    fuel := fuel - 1
    let some cur := todo.back? | break
    todo := todo.pop
    if done.contains cur then continue
    done := done.insert cur
    match S.get? cur with
    | none => pure ()
    | some st =>
      if st.rule != noRule then out := out.push st.rule
      for ex in st.extra do
        if ex != noRule then out := out.push ex
      if st.parent == cur then continue
      match kb.rules[st.rule]? with
      | some { rule := .inter _ bs, .. } => for b in bs.reverse do todo := todo.push (3 * b)
      | _ => todo := todo.push st.parent
  return out

/-- All atoms that reach `targets` (reverse closure), nearest first. -/
def KB.belowOrdered (kb : KB) (targets : Array Nat) : Array Nat := Id.run do
  let mut seen : Std.HashSet Nat := {}
  let mut queue := #[]
  for t in targets do
    if !seen.contains t then
      seen := seen.insert t
      queue := queue.push t
  let mut k := 0
  while k < queue.size do
    let u := queue[k]!
    k := k + 1
    for (v, _) in kb.radj.getD u #[] do
      if !seen.contains v then
        seen := seen.insert v
        queue := queue.push v
  return queue

/-- All atoms that reach `targets` (reverse closure). -/
def KB.below (kb : KB) (targets : Array Nat) : Std.HashSet Nat := Id.run do
  let mut seen : Std.HashSet Nat := {}
  let mut queue := #[]
  for t in targets do
    if !seen.contains t then
      seen := seen.insert t
      queue := queue.push t
  let mut k := 0
  while k < queue.size do
    let u := queue[k]!
    k := k + 1
    for (v, _) in kb.radj.getD u #[] do
      if !seen.contains v then
        seen := seen.insert v
        queue := queue.push v
  return seen

def classAtoms (S : Atoms) : Array Nat :=
  (S.toArray.filterMap fun (a, _) => if a % 3 == 0 then some (a / 3) else none).qsort (· < ·)

/-- Properties above `p` by subproperty rules, with the step that reached each. -/
def KB.propUp (kb : KB) (p : Nat) : Std.HashMap Nat (Nat × Nat) := Id.run do
  let mut seen : Std.HashMap Nat (Nat × Nat) := ({} : Std.HashMap Nat (Nat × Nat)).insert p (p, noRule)
  let mut queue := #[p]
  let mut k := 0
  while k < queue.size do
    let u := queue[k]!
    k := k + 1
    for (v, ri) in kb.supP.getD u #[] do
      if !seen.contains v then
        seen := seen.insert v (u, ri)
        queue := queue.push v
  return seen

/-- Directed property reachability from `2 * p`: `2 * q` means `q ∈ propUp p`,
`2 * q + 1` means `q ∈ propInv p`. Uses precomputed `propDirCache` when clean. -/
def KB.propDirReach (kb : KB) (p : Nat) : Std.HashMap Nat (Nat × Nat) :=
  if !kb.propDirDirty then
    match kb.propDirCache.get? p with
    | some dr => dr
    | none => ({} : Std.HashMap Nat (Nat × Nat)).insert (2 * p) (2 * p, noRule)
  else
    kb.propDirReachCompute p

/-- Fast zero-allocation check for whether `q` is forward-reachable from `p`. -/
def KB.propReaches (kb : KB) (p q : Nat) : Bool :=
  if p == q then true
  else if kb.propDir.isEmpty then false
  else if !kb.propDirDirty then
    match kb.propDirCache.get? p with
    | some dr => dr.contains (2 * q)
    | none => false
  else
    (kb.propDirReachCompute p).contains (2 * q)

/-- Fast rule-path lookup from `2 * p` to `2 * q`. -/
def KB.propDirPathTo (kb : KB) (p q : Nat) : Array Nat :=
  if p == q then #[]
  else dirPath (kb.propDirReach p) (2 * q)

/-- Cached inverse properties `(q, dirPath)` where `2 * q + 1` is reachable from `2 * p`. -/
def KB.propInvs (kb : KB) (p : Nat) : Array (Nat × Array Nat) :=
  if kb.propDir.isEmpty then #[]
  else if !kb.propDirDirty then kb.propInvCache.getD p #[]
  else
    let dr := kb.propDirReachCompute p
    let keys := (dr.toArray.filterMap fun (dk, _) => if dk % 2 == 1 then some dk else none).qsort (· < ·)
    keys.map fun dk => (dk / 2, dirPath dr dk)

/-- Classes the subject has a `p`-successor in, following one `someVal` and then
transitive steps. Each entry is `(filler, justification rules)`. -/
def KB.transFillers (kb : KB) (S : Atoms) (p : Nat) (tri : Nat) : Array (Nat × Array Nat) := Id.run do
  let clsList := classAtoms S
  let somes := kb.someV.toArray
  let mut fillers : Array (Nat × Array Nat) := #[]
  let mut seenF : Std.HashSet Nat := {}
  for a in clsList do
    for (q, b, ri) in kb.someV.getD a #[] do
      if kb.propReaches q p && !seenF.contains b then
        seenF := seenF.insert b
        fillers := fillers.push (b, #[tri, ri] ++ kb.propDirPathTo q p ++ pathRules kb S (3 * a))
  let mut i := 0
  let mut guard := kb.rules.size + somes.size + 1
  while i < fillers.size && guard > 0 do
    guard := guard - 1
    let (b, just) := fillers[i]!
    i := i + 1
    for (c, sv) in somes do
      -- the successor is in `b`, hence in `c`, so it has `c`'s `p`-successor
      if kb.classImplies b c then
        for (q, d, ri) in sv do
          if kb.propReaches q p && !seenF.contains d then
            seenF := seenF.insert d
            fillers := fillers.push (d, just.push ri ++ kb.propDirPathTo q p)
  return fillers

/-- A transitive chain of existentials is one existential. `someValRev` on the far
filler then puts the subject in that class. -/
def KB.transAdds (kb : KB) (S : Atoms) : Array (Nat × AtomStep) := Id.run do
  if kb.transP.isEmpty || kb.someV.isEmpty || kb.someVRev.isEmpty then return #[]
  let mut added : Array (Nat × AtomStep) := #[]
  for (p, tri) in kb.transP.toArray do
    let fillers := kb.transFillers S p tri
    for (a, r, e, ri) in kb.someVRev do
      if S.contains (3 * a) || !kb.propReaches p r then continue
      let mut hit := false
      for (f, just) in fillers do
        if hit then break
        if kb.classImplies f e then
          added := added.push (3 * a, { parent := 3 * a, rule := ri, extra := just ++ #[ri] ++ kb.propDirPathTo p r })
          hit := true
  return added

/-- Classes a symmetric `p`-successor inhabits: the named filler, the subject's
`allVal` targets along `p`, then the same one-step transfer iterated. -/
def KB.symSuccAtoms (kb : KB) (S : Atoms) (p : Nat) (filler : Nat) : Array Nat := Id.run do
  let mut seeds : Array (Nat × Nat) := #[(3 * filler, noRule)]
  for c in classAtoms S do
    for (q, d, ri) in kb.allV.getD c #[] do
      if kb.propReaches p q then
        seeds := seeds.push (3 * d, ri)
  let mut seen : Atoms := kb.close0 seeds
  let alls := kb.allV.toArray
  let mut guard := kb.rules.size + 1
  while guard > 0 do
    guard := guard - 1
    let mut extra : Array (Nat × Nat) := #[]
    for a in classAtoms seen do
      for (q, b, _) in kb.someV.getD a #[] do
        if !kb.propReaches q p then continue
        for (c, avs) in alls do
          if kb.classImplies b c then
            for (q2, d, rj) in avs do
              if kb.propReaches p q2 && !seen.contains (3 * d) then
                extra := extra.push (3 * d, rj)
    if extra.isEmpty then break
    seen := kb.close0 extra seen
  return classAtoms seen

/-- Atoms the missed patterns add.
A complement of a class that is exactly "no `q` value", or exactly "every `q` value
is in `d`", has a `q` value. The class may be an auxiliary equivalent to the named one.
A `someVal` whose property is symmetric or has an inverse, into a subclass of a class
whose values along that back-edge lie in `d`, puts the subject in `d`.
A transitive chain of existentials feeds `someValRev`. -/
def KB.patternAdds (kb : KB) (S : Atoms) : Array (Nat × AtomStep) := Id.run do
  let mut added : Array (Nat × AtomStep) := #[]
  let clsList := classAtoms S
  -- Complements of one class are the same class. `comp a b` means `a ≡ ¬b`.
  if kb.comps.size > 1 then
    for i in [:kb.comps.size] do
      let (a, b, ri) := kb.comps[i]!
      for j in [:kb.comps.size] do
        if i == j then continue
        let (c, d, rj) := kb.comps[j]!
        let mut same : Array (Nat × Nat) := #[]
        if a == c && b != d then same := same.push (b, d)
        if b == d && a != c then same := same.push (a, c)
        if a == d && b != c then same := same.push (b, c)
        if b == c && a != d then same := same.push (a, d)
        for (x, y) in same do
          if S.contains (3 * x) && !S.contains (3 * y) then
            added := added.push (3 * y, { parent := 3 * x, rule := rj, extra := #[ri] ++ pathRules kb S (3 * x) })
  -- In `A ≡ ¬B` with `B ≡ ∀p.A`, a member of `A` fails the universal, so it has a
  -- `p` value in `B`. An existential of that value puts the member in its class.
  if !kb.comps.isEmpty && !kb.allV.isEmpty && !kb.allVRev.isEmpty && !kb.someVRev.isEmpty then
    let alls := kb.allV.toArray
    for (ca, cb, rc) in kb.comps do
      let mut sides : Array (Nat × Nat) := #[]
      if S.contains (3 * ca) then sides := sides.push (ca, cb)
      if S.contains (3 * cb) then sides := sides.push (cb, ca)
      for (a, b) in sides do
        if clsList.any fun c => kb.classImplies c b then continue
        for (bc, avs) in alls do
          if kb.classImplies b bc && kb.classImplies bc b then
            for (p, d, rj) in avs do
              if kb.classImplies d a && kb.classImplies a d then
                let hasRev := kb.allVRev.any fun t =>
                  t.2.1 == p && kb.classImplies b t.1 && kb.classImplies t.1 b &&
                    kb.classImplies a t.2.2.1 && kb.classImplies t.2.2.1 a
                if hasRev then
                  for (c, q, e, ri) in kb.someVRev do
                    if !S.contains (3 * c) && kb.propReaches p q && kb.classImplies b e then
                      added := added.push (3 * c, { parent := 3 * a, rule := ri, extra := #[rc, rj, ri] ++ pathRules kb S (3 * a) })
  if !kb.maxCRev.isEmpty || !kb.allVRev.isEmpty then
    for (c, b, rc) in kb.comps do
      let mut neg : Array Nat := #[]
      if S.contains (3 * b) then neg := neg.push c
      if S.contains (3 * c) then neg := neg.push b
      for ncls in neg do
        let side := if ncls == c then 3 * b else 3 * c
        if !kb.maxCRev.isEmpty then
          for (a, q, n, ri) in kb.maxCRev do
            if n == 0 && !S.contains (3 * q + 1) && kb.classImplies a ncls then
              added := added.push (3 * q + 1, { parent := side, rule := ri, extra := #[rc] ++ pathRules kb S side })
        if !kb.allVRev.isEmpty then
          for (a, q, _, ri) in kb.allVRev do
            if !S.contains (3 * q + 1) && kb.classImplies a ncls then
              added := added.push (3 * q + 1, { parent := side, rule := ri, extra := #[rc] ++ pathRules kb S side })
  -- The successor's back-edge (symmetry or an inverse) lands on the subject, so an
  -- all-values restriction on that successor, or on a class it sits in, puts the subject in the target.
  if !kb.someV.isEmpty && !kb.allV.isEmpty && !kb.propDir.isEmpty then
    let alls := kb.allV.toArray
    for a in clsList do
      for (p, b, ri) in kb.someV.getD a #[] do
        let invs := kb.propInvs p
        if invs.isEmpty then continue
        for (bp, ipath) in invs do
          for (c, avs) in alls do
            if kb.classImplies b c then
              for (q, d, rj) in avs do
                if kb.propReaches bp q && !S.contains (3 * d) then
                  added := added.push (3 * d, { parent := 3 * a, rule := rj, extra := #[ri, rj] ++ ipath ++ pathRules kb S (3 * a) })
        -- The successor also sits in the subject's all-values targets. Close that
        -- and transfer again: one hop is not enough when the filler's own successor
        -- is what lands in the universal restriction.
        let sym := invs.any fun e => e.1 == p
        if sym && !kb.allV.isEmpty then
          for s in kb.symSuccAtoms S p b do
            for (c, avs) in alls do
              if kb.classImplies s c then
                for (q, d, rj) in avs do
                  if kb.propReaches p q && !S.contains (3 * d) then
                    added := added.push (3 * d, { parent := 3 * a, rule := rj, extra := #[ri, rj] ++ pathRules kb S (3 * a) })
  -- Functional inverse: the witness's only back-edge is the subject, so an
  -- existential of the witness along that inverse puts the subject in the filler.
  if !kb.someV.isEmpty && !kb.funcP.isEmpty && !kb.propDir.isEmpty then
    let somes := kb.someV.toArray
    for a in clsList do
      for (p, b, ri) in kb.someV.getD a #[] do
        for (bp, ipath) in kb.propInvs p do
          if kb.funcP.contains bp then
            for (c, sv) in somes do
              if kb.classImplies b c then
                for (q, d, rj) in sv do
                  if kb.propReaches q bp && !S.contains (3 * d) then
                    added := added.push (3 * d, { parent := 3 * a, rule := rj, extra := #[ri, rj] ++ ipath ++ pathRules kb S (3 * a) })
  -- Inverse of a transitive property. A `p`-successor in `∀q.D` (`q` inverse to `p`)
  -- puts every `q`-value of the subject in `D`, so the reverse universal fires.
  if !kb.someV.isEmpty && !kb.allV.isEmpty && !kb.allVRev.isEmpty && !kb.transP.isEmpty && !kb.propDir.isEmpty then
    let alls := kb.allV.toArray
    for a in clsList do
      for (p, b, ri) in kb.someV.getD a #[] do
        if !kb.transP.contains p then continue
        for (q, ipath) in kb.propInvs p do
          for (c, avs) in alls do
            if kb.classImplies b c then
              for (q2, d, rj) in avs do
                if kb.propReaches q q2 then
                  for (e, r, f, rk) in kb.allVRev do
                    if kb.propReaches r q && !S.contains (3 * e) && kb.classImplies d f then
                      added := added.push (3 * e, { parent := 3 * a, rule := rk, extra := #[ri, rj, rk] ++ ipath ++ pathRules kb S (3 * a) })
  -- Symmetric and transitive: every value is connected to the known one, so an
  -- all-values restriction on that value holds for the subject, and the reverse fires.
  if !kb.someV.isEmpty && !kb.allV.isEmpty && !kb.allVRev.isEmpty && !kb.transP.isEmpty then
    let alls := kb.allV.toArray
    for a in clsList do
      for (q, b, ri) in kb.someV.getD a #[] do
        let sym := (kb.propInvs q).any (fun e => e.1 == q)
        if sym && kb.transP.contains q then
          for (c, avs) in alls do
            if kb.classImplies b c then
              for (q2, d, rj) in avs do
                if kb.propReaches q q2 then
                  for (e, r, f, rk) in kb.allVRev do
                    if r == q && !S.contains (3 * e) && kb.classImplies d f then
                      added := added.push (3 * e, { parent := 3 * a, rule := rk, extra := #[ri, rj, rk] ++ pathRules kb S (3 * a) })
  for (atom, st) in kb.transAdds S do
    if !S.contains atom then
      added := added.push (atom, st)
  return added

/-- Individuals reachable from `i` along transitive property `q`, with rule
provenance (`ind -> (prevInd, edgeRules)`). -/
def KB.indTransMap (kb : KB) (q i : Nat) : Std.HashMap Nat (Nat × Array Nat) := Id.run do
  let mut seen : Std.HashMap Nat (Nat × Array Nat) := ({} : Std.HashMap Nat (Nat × Array Nat)).insert i (i, #[])
  let some tri := kb.transP.get? q | return seen
  let mut adjI : Std.HashMap Nat (Array (Nat × Array Nat)) := {}
  for (r', u, v, ei) in kb.edges do
    let dr := kb.propDirReach r'
    if dr.contains (2 * q) then
      adjI := pushMap adjI u (v, #[tri, ei] ++ dirPath dr (2 * q))
    if dr.contains (2 * q + 1) then
      adjI := pushMap adjI v (u, #[tri, ei] ++ dirPath dr (2 * q + 1))
  let mut queue := #[i]
  let mut k := 0
  while k < queue.size do
    let u := queue[k]!
    k := k + 1
    for (v, rs) in adjI.getD u #[] do
      if !seen.contains v then
        seen := seen.insert v (u, rs)
        queue := queue.push v
  return seen

def indTransPath (m : Std.HashMap Nat (Nat × Array Nat)) (j : Nat) : Array Nat := Id.run do
  let mut out := #[]
  let mut cur := j
  let mut fuel := 10000
  while fuel > 0 do
    fuel := fuel - 1
    match m.get? cur with
    | some (par, rs) =>
      out := out ++ rs
      if par == cur then break
      cur := par
    | none => break
  return out

/-- Check if `q` and `p` share a functional or `maxCard ≤ 1` superproperty active on `S`. -/
def KB.atMostOne (kb : KB) (S : Atoms) (clsList : Array Nat)
    (q : Nat) (drQ : Std.HashMap Nat (Nat × Nat)) (p : Nat) : Option (Array Nat) := Id.run do
  if kb.funcP.isEmpty && kb.maxC.isEmpty then return none
  if !kb.funcP.isEmpty then
    for (f, rf) in kb.funcP.toArray do
      if (f == q || drQ.contains (2 * f)) && kb.propReaches p f then
        return some (#[rf] ++ dirPath drQ (2 * f) ++ kb.propDirPathTo p f)
  if !kb.maxC.isEmpty then
    for b in clsList do
      for (f, m, rf) in kb.maxC.getD b #[] do
        if m <= 1 && (f == q || drQ.contains (2 * f)) && kb.propReaches p f then
          return some (#[rf] ++ pathRules kb S (3 * b) ++ dirPath drQ (2 * f) ++ kb.propDirPathTo p f)
  return none

/-- `e` is exactly the things with no `p` value (both directions of `maxCardinality 0`). -/
def KB.noValue (kb : KB) (e p : Nat) : Bool := Id.run do
  let mut hasMax := false
  let mut hasRev := false
  for (a, q, n, _) in kb.maxCRev do
    if n == 0 && q == p && kb.classImplies a e && kb.classImplies e a then hasRev := true
  for (a, arr) in kb.maxC.toArray do
    if kb.classImplies a e && kb.classImplies e a then
      for (q, m, _) in arr do
        if m == 0 && q == p then hasMax := true
  return hasMax && hasRev

/-- `e` also requires a `p` value, so together with `noValue` it is empty and `p` is total. -/
def KB.cardUnsat (kb : KB) (e p : Nat) : Bool := Id.run do
  if !kb.noValue e p then return false
  for (a, arr) in kb.minC.toArray do
    if kb.classImplies a e && kb.classImplies e a then
      for (q, n, _) in arr do
        if n > 0 && q == p then return true
  return false

/-- A contradiction among the atoms of one thing: the rules behind it, or none. -/
def KB.clash0 (kb : KB) (S : Atoms) (clsList? : Option (Array Nat) := none) : Option (Array Nat) := Id.run do
  if kb.nClash == 0 && kb.someVRev.isEmpty then return none
  let clsList := clsList?.getD (classAtoms S)
  -- ∀p.E with E empty and `p` total (the empty class is exactly "no `p` value") is empty.
  if !kb.allV.isEmpty then
    for c in clsList do
      for (p, d, ri) in kb.allV.getD c #[] do
        if kb.cardUnsat d p then
          return some (#[ri] ++ pathRules kb S (3 * c))
  -- Symmetric `∃p.B ≡ (≤0 p)`: a member of `B` would be a `p` value of its pair.
  if !kb.someVRev.isEmpty && !kb.propDir.isEmpty then
    for (a, p, b, ri) in kb.someVRev do
      if S.contains (3 * b) && kb.noValue a p then
        let sym := (kb.propInvs p).any fun e => e.1 == p
        let fwd := (kb.someV.getD a #[]).any fun s => s.1 == p && s.2.1 == b
        if sym && fwd then
          return some (#[ri] ++ pathRules kb S (3 * b))
  for a in clsList do
    if !kb.disj.isEmpty then
      for (b, ri) in kb.disj.getD a #[] do
        if S.contains (3 * b) then
          return some (#[ri] ++ pathRules kb S (3 * a) ++ pathRules kb S (3 * b))
    if !kb.unions.isEmpty then
      for (bs, ri) in kb.unions.getD a #[] do
        if bs.isEmpty then
          return some (#[ri] ++ pathRules kb S (3 * a))
    if !kb.oneOfs.isEmpty then
      for (is, ri) in kb.oneOfs.getD a #[] do
        if is.isEmpty then
          return some (#[ri] ++ pathRules kb S (3 * a))
    if !kb.hasL.isEmpty then
      for (p, v, ri) in kb.hasL.getD a #[] do
        if !kb.enums.isEmpty then
          let dr := kb.propDirReach p
          for (k, _) in dr.toArray do
            if k % 2 == 0 then
              let q := k / 2
              for (vals, rj) in kb.enums.getD q #[] do
                if !vals.contains v then
                  return some (#[ri, rj] ++ pathRules kb S (3 * a) ++ dirPath dr (2 * q))
        if !kb.funcP.isEmpty || !kb.maxC.isEmpty then
          let dr := kb.propDirReach p
          for b in clsList do
            for (p2, v2, rj) in kb.hasL.getD b #[] do
              if v2 != v then
                if let some amoEx := kb.atMostOne S clsList p dr p2 then
                  return some (#[ri, rj] ++ pathRules kb S (3 * a) ++ pathRules kb S (3 * b) ++ amoEx)
    if !kb.minC.isEmpty then
      for (p, n, ri) in kb.minC.getD a #[] do
        if n > 1 && !kb.funcP.isEmpty then
          let dr := kb.propDirReach p
          for (k, _) in dr.toArray do
            if k % 2 == 0 then
              if let some rj := kb.funcP.get? (k / 2) then
                return some (#[ri, rj] ++ dirPath dr k ++ pathRules kb S (3 * a))
        if !kb.maxC.isEmpty then
          for b in clsList do
            for (q, m, rj) in kb.maxC.getD b #[] do
              if m < n && kb.propReaches p q then
                return some (#[ri, rj] ++ kb.propDirPathTo p q ++ pathRules kb S (3 * a) ++ pathRules kb S (3 * b))
    if !kb.maxC.isEmpty then
      for (p, m, ri) in kb.maxC.getD a #[] do
        if m == 0 && S.contains (3 * p + 1) then
          return some (#[ri] ++ pathRules kb S (3 * a) ++ pathRules kb S (3 * p + 1))
  -- A pair of a property below both of two disjoint properties.
  for (p, q, ri) in kb.disjProps do
    for (k, _) in S.toArray do
      if k % 3 != 0 then
        let s := k / 3
        if kb.propReaches s p && kb.propReaches s q then
          return some (#[ri] ++ pathRules kb S k ++ kb.propDirPathTo s p ++ kb.propDirPathTo s q)
  return none

/-- Values a thing with atoms `S` must have: `(p, optClass, optInd, ruleIdx, classAtom)`. -/
def KB.needs (kb : KB) (S : Atoms) (clsList? : Option (Array Nat) := none) :
    Array (Nat × Option Nat × Option Nat × Nat × Nat) := Id.run do
  if kb.someV.isEmpty && kb.minC.isEmpty && kb.hasV.isEmpty && kb.hasL.isEmpty then return #[]
  let mut out := #[]
  for a in clsList?.getD (classAtoms S) do
    let a3 := 3 * a
    if !kb.someV.isEmpty then
      for (p, d, ri) in kb.someV.getD a #[] do out := out.push (p, some d, none, ri, a3)
    if !kb.minC.isEmpty then
      for (p, n, ri) in kb.minC.getD a #[] do
        if n > 0 then out := out.push (p, none, none, ri, a3)
    if !kb.hasV.isEmpty then
      for (p, ind, ri) in kb.hasV.getD a #[] do out := out.push (p, none, some ind, ri, a3)
    if !kb.hasL.isEmpty then
      for (p, _, ri) in kb.hasL.getD a #[] do out := out.push (p, none, none, ri, a3)
  return out

/-- Build seeds for a `p`-value of a thing with atoms `S`, plus the extra
justification rules from `allVal` and `propDir`. -/
def KB.valSeedsWith (kb : KB) (S : Atoms) (p : Nat) (d? : Option Nat) (ind? : Option Nat) (ri : Nat)
    (activeAllV? : Option (Array (Nat × Nat × Nat × Nat)) := none)
    (clsList? : Option (Array Nat) := none) :
    Array (Nat × Nat) × Array Nat := Id.run do
  let mut seeds : Array (Nat × Nat) := #[(3 * p + 2, ri)]
  let mut extra : Array Nat := #[]
  if let some d := d? then seeds := seeds.push (3 * d, ri)
  if let some ind := ind? then
    for s in kb.indSeeds.getD ind #[] do seeds := seeds.push s
  for (q, invPath) in kb.propInvs p do
    seeds := seeds.push (3 * q + 1, noRule)
    extra := extra ++ invPath
    -- q(witness, subject). The subject is in each class of `S`, so the witness
    -- is in every existential along `q` whose filler contains one of those classes.
    if !kb.someVRev.isEmpty then
      for c in clsList?.getD (classAtoms S) do
        for (a, r, e, rv) in kb.someVRev do
          if kb.propReaches q r && kb.classImplies c e then
            seeds := seeds.push (3 * a, rv)
            extra := extra ++ #[rv] ++ kb.propDirPathTo q r
  if !kb.allV.isEmpty then
    match activeAllV? with
    | some activeAllV =>
      for (b, q, e, rj) in activeAllV do
        if kb.propReaches p q then
          seeds := seeds.push (3 * e, rj)
          extra := extra ++ #[rj] ++ pathRules kb S (3 * b) ++ kb.propDirPathTo p q
    | none =>
      for b in clsList?.getD (classAtoms S) do
        for (q, e, rj) in kb.allV.getD b #[] do
          if kb.propReaches p q then
            seeds := seeds.push (3 * e, rj)
            extra := extra ++ #[rj] ++ pathRules kb S (3 * b) ++ kb.propDirPathTo p q
  return (seeds, extra)

/-- Layered closure and clash matching `engine` in `Judge.lean`, structurally
recursive on depth `d`. Returns `(closeFn, clashFn, closeClashFn)`.
`allowBranch` enables `comp` and `oneOf` case-splits; `allowUnion` enables
`union` case-splits (at top level and one level inside value restrictions,
never nested inside another branch). -/
def KB.engineD (kb0 : KB) (allowBranch : Bool) (allowUnion : Bool := allowBranch) :
    Nat → (Array (Nat × Nat) → Atoms) × (Atoms → Option (Array Nat)) × (Array (Nat × Nat) → Atoms × Option (Array Nat))
  | 0 =>
    let kb := if kb0.dirty then kb0.refresh else kb0
    let close0Fn (seeds : Array (Nat × Nat)) := kb.close0 seeds
    let clash0Fn (S : Atoms) := kb.clash0 S
    let cc0Fn (seeds : Array (Nat × Nat)) :=
      let S := kb.close0 seeds
      (S, kb.clash0 S)
    (close0Fn, clash0Fn, cc0Fn)
  | d + 1 =>
    let kb := if kb0.dirty then kb0.refresh else kb0
    let (brClose, brClash, brCC) := kb.engineD false false d
    let (valClose, _valClash, valCC) :=
      if d >= 1 then kb.engineD false true d
      else (brClose, brClash, brCC)
    let closeCore (seeds : Array (Nat × Nat)) (wantClash : Bool) :
        Atoms × Option (Array Nat) × Option (Array Nat) × Bool × Bool := Id.run do
      let mut S := kb.close0 seeds
      -- Patterns that are not reverse rules (symmetric some/all) still run when
      -- `hasRev` is false. Complement patterns need the reverse rules that set it.
      let mut guard := kb.rules.size + 1
      while guard > 0 do
        guard := guard - 1
        let mut seeds2 : Array (Nat × Nat) := #[]
        for (atom, st) in kb.patternAdds S do
          if !S.contains atom then
            seeds2 := seeds2.push (atom, st.rule)
        if seeds2.isEmpty then break
        S := kb.close0 seeds2 S
      if !kb.hasRev then return (S, none, none, false, false)
      let mut fuel := kb.rules.size + 1
      let mut lastAllVCount : Nat := 0
      let mut someVCache : Std.HashMap (Nat × Option Nat) (Array Nat × Atoms) := {}
      let mut someVIndCache : Std.HashMap (Nat × Nat) (Array Nat × Atoms) := {}
      let mut allVCache : Std.HashMap Nat (Array (Nat × Nat) × Array Nat × Atoms × Option (Array Nat)) := {}
      let mut allVHasCache : Std.HashMap (Nat × Nat) Atoms := {}
      let mut allVSomeCache : Std.HashMap (Nat × Nat) (Array Nat × Atoms) := {}
      let mut unionClash? : Option (Array Nat) := none
      let mut oneOfClash? : Option (Array Nat) := none
      let mut unionsChecked := false
      let mut oneOfsChecked := false
      while fuel > 0 do
        fuel := fuel - 1
        let mut added : Array (Nat × AtomStep) := #[]
        let clsList := classAtoms S
        let mut activeAllV : Array (Nat × Nat × Nat × Nat) := #[]
        if !kb.allV.isEmpty then
          for b in clsList do
            for (q, e, rj) in kb.allV.getD b #[] do
              activeAllV := activeAllV.push (b, q, e, rj)
        if activeAllV.size != lastAllVCount then
          lastAllVCount := activeAllV.size
          someVCache := {}
          someVIndCache := {}
          allVCache := {}
          allVHasCache := {}
          allVSomeCache := {}
        -- 1. hasValRev
        if !kb.hasVRev.isEmpty && !kb.hasV.isEmpty then
          let mut hasVs : Array (Nat × Nat × Nat × Nat) := #[]
          for c in clsList do
            for (p, i, rj) in kb.hasV.getD c #[] do hasVs := hasVs.push (c, p, i, rj)
          if !hasVs.isEmpty then
            for (a, q, j, ri) in kb.hasVRev do
              if S.contains (3 * a) then continue
              for (c, p, i, rj) in hasVs do
                if kb.propReaches p q then
                  let tm := kb.indTransMap q i
                  if tm.contains j then
                    let ex := #[rj] ++ pathRules kb S (3 * c) ++ kb.propDirPathTo p q ++ indTransPath tm j
                    added := added.push (3 * a, { parent := 3 * a, rule := ri, extra := ex })
                    break
        -- 2. hasLitRev & defn
        if (!kb.hasLRev.isEmpty || !kb.defns.isEmpty) && !kb.hasL.isEmpty then
          let mut hasLs : Array (Nat × Nat × String × Nat) := #[]
          for c in clsList do
            for (p, v, rj) in kb.hasL.getD c #[] do hasLs := hasLs.push (c, p, v, rj)
          if !hasLs.isEmpty then
            for (a, q, v, ri) in kb.hasLRev do
              if S.contains (3 * a) then continue
              for (c, p, v', rj) in hasLs do
                if v' == v && kb.propReaches p q then
                  let ex := #[rj] ++ pathRules kb S (3 * c) ++ kb.propDirPathTo p q
                  added := added.push (3 * a, { parent := 3 * a, rule := ri, extra := ex })
                  break
            for (a, b, q, v, ri) in kb.defns do
              if S.contains (3 * a) || !S.contains (3 * b) then continue
              for (c, p, v', rj) in hasLs do
                if v' == v && kb.propReaches p q then
                  let ex := #[rj] ++ pathRules kb S (3 * b) ++ pathRules kb S (3 * c) ++ kb.propDirPathTo p q
                  added := added.push (3 * a, { parent := 3 * a, rule := ri, extra := ex })
                  break
        -- 3. minCardRev
        if !kb.minCRev.isEmpty then
          let mut mins : Array (Nat × Nat × Nat × Nat) := #[]
          if !kb.minC.isEmpty then
            for c in clsList do
              for (p, m, rj) in kb.minC.getD c #[] do mins := mins.push (c, p, m, rj)
          for (a, q, n, ri) in kb.minCRev do
            if S.contains (3 * a) then continue
            if n == 0 then
              added := added.push (3 * a, { parent := 3 * a, rule := ri })
            else
              let mut hit := false
              for (c, p, m, rj) in mins do
                if n <= m && kb.propReaches p q then
                  let ex := #[rj] ++ pathRules kb S (3 * c) ++ kb.propDirPathTo p q
                  added := added.push (3 * a, { parent := 3 * a, rule := ri, extra := ex })
                  hit := true; break
              if !hit && kb.nClash > 0 && (!kb.someV.isEmpty || !kb.hasV.isEmpty) then
                let mut cands : Array (Array (Nat × Nat) × Array Nat) := #[]
                for c in clsList do
                  for (p, dClass, rj) in kb.someV.getD c #[] do
                    if kb.propReaches p q then
                      let (vs, ve) := kb.valSeedsWith S p (some dClass) none rj (some activeAllV) (some clsList)
                      let ex := #[rj] ++ pathRules kb S (3 * c) ++ kb.propDirPathTo p q ++ ve
                      cands := cands.push (vs, ex)
                  for (p, ind, rj) in kb.hasV.getD c #[] do
                    if kb.propReaches p q then
                      let (vs, ve) := kb.valSeedsWith S p none (some ind) rj (some activeAllV) (some clsList)
                      let ex := #[rj] ++ pathRules kb S (3 * c) ++ kb.propDirPathTo p q ++ ve
                      cands := cands.push (vs, ex)
                if cands.size >= n then
                  let mut picked : Array (Array (Nat × Nat) × Array Nat) := #[]
                  let mut clashEx : Array Nat := #[]
                  for (cs, cex) in cands do
                    let mut disjAll := true
                    let mut pairEx : Array Nat := #[]
                    for (ps, _) in picked do
                      match (valCC (cs ++ ps)).2 with
                      | some cr => pairEx := pairEx ++ cr
                      | none => disjAll := false; break
                    if disjAll then
                      picked := picked.push (cs, cex)
                      clashEx := clashEx ++ pairEx
                      if picked.size >= n then break
                  if picked.size >= n then
                    let mut ex := clashEx
                    for (_, pex) in picked do ex := ex ++ pex
                    added := added.push (3 * a, { parent := 3 * a, rule := ri, extra := ex })
        -- 3b. maxCardRev
        if !kb.maxCRev.isEmpty then
          let mut maxs : Array (Nat × Nat × Nat × Nat) := #[]
          if !kb.maxC.isEmpty then
            for c in clsList do
              for (p, m, rj) in kb.maxC.getD c #[] do maxs := maxs.push (c, p, m, rj)
          for (a, q, n, ri) in kb.maxCRev do
            if S.contains (3 * a) then continue
            let mut hit := false
            for (c, p, m, rj) in maxs do
              if m <= n && kb.propReaches q p then
                let ex := #[rj] ++ pathRules kb S (3 * c) ++ kb.propDirPathTo q p
                added := added.push (3 * a, { parent := 3 * a, rule := ri, extra := ex })
                hit := true; break
            if !hit && 1 <= n && !kb.funcP.isEmpty then
              for (p, rj) in kb.funcP.toArray do
                if kb.propReaches q p then
                  let ex := #[rj] ++ kb.propDirPathTo q p
                  added := added.push (3 * a, { parent := 3 * a, rule := ri, extra := ex })
                  break
        -- 4. someValRev
        if !kb.someVRev.isEmpty && (!kb.someV.isEmpty || !kb.minC.isEmpty || !kb.hasV.isEmpty) then
          let mut somes : Array (Nat × Nat × Option Nat × Option Nat × Nat) := #[]
          for c in clsList do
            if !kb.someV.isEmpty then
              for (p, dClass, rj) in kb.someV.getD c #[] do somes := somes.push (c, p, some dClass, none, rj)
            if !kb.minC.isEmpty then
              for (p, m, rj) in kb.minC.getD c #[] do
                if m > 0 then somes := somes.push (c, p, none, none, rj)
            if !kb.hasV.isEmpty then
              for (p, ind, rj) in kb.hasV.getD c #[] do somes := somes.push (c, p, none, some ind, rj)
          if !somes.isEmpty && somes.all (·.2.2.2.1.isNone) then
            -- Indexed form of the loop below, for values without a named
            -- individual: the same first value in `somes` order that reaches `q`
            -- and whose closure holds `e`, found through an atom index instead
            -- of scanning every value for every reverse rule.
            let mut qList : Array Nat := #[]
            for (q, ks) in kb.someVRevByQ.toArray do
              if ks.any fun k => !S.contains (3 * kb.someVRev[k]!.1) then qList := qList.push q
            if !qList.isEmpty then
              let mut sys : Array (Array Nat × Atoms) := #[]
              let mut byAtom : Std.HashMap Nat (Array Nat) := {}
              let mut ks : Array Nat := #[]
              for i in [0:somes.size] do
                let (_, p, d?, _, _) := somes[i]!
                if !(qList.any fun q => kb.propReaches p q) then
                  sys := sys.push (#[], {})
                  continue
                let (vextra, Sy) ← match someVCache.get? (p, d?) with
                  | some cached => pure cached
                  | none =>
                    let (vseeds, ve) := kb.valSeedsWith S p d? none noRule (some activeAllV) (some clsList)
                    let sy := valClose vseeds
                    someVCache := someVCache.insert (p, d?) (ve, sy)
                    pure (ve, sy)
                sys := sys.push (vextra, Sy)
                for (x, _) in Sy.toArray do
                  if x % 3 == 0 then
                    if let some rks := kb.someVRevByE.get? (x / 3) then
                      if !byAtom.contains x then ks := ks ++ rks
                      byAtom := pushMap byAtom x i
              -- the reverse rules whose filler is in some value's closure, in rule order
              for k in ks.qsort (· < ·) do
                let (a, q, e, ri) := kb.someVRev[k]!
                if S.contains (3 * a) then continue
                for i in byAtom.getD (3 * e) #[] do
                  let (c, p, _, _, rj) := somes[i]!
                  if kb.propReaches p q then
                    let (vextra, Sy) := sys[i]!
                    let ex := #[rj] ++ pathRules kb S (3 * c) ++ kb.propDirPathTo p q ++
                      vextra ++ pathRules kb Sy (3 * e)
                    added := added.push (3 * a, { parent := 3 * a, rule := ri, extra := ex })
                    break
          else if !somes.isEmpty then
            for (a, q, e, ri) in kb.someVRev do
              if S.contains (3 * a) then continue
              let mut hit := false
              for (c, p, d?, ind?, rj) in somes do
                if hit then break
                if !kb.propReaches p q then continue
                match ind? with
                | some ind =>
                  let tm := kb.indTransMap q ind
                  for (j, _) in tm.toArray do
                    let (vextra, Sy) ← match someVIndCache.get? (q, j) with
                      | some cached => pure cached
                      | none =>
                        let (vseeds, ve) := kb.valSeedsWith S q none (some j) noRule (some activeAllV) (some clsList)
                        let sy := valClose vseeds
                        someVIndCache := someVIndCache.insert (q, j) (ve, sy)
                        pure (ve, sy)
                    if Sy.contains (3 * e) then
                      let ex := #[rj] ++ pathRules kb S (3 * c) ++ kb.propDirPathTo p q ++
                        indTransPath tm j ++ vextra ++ pathRules kb Sy (3 * e)
                      added := added.push (3 * a, { parent := 3 * a, rule := ri, extra := ex })
                      hit := true; break
                | none =>
                  let (vextra, Sy) ← match someVCache.get? (p, d?) with
                    | some cached => pure cached
                    | none =>
                      let (vseeds, ve) := kb.valSeedsWith S p d? none noRule (some activeAllV) (some clsList)
                      let sy := valClose vseeds
                      someVCache := someVCache.insert (p, d?) (ve, sy)
                      pure (ve, sy)
                  if Sy.contains (3 * e) then
                    let ex := #[rj] ++ pathRules kb S (3 * c) ++ kb.propDirPathTo p q ++
                      vextra ++ pathRules kb Sy (3 * e)
                    added := added.push (3 * a, { parent := 3 * a, rule := ri, extra := ex })
                    hit := true
        -- 4b. chain: a required `p'` value (`p' ⊑ p`) that has a `q` value makes an `r` value
        if !kb.chains.isEmpty && (!kb.someV.isEmpty || !kb.minC.isEmpty || !kb.hasV.isEmpty) then
          let mut cands : Array (Nat × Nat × Option Nat × Option Nat × Nat) := #[]
          for c in clsList do
            if !kb.someV.isEmpty then
              for (p, dClass, rj) in kb.someV.getD c #[] do cands := cands.push (c, p, some dClass, none, rj)
            if !kb.minC.isEmpty then
              for (p, m, rj) in kb.minC.getD c #[] do
                if m > 0 then cands := cands.push (c, p, none, none, rj)
            if !kb.hasV.isEmpty then
              for (p, ind, rj) in kb.hasV.getD c #[] do cands := cands.push (c, p, none, some ind, rj)
          if !cands.isEmpty then
            let mut chainCache : Std.HashMap (Nat × Option Nat × Option Nat) (Array Nat × Atoms) := {}
            for (p, q, r, ri) in kb.chains do
              if S.contains (3 * r + 1) then continue
              for (c, p', d?, ind?, rj) in cands do
                if !kb.propReaches p' p then continue
                let (vextra, Sy) ← match chainCache.get? (p', d?, ind?) with
                  | some cached => pure cached
                  | none =>
                    let (vseeds, ve) := kb.valSeedsWith S p' d? ind? noRule (some activeAllV) (some clsList)
                    let sy := valClose vseeds
                    chainCache := chainCache.insert (p', d?, ind?) (ve, sy)
                    pure (ve, sy)
                if Sy.contains (3 * q + 1) then
                  let ex := #[rj] ++ pathRules kb S (3 * c) ++ kb.propDirPathTo p' p ++
                    vextra ++ pathRules kb Sy (3 * q + 1)
                  added := added.push (3 * r + 1, { parent := 3 * r + 1, rule := ri, extra := ex })
                  break
        -- 5. allValRev
        if !kb.allVRev.isEmpty then
          let mut zeros : Array (Nat × Nat × Nat) := #[]
          let mut hasVs : Array (Nat × Nat × Nat × Nat) := #[]
          let mut someVs : Array (Nat × Nat × Nat × Nat) := #[]
          for c in clsList do
            if !kb.maxC.isEmpty then
              for (p, m, rj) in kb.maxC.getD c #[] do
                if m == 0 then zeros := zeros.push (c, p, rj)
            if !kb.hasV.isEmpty then
              for (p, ind, rj) in kb.hasV.getD c #[] do hasVs := hasVs.push (c, p, ind, rj)
            if !kb.someV.isEmpty then
              for (p, dClass, rj) in kb.someV.getD c #[] do someVs := someVs.push (c, p, dClass, rj)
          for (a, q, e, ri) in kb.allVRev do
            if S.contains (3 * a) then continue
            let mut hit := false
            let (vseeds, vextra, Svq, svqClash) ← match allVCache.get? q with
              | some cached => pure cached
              | none =>
                let (vs, ve) := kb.valSeedsWith S q none none noRule (some activeAllV) (some clsList)
                let (svq, cr?) := valCC vs
                allVCache := allVCache.insert q (vs, ve, svq, cr?)
                pure (vs, ve, svq, cr?)
            if Svq.contains (3 * e) then
              let ex := vextra ++ pathRules kb Svq (3 * e)
              added := added.push (3 * a, { parent := 3 * a, rule := ri, extra := ex })
              hit := true
            else if let some cr := svqClash then
              added := added.push (3 * a, { parent := 3 * a, rule := ri, extra := vextra ++ cr })
              hit := true
            if !hit && !zeros.isEmpty then
              for (c, p, rj) in zeros do
                if kb.propReaches q p then
                  let ex := #[rj] ++ pathRules kb S (3 * c) ++ kb.propDirPathTo q p
                  added := added.push (3 * a, { parent := 3 * a, rule := ri, extra := ex })
                  hit := true; break
            if !hit && !hasVs.isEmpty && (!kb.funcP.isEmpty || !kb.maxC.isEmpty) then
              let drQ := kb.propDirReach q
              for (c, p, ind, rj) in hasVs do
                if let some amoEx := kb.atMostOne S clsList q drQ p then
                  let Sy ← match allVHasCache.get? (q, ind) with
                    | some cached => pure cached
                    | none =>
                      let iseeds := kb.indSeeds.getD ind #[] ++ vseeds
                      let sy := valClose iseeds
                      allVHasCache := allVHasCache.insert (q, ind) sy
                      pure sy
                  if Sy.contains (3 * e) then
                    let ex := #[rj] ++ pathRules kb S (3 * c) ++ amoEx ++ vextra ++ pathRules kb Sy (3 * e)
                    added := added.push (3 * a, { parent := 3 * a, rule := ri, extra := ex })
                    hit := true; break
            if !hit && !someVs.isEmpty && (!kb.funcP.isEmpty || !kb.maxC.isEmpty) then
              let drQ := kb.propDirReach q
              for (c, p, dClass, rj) in someVs do
                if let some amoEx := kb.atMostOne S clsList q drQ p then
                  let (dextra, Sy) ← match allVSomeCache.get? (q, dClass) with
                    | some cached => pure cached
                    | none =>
                      let (dseeds, de) := kb.valSeedsWith S q (some dClass) none noRule (some activeAllV) (some clsList)
                      let sy := valClose dseeds
                      allVSomeCache := allVSomeCache.insert (q, dClass) (de, sy)
                      pure (de, sy)
                  if Sy.contains (3 * e) then
                    let ex := #[rj] ++ pathRules kb S (3 * c) ++ amoEx ++ dextra ++ pathRules kb Sy (3 * e)
                    added := added.push (3 * a, { parent := 3 * a, rule := ri, extra := ex })
                    hit := true; break
        for (atom, st) in kb.patternAdds S do
          if !S.contains atom then
            added := added.push (atom, st)
        -- Only run expensive branching rules (comp, union, oneOf) once non-branching rules reach fixpoint
        if added.isEmpty then
          let needComp := allowBranch && !kb.comps.isEmpty && kb.nClash > 0
          let needUnion := allowUnion && !kb.unions.isEmpty
          let needOneOf := allowBranch && !kb.oneOfs.isEmpty
          if needComp || needUnion || needOneOf then
            let sSeeds := S.toArray.map fun (u, _) => (u, noRule)
            -- 6. comp (only when branching is allowed)
            if needComp then
              let mut allSPath? : Option (Array Nat) := none
              let getAllSPath := fun (cur : Option (Array Nat)) =>
                match cur with
                | some p => (p, some p)
                | none =>
                  let p := Id.run do
                    let mut out := #[]
                    for (u, _) in S.toArray do out := out ++ pathRules kb S u
                    return out
                  (p, some p)
              for (a, b, ri) in kb.comps do
                if !S.contains (3 * a) then
                  if let some cr := (brCC (sSeeds.push (3 * b, noRule))).2 then
                    let (sp, cache') := getAllSPath allSPath?
                    allSPath? := cache'
                    added := added.push (3 * a, { parent := 3 * a, rule := ri, extra := cr ++ sp })
                if !S.contains (3 * b) then
                  if let some cr := (brCC (sSeeds.push (3 * a, noRule))).2 then
                    let (sp, cache') := getAllSPath allSPath?
                    allSPath? := cache'
                    added := added.push (3 * b, { parent := 3 * b, rule := ri, extra := cr ++ sp })
            -- 7. union (at top level and one level inside value restrictions, never nested in branches)
            if needUnion then
              unionsChecked := true
              unionClash? := none
              for c in clsList do
                for (bs, ri) in kb.unions.getD c #[] do
                  if bs.isEmpty then
                    if wantClash && unionClash?.isNone then
                      unionClash? := some (#[ri] ++ pathRules kb S (3 * c))
                    continue
                  if bs.any (fun b => S.contains (3 * b)) then continue
                  let mut live : Array Atoms := #[]
                  let mut deadJust : Array Nat := #[]
                  for b in bs do
                    let (Cb, cr?) := brCC (sSeeds.push (3 * b, noRule))
                    match cr? with
                    | some cr => deadJust := deadJust ++ cr
                    | none => live := live.push Cb
                  if live.isEmpty then
                    if wantClash && unionClash?.isNone then
                      unionClash? := some (#[ri] ++ pathRules kb S (3 * c) ++ deadJust)
                  else
                    let C0 := live[0]!
                    for (k, _) in C0.toArray do
                      if !S.contains k && live.all (fun C => C.contains k) then
                        let mut ex := pathRules kb S (3 * c) ++ deadJust
                        for C in live do ex := ex ++ pathRules kb C k
                        added := added.push (k, { parent := k, rule := ri, extra := ex })
            -- 7b. oneOf (only when branching is allowed)
            if needOneOf then
              oneOfsChecked := true
              oneOfClash? := none
              for c in clsList do
                for (is, ri) in kb.oneOfs.getD c #[] do
                  if is.isEmpty then
                    if wantClash && oneOfClash?.isNone then
                      oneOfClash? := some (#[ri] ++ pathRules kb S (3 * c))
                    continue
                  let mut live : Array Atoms := #[]
                  let mut deadJust : Array Nat := #[]
                  for ind in is do
                    let (Ci, cr?) := brCC (kb.indSeeds.getD ind #[] ++ sSeeds)
                    match cr? with
                    | some cr => deadJust := deadJust ++ cr
                    | none => live := live.push Ci
                  if live.isEmpty then
                    if wantClash && oneOfClash?.isNone then
                      oneOfClash? := some (#[ri] ++ pathRules kb S (3 * c) ++ deadJust)
                  else
                    let C0 := live[0]!
                    for (k, _) in C0.toArray do
                      if !S.contains k && live.all (fun C => C.contains k) then
                        let mut ex := pathRules kb S (3 * c) ++ deadJust
                        for C in live do ex := ex ++ pathRules kb C k
                        added := added.push (k, { parent := k, rule := ri, extra := ex })
        if added.isEmpty then break
        unionsChecked := false
        oneOfsChecked := false
        unionClash? := none
        oneOfClash? := none
        let mut newSeeds : Array (Nat × Nat) := #[]
        for (atom, st) in added do
          if !S.contains atom then
            S := S.insert atom st
            newSeeds := newSeeds.push (atom, st.rule)
        if newSeeds.isEmpty then break
        -- re-propagate edges and horn from newly added atoms
        let mut queue : Array Nat := newSeeds.map (·.1)
        let mut qi := 0
        while qi < queue.size do
          let u := queue[qi]!
          qi := qi + 1
          for (v, ri) in kb.adj.getD u #[] do
            if !S.contains v then
              S := S.insert v { parent := u, rule := ri }
              queue := queue.push v
          for ri in kb.horn.getD u #[] do
            if let some { rule := .inter a bs, .. } := kb.rules[ri]? then
              let c := 3 * a
              if !S.contains c && bs.all (fun b => S.contains (3 * b)) then
                S := S.insert c { parent := u, rule := ri }
                queue := queue.push c
      return (S, unionClash?, oneOfClash?, unionsChecked, oneOfsChecked)
    let clashNeeds (S : Atoms) (clsList : Array Nat) : Option (Array Nat) := Id.run do
      if let some r := kb.clash0 S (some clsList) then return some r
      if kb.nClash == 0 then return none
      let ns := kb.needs S (some clsList)
      if ns.isEmpty then return none
      let mut activeAllV : Array (Nat × Nat × Nat × Nat) := #[]
      if !kb.allV.isEmpty then
        for b in clsList do
          for (q, e, rj) in kb.allV.getD b #[] do
            activeAllV := activeAllV.push (b, q, e, rj)
      let mut checked : Std.HashSet (Nat × Option Nat × Option Nat) := {}
      for (p, d?, ind?, ri, a3) in ns do
        if checked.contains (p, d?, ind?) then continue
        checked := checked.insert (p, d?, ind?)
        let (vseeds, vextra) := kb.valSeedsWith S p d? ind? ri (some activeAllV) (some clsList)
        if let some r := (valCC vseeds).2 then
          return some (#[ri] ++ pathRules kb S a3 ++ vextra ++ r)
      return none
    let clashUnions (S : Atoms) (clsList : Array Nat) : Option (Array Nat) := Id.run do
      if !allowUnion || kb.unions.isEmpty then return none
      let sSeeds := S.toArray.map fun (u, _) => (u, noRule)
      for c in clsList do
        for (bs, ri) in kb.unions.getD c #[] do
          if bs.any (fun b => S.contains (3 * b)) then continue
          let mut allClash := true
          let mut just := #[ri] ++ pathRules kb S (3 * c)
          for b in bs do
            match (brCC (sSeeds.push (3 * b, noRule))).2 with
            | some cr => just := just ++ cr
            | none => allClash := false; break
          if allClash then return some just
      return none
    let clashOneOfs (S : Atoms) (clsList : Array Nat) : Option (Array Nat) := Id.run do
      if !(allowBranch || allowUnion) || kb.oneOfs.isEmpty then return none
      let sSeeds := S.toArray.map fun (u, _) => (u, noRule)
      for c in clsList do
        for (is, ri) in kb.oneOfs.getD c #[] do
          let mut allClash := true
          let mut just := #[ri] ++ pathRules kb S (3 * c)
          for ind in is do
            match (brCC (kb.indSeeds.getD ind #[] ++ sSeeds)).2 with
            | some cr => just := just ++ cr
            | none => allClash := false; break
          if allClash then return some just
      return none
    let closeFn (seeds : Array (Nat × Nat)) : Atoms := (closeCore seeds false).1
    let clashFn (S : Atoms) : Option (Array Nat) :=
      let clsList := classAtoms S
      match clashNeeds S clsList with
      | some r => some r
      | none =>
        match clashUnions S clsList with
        | some r => some r
        | none => clashOneOfs S clsList
    let closeClashFn (seeds : Array (Nat × Nat)) : Atoms × Option (Array Nat) :=
      let (S, unionClash?, oneOfClash?, unionsChecked, oneOfsChecked) := closeCore seeds true
      let clsList := classAtoms S
      let cr? :=
        match clashNeeds S clsList with
        | some r => some r
        | none =>
          match unionClash? with
          | some r => some r
          | none =>
            match (if unionsChecked then none else clashUnions S clsList) with
            | some r => some r
            | none =>
              match oneOfClash? with
              | some r => some r
              | none => if oneOfsChecked then none else clashOneOfs S clsList
      (S, cr?)
    (closeFn, clashFn, closeClashFn)

/-- Full closure from seeds at depth `d`. -/
def KB.closeWith (kb : KB) (d : Nat) (seeds : Array (Nat × Nat)) : Atoms :=
  (kb.engineD true true d).1 seeds

/-- A contradiction among the atoms of one thing or in the values it must have, at depth `d`. -/
def KB.clashWith (kb : KB) (d : Nat) (S : Atoms) : Option (Array Nat) :=
  (kb.engineD true true d).2.1 S

/-- Combined closure and clash at depth `d`, avoiding duplicate union/oneOf work. -/
def KB.closeAndClashWith (kb : KB) (d : Nat) (seeds : Array (Nat × Nat)) : Atoms × Option (Array Nat) :=
  (kb.engineD true true d).2.2 seeds

/-- Full closure from seeds. -/
def KB.close (kb : KB) (seeds : Array (Nat × Nat)) : Atoms :=
  kb.closeWith witnessDepth seeds

/-- A contradiction among the atoms of one thing or in the values it must have. -/
def KB.clash (kb : KB) (S : Atoms) : Option (Array Nat) :=
  kb.clashWith witnessDepth S

/-- Combined closure and clash at default `witnessDepth`. -/
def KB.closeAndClash (kb : KB) (seeds : Array (Nat × Nat)) : Atoms × Option (Array Nat) :=
  kb.closeAndClashWith witnessDepth seeds

/-- Contradictions only an individual can have. -/
def KB.clashFact (kb : KB) (i : Nat) (S : Atoms) : Option (Array Nat) := Id.run do
  for (a, ri) in kb.notA.getD i #[] do
    if S.contains (3 * a) then return some (#[ri] ++ pathRules kb S (3 * a))
  if let some ri := kb.diffIndMap.get? (i, i) then
    return some #[ri]
  let clsList := classAtoms S
  for idx in [0:kb.attrs.size] do
    let (p, j, v, ri) := kb.attrs[idx]!
    if j == i then
      let dr := kb.propDirReach p
      if !kb.enums.isEmpty then
        for (k, _) in dr.toArray do
          if k % 2 == 0 then
            let q := k / 2
            for (vals, rj) in kb.enums.getD q #[] do
              if !vals.contains v then return some (#[ri, rj] ++ dirPath dr k)
      if !kb.funcP.isEmpty || !kb.maxC.isEmpty then
        for idx2 in [idx + 1 : kb.attrs.size] do
          let (p2, j2, v2, rj) := kb.attrs[idx2]!
          if j2 == i && v2 != v then
            if let some amoEx := kb.atMostOne S clsList p dr p2 then
              return some (#[ri, rj] ++ amoEx)
  for (p, q, rd) in kb.disjProps do
    for (p1, j, k, ri) in kb.edges do
      if j != i || !kb.propReaches p1 p then continue
      for (p2, j2, k2, rj) in kb.edges do
        if j2 == i && k2 == k && kb.propReaches p2 q then
          return some (#[rd, ri, rj] ++ kb.propDirPathTo p1 p ++ kb.propDirPathTo p2 q)
  for idx in [0:kb.edges.size] do
    let (p, j, k, ri) := kb.edges[idx]!
    if j == i then
      let dr := kb.propDirReach p
      if k == i && !kb.irrefl.isEmpty then
        for (dk, _) in dr.toArray do
          if dk % 2 == 0 then
            if let some rj := kb.irrefl.get? (dk / 2) then
              return some (#[ri, rj] ++ dirPath dr dk)
      if !kb.diffIndMap.isEmpty && (!kb.funcP.isEmpty || !kb.maxC.isEmpty) then
        for idx2 in [idx + 1 : kb.edges.size] do
          let (p2, j2, k2, rj) := kb.edges[idx2]!
          if j2 == i then
            if let some rd := kb.diffIndMap.get? (k, k2) then
              if let some amoEx := kb.atMostOne S clsList p dr p2 then
                return some (#[ri, rj, rd] ++ amoEx)
  return none

/-- Individuals that have facts. -/
def KB.individuals (kb : KB) : Array Nat :=
  let a := kb.indSeeds.toArray.map (·.1) ++ kb.notA.toArray.map (·.1) ++
    kb.diffInds.flatMap fun (i, j, _) => #[i, j]
  (a.foldl (fun (s : Std.HashSet Nat) x => s.insert x) {}).toArray.qsort (· < ·)

/-- A contradiction between unit declarations joined by `sameUnit`. -/
def KB.unitClash (kb : KB) : Option (Array Nat) := Id.run do
  if kb.sameUnit.isEmpty then return none
  -- undirected reachability with parents
  for (p, u, ri) in kb.units do
    let mut seen : Std.HashMap Nat (Nat × Nat) := ({} : Std.HashMap Nat (Nat × Nat)).insert p (p, noRule)
    let mut queue := #[p]
    let mut k := 0
    while k < queue.size do
      let x := queue[k]!
      k := k + 1
      for (a, b, rj) in kb.sameUnit do
        for (s, t) in [(a, b), (b, a)] do
          if s == x && !seen.contains t then
            seen := seen.insert t (x, rj)
            queue := queue.push t
    for (q, v, rq) in kb.units do
      if v != u && seen.contains q then
        let mut out := #[ri, rq]
        let mut cur := q
        let mut fuel := 10000
        while fuel > 0 do
          fuel := fuel - 1
          match seen.get? cur with
          | some (par, rr) =>
            if rr != noRule then out := out.push rr
            if par == cur then break
            cur := par
          | none => break
        return some out
  return none

/-- Any contradiction in the rules at depth `d`: units, an individual, or an `overlap`. -/
def KB.inconsWith (kb : KB) (d : Nat) (onlyInds : Option (Array Nat) := none) : Option (Array Nat) := Id.run do
  if let some r := kb.unitClash then return some r
  for i in onlyInds.getD kb.individuals do
    let (S, clash?) := kb.closeAndClashWith d (kb.indSeeds.getD i #[])
    if let some r := clash? then return some r
    if let some r := kb.clashFact i S then return some r
  for (a, b, ri) in kb.overlaps do
    let (_, clash?) := kb.closeAndClashWith d #[(3 * a, ri), (3 * b, ri)]
    if let some r := clash? then return some (#[ri] ++ r)
  return none

/-- Any contradiction in the rules: units, an individual, or an `overlap`. -/
def KB.incons (kb : KB) (onlyInds : Option (Array Nat) := none) : Option (Array Nat) :=
  kb.inconsWith witnessDepth onlyInds

end MetaOntology
