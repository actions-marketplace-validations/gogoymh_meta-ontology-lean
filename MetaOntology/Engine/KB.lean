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
  allVRev : Array (Nat × Nat × Nat × Nat) := #[]
  hasVRev : Array (Nat × Nat × Nat × Nat) := #[]
  hasLRev : Array (Nat × Nat × String × Nat) := #[]
  minCRev : Array (Nat × Nat × Nat × Nat) := #[]
  maxCRev : Array (Nat × Nat × Nat × Nat) := #[]
  /-- class -> (individuals, rule index) of `oneOf` -/
  oneOfs : Std.HashMap Nat (Array (List Nat × Nat)) := {}
  defns : Array (Nat × Nat × Nat × String × Nat) := #[]
  /-- how many rules can make a thing contradict itself (`disj`, `comp`, `maxCard`, `union []`, `enum`) -/
  nClash : Nat := 0
  /-- whether any reverse restriction, complement, union or defn rule is present -/
  hasRev : Bool := false
  deriving Inhabited

def pushMap {α} [BEq α] [Hashable α] {β} (m : Std.HashMap α (Array β)) (k : α) (v : β) :
    Std.HashMap α (Array β) :=
  m.insert k ((m.getD k #[]).push v)

def KB.add (kb : KB) (r : RuleRec) : KB := Id.run do
  let i := kb.rules.size
  let mut kb := { kb with rules := kb.rules.push r }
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
      propDir := pushMap (pushMap kb.propDir (2 * p) (2 * q, i)) (2 * p + 1) (2 * q + 1, i) }
  | .inv p q =>
    let pd := pushMap (pushMap (pushMap (pushMap kb.propDir (2 * p) (2 * q + 1, i)) (2 * p + 1) (2 * q, i))
      (2 * q) (2 * p + 1, i)) (2 * q + 1) (2 * p, i)
    kb := { kb with propDir := pd }
  | .symm p =>
    kb := { kb with propDir := pushMap (pushMap kb.propDir (2 * p) (2 * p + 1, i)) (2 * p + 1) (2 * p, i) }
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
  | .someValRev a p d => kb := { kb with someVRev := kb.someVRev.push (a, p, d, i), hasRev := true }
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
  | _ => pure ()
  return kb

def KB.ofRules (rs : Array RuleRec) : KB := rs.foldl KB.add {}

def KB.addAll (kb : KB) (rs : Array RuleRec) : KB := rs.foldl KB.add kb

/-- Seeds with no rule behind them (a hypothetical thing). -/
def hyp (atoms : List Nat) : Array (Nat × Nat) := (atoms.map fun a => (a, 1000000000)).toArray

def noRule : Nat := 1000000000

/-- Depth-0 breadth-first closure from seeds (edges + `inter`). -/
def KB.close0 (kb : KB) (seeds : Array (Nat × Nat)) (init : Atoms := {}) : Atoms := Id.run do
  let mut seen : Atoms := init
  let mut queue : Array Nat := #[]
  for (s, ri) in seeds do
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
`2 * q + 1` means `q ∈ propInv p`. -/
def KB.propDirReach (kb : KB) (p : Nat) : Std.HashMap Nat (Nat × Nat) := Id.run do
  let start := 2 * p
  let mut seen : Std.HashMap Nat (Nat × Nat) := ({} : Std.HashMap Nat (Nat × Nat)).insert start (start, noRule)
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
    (drQ : Std.HashMap Nat (Nat × Nat)) (p : Nat) : Option (Array Nat) := Id.run do
  let drP := kb.propDirReach p
  if !kb.funcP.isEmpty then
    for (f, rf) in kb.funcP.toArray do
      if drQ.contains (2 * f) && drP.contains (2 * f) then
        return some (#[rf] ++ dirPath drQ (2 * f) ++ dirPath drP (2 * f))
  if !kb.maxC.isEmpty then
    for b in clsList do
      for (f, m, rf) in kb.maxC.getD b #[] do
        if m <= 1 && drQ.contains (2 * f) && drP.contains (2 * f) then
          return some (#[rf] ++ pathRules kb S (3 * b) ++ dirPath drQ (2 * f) ++ dirPath drP (2 * f))
  return none

/-- A contradiction among the atoms of one thing: the rules behind it, or none. -/
def KB.clash0 (kb : KB) (S : Atoms) : Option (Array Nat) := Id.run do
  if kb.nClash == 0 then return none
  let atoms := S.toArray.map (·.1) |>.qsort (· < ·)
  for a3 in atoms do
    if a3 % 3 != 0 then continue
    let a := a3 / 3
    for (b, ri) in kb.disj.getD a #[] do
      if S.contains (3 * b) then
        return some (#[ri] ++ pathRules kb S (3 * a) ++ pathRules kb S (3 * b))
    for (bs, ri) in kb.unions.getD a #[] do
      if bs.isEmpty then
        return some (#[ri] ++ pathRules kb S (3 * a))
    for (is, ri) in kb.oneOfs.getD a #[] do
      if is.isEmpty then
        return some (#[ri] ++ pathRules kb S (3 * a))
    for (p, v, ri) in kb.hasL.getD a #[] do
      let dr := kb.propDirReach p
      if !kb.enums.isEmpty then
        for (k, _) in dr.toArray do
          if k % 2 == 0 then
            let q := k / 2
            for (vals, rj) in kb.enums.getD q #[] do
              if !vals.contains v then
                return some (#[ri, rj] ++ pathRules kb S (3 * a) ++ dirPath dr (2 * q))
      if !kb.funcP.isEmpty || !kb.maxC.isEmpty then
        let clsList := classAtoms S
        for b in clsList do
          for (p2, v2, rj) in kb.hasL.getD b #[] do
            if v2 != v then
              if let some amoEx := kb.atMostOne S clsList dr p2 then
                return some (#[ri, rj] ++ pathRules kb S (3 * a) ++ pathRules kb S (3 * b) ++ amoEx)
    for (p, n, ri) in kb.minC.getD a #[] do
      let dr := kb.propDirReach p
      if n > 1 && !kb.funcP.isEmpty then
        for (k, _) in dr.toArray do
          if k % 2 == 0 then
            if let some rj := kb.funcP.get? (k / 2) then
              return some (#[ri, rj] ++ dirPath dr k ++ pathRules kb S (3 * a))
      for b3 in atoms do
        if b3 % 3 != 0 then continue
        for (q, m, rj) in kb.maxC.getD (b3 / 3) #[] do
          if m < n && dr.contains (2 * q) then
            return some (#[ri, rj] ++ dirPath dr (2 * q) ++ pathRules kb S (3 * a) ++ pathRules kb S b3)
  return none

/-- Values a thing with atoms `S` must have: `(p, optClass, optInd, ruleIdx, classAtom)`. -/
def KB.needs (kb : KB) (S : Atoms) : Array (Nat × Option Nat × Option Nat × Nat × Nat) := Id.run do
  let mut out := #[]
  for (a3, _) in S.toArray.qsort (fun x y => x.1 < y.1) do
    if a3 % 3 != 0 then continue
    let a := a3 / 3
    for (p, d, ri) in kb.someV.getD a #[] do out := out.push (p, some d, none, ri, a3)
    for (p, n, ri) in kb.minC.getD a #[] do
      if n > 0 then out := out.push (p, none, none, ri, a3)
    for (p, ind, ri) in kb.hasV.getD a #[] do out := out.push (p, none, some ind, ri, a3)
    for (p, _, ri) in kb.hasL.getD a #[] do out := out.push (p, none, none, ri, a3)
  return out

/-- Build seeds for a `p`-value of a thing with atoms `S`, plus the extra
justification rules from `allVal` and `propDir`. -/
def KB.valSeedsWith (kb : KB) (S : Atoms) (p : Nat) (d? : Option Nat) (ind? : Option Nat) (ri : Nat) :
    Array (Nat × Nat) × Array Nat := Id.run do
  let dr := kb.propDirReach p
  let mut seeds : Array (Nat × Nat) := #[(3 * p + 2, ri)]
  let mut extra : Array Nat := #[]
  if let some d := d? then seeds := seeds.push (3 * d, ri)
  if let some ind := ind? then
    for s in kb.indSeeds.getD ind #[] do seeds := seeds.push s
  for (k, _) in dr.toArray do
    if k % 2 == 1 then
      let q := k / 2
      seeds := seeds.push (3 * q + 1, noRule)
      extra := extra ++ dirPath dr k
  if !kb.allV.isEmpty then
    for (b3, _) in S.toArray.qsort (fun x y => x.1 < y.1) do
      if b3 % 3 != 0 then continue
      for (q, e, rj) in kb.allV.getD (b3 / 3) #[] do
        if dr.contains (2 * q) then
          seeds := seeds.push (3 * e, rj)
          extra := extra ++ #[rj] ++ pathRules kb S b3 ++ dirPath dr (2 * q)
  return (seeds, extra)

/-- Layered closure and clash matching `engine` in `Judge.lean`, structurally
recursive on depth `d`. When `allowBranch` is `false`, nested `comp` and `union`
case-splits are skipped to avoid exponential blowup while staying a strict
subset of `Judge.engine`. -/
def KB.engineD (kb : KB) (allowBranch : Bool) :
    Nat → (Array (Nat × Nat) → Atoms) × (Atoms → Option (Array Nat))
  | 0 => (fun seeds => kb.close0 seeds, fun S => kb.clash0 S)
  | d + 1 =>
    let (subClose, subClash) := kb.engineD false d
    let closeFn (seeds : Array (Nat × Nat)) : Atoms := Id.run do
      let mut S := kb.close0 seeds
      if !kb.hasRev then return S
      let mut fuel := kb.rules.size + 1
      while fuel > 0 do
        fuel := fuel - 1
        let mut added : Array (Nat × AtomStep) := #[]
        let clsList := classAtoms S
        -- 1. hasValRev
        if !kb.hasVRev.isEmpty then
          let mut hasVs : Array (Nat × Nat × Nat × Nat) := #[]
          for c in clsList do
            for (p, i, rj) in kb.hasV.getD c #[] do hasVs := hasVs.push (c, p, i, rj)
          if !hasVs.isEmpty then
            for (a, q, j, ri) in kb.hasVRev do
              if S.contains (3 * a) then continue
              for (c, p, i, rj) in hasVs do
                let dr := kb.propDirReach p
                if dr.contains (2 * q) then
                  let tm := kb.indTransMap q i
                  if tm.contains j then
                    let ex := #[rj] ++ pathRules kb S (3 * c) ++ dirPath dr (2 * q) ++ indTransPath tm j
                    added := added.push (3 * a, { parent := 3 * a, rule := ri, extra := ex })
                    break
        -- 2. hasLitRev & defn
        if !kb.hasLRev.isEmpty || !kb.defns.isEmpty then
          let mut hasLs : Array (Nat × Nat × String × Nat) := #[]
          for c in clsList do
            for (p, v, rj) in kb.hasL.getD c #[] do hasLs := hasLs.push (c, p, v, rj)
          if !hasLs.isEmpty then
            for (a, q, v, ri) in kb.hasLRev do
              if S.contains (3 * a) then continue
              for (c, p, v', rj) in hasLs do
                if v' == v then
                  let dr := kb.propDirReach p
                  if dr.contains (2 * q) then
                    let ex := #[rj] ++ pathRules kb S (3 * c) ++ dirPath dr (2 * q)
                    added := added.push (3 * a, { parent := 3 * a, rule := ri, extra := ex })
                    break
            for (a, b, q, v, ri) in kb.defns do
              if S.contains (3 * a) || !S.contains (3 * b) then continue
              for (c, p, v', rj) in hasLs do
                if v' == v then
                  let dr := kb.propDirReach p
                  if dr.contains (2 * q) then
                    let ex := #[rj] ++ pathRules kb S (3 * b) ++ pathRules kb S (3 * c) ++ dirPath dr (2 * q)
                    added := added.push (3 * a, { parent := 3 * a, rule := ri, extra := ex })
                    break
        -- 3. minCardRev
        if !kb.minCRev.isEmpty then
          let mut mins : Array (Nat × Nat × Nat × Nat) := #[]
          for c in clsList do
            for (p, m, rj) in kb.minC.getD c #[] do mins := mins.push (c, p, m, rj)
          for (a, q, n, ri) in kb.minCRev do
            if S.contains (3 * a) then continue
            if n == 0 then
              added := added.push (3 * a, { parent := 3 * a, rule := ri })
            else
              let mut hit := false
              for (c, p, m, rj) in mins do
                if n <= m then
                  let dr := kb.propDirReach p
                  if dr.contains (2 * q) then
                    let ex := #[rj] ++ pathRules kb S (3 * c) ++ dirPath dr (2 * q)
                    added := added.push (3 * a, { parent := 3 * a, rule := ri, extra := ex })
                    hit := true; break
              if !hit && kb.nClash > 0 then
                let mut cands : Array (Array (Nat × Nat) × Array Nat) := #[]
                for c in clsList do
                  for (p, dClass, rj) in kb.someV.getD c #[] do
                    let dr := kb.propDirReach p
                    if dr.contains (2 * q) then
                      let (vs, ve) := kb.valSeedsWith S p (some dClass) none rj
                      let ex := #[rj] ++ pathRules kb S (3 * c) ++ dirPath dr (2 * q) ++ ve
                      cands := cands.push (vs, ex)
                  for (p, ind, rj) in kb.hasV.getD c #[] do
                    let dr := kb.propDirReach p
                    if dr.contains (2 * q) then
                      let (vs, ve) := kb.valSeedsWith S p none (some ind) rj
                      let ex := #[rj] ++ pathRules kb S (3 * c) ++ dirPath dr (2 * q) ++ ve
                      cands := cands.push (vs, ex)
                if cands.size >= n then
                  let mut picked : Array (Array (Nat × Nat) × Array Nat) := #[]
                  let mut clashEx : Array Nat := #[]
                  for (cs, cex) in cands do
                    let mut disjAll := true
                    let mut pairEx : Array Nat := #[]
                    for (ps, _) in picked do
                      match subClash (subClose (cs ++ ps)) with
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
          for c in clsList do
            for (p, m, rj) in kb.maxC.getD c #[] do maxs := maxs.push (c, p, m, rj)
          for (a, q, n, ri) in kb.maxCRev do
            if S.contains (3 * a) then continue
            let drQ := kb.propDirReach q
            let mut hit := false
            for (c, p, m, rj) in maxs do
              if m <= n && drQ.contains (2 * p) then
                let ex := #[rj] ++ pathRules kb S (3 * c) ++ dirPath drQ (2 * p)
                added := added.push (3 * a, { parent := 3 * a, rule := ri, extra := ex })
                hit := true; break
            if !hit && 1 <= n && !kb.funcP.isEmpty then
              for (p, rj) in kb.funcP.toArray do
                if drQ.contains (2 * p) then
                  let ex := #[rj] ++ dirPath drQ (2 * p)
                  added := added.push (3 * a, { parent := 3 * a, rule := ri, extra := ex })
                  break
        -- 4. someValRev
        if !kb.someVRev.isEmpty then
          let mut somes : Array (Nat × Nat × Option Nat × Option Nat × Nat) := #[]
          for c in clsList do
            for (p, dClass, rj) in kb.someV.getD c #[] do somes := somes.push (c, p, some dClass, none, rj)
            for (p, m, rj) in kb.minC.getD c #[] do
              if m > 0 then somes := somes.push (c, p, none, none, rj)
            for (p, ind, rj) in kb.hasV.getD c #[] do somes := somes.push (c, p, none, some ind, rj)
          if !somes.isEmpty then
            for (a, q, e, ri) in kb.someVRev do
              if S.contains (3 * a) then continue
              let mut hit := false
              for (c, p, d?, ind?, rj) in somes do
                if hit then break
                let dr := kb.propDirReach p
                if !dr.contains (2 * q) then continue
                match ind? with
                | some ind =>
                  let tm := kb.indTransMap q ind
                  for (j, _) in tm.toArray do
                    let (vseeds, vextra) := kb.valSeedsWith S q none (some j) rj
                    let Sy := subClose vseeds
                    if Sy.contains (3 * e) then
                      let ex := #[rj] ++ pathRules kb S (3 * c) ++ dirPath dr (2 * q) ++
                        indTransPath tm j ++ vextra ++ pathRules kb Sy (3 * e)
                      added := added.push (3 * a, { parent := 3 * a, rule := ri, extra := ex })
                      hit := true; break
                | none =>
                  let (vseeds, vextra) := kb.valSeedsWith S p d? none rj
                  let Sy := subClose vseeds
                  if Sy.contains (3 * e) then
                    let ex := #[rj] ++ pathRules kb S (3 * c) ++ dirPath dr (2 * q) ++
                      vextra ++ pathRules kb Sy (3 * e)
                    added := added.push (3 * a, { parent := 3 * a, rule := ri, extra := ex })
                    hit := true
        -- 5. allValRev
        if !kb.allVRev.isEmpty then
          let mut zeros : Array (Nat × Nat × Nat) := #[]
          let mut hasVs : Array (Nat × Nat × Nat × Nat) := #[]
          let mut someVs : Array (Nat × Nat × Nat × Nat) := #[]
          for c in clsList do
            for (p, m, rj) in kb.maxC.getD c #[] do
              if m == 0 then zeros := zeros.push (c, p, rj)
            for (p, ind, rj) in kb.hasV.getD c #[] do hasVs := hasVs.push (c, p, ind, rj)
            for (p, dClass, rj) in kb.someV.getD c #[] do someVs := someVs.push (c, p, dClass, rj)
          for (a, q, e, ri) in kb.allVRev do
            if S.contains (3 * a) then continue
            let drQ := kb.propDirReach q
            let mut hit := false
            -- combined range + active allVal seeds
            let (vseeds, vextra) := kb.valSeedsWith S q none none noRule
            let Svq := subClose vseeds
            if Svq.contains (3 * e) then
              let ex := vextra ++ pathRules kb Svq (3 * e)
              added := added.push (3 * a, { parent := 3 * a, rule := ri, extra := ex })
              hit := true
            else if let some cr := subClash Svq then
              added := added.push (3 * a, { parent := 3 * a, rule := ri, extra := vextra ++ cr })
              hit := true
            if !hit then
              for (c, p, rj) in zeros do
                if drQ.contains (2 * p) then
                  let ex := #[rj] ++ pathRules kb S (3 * c) ++ dirPath drQ (2 * p)
                  added := added.push (3 * a, { parent := 3 * a, rule := ri, extra := ex })
                  hit := true; break
            if !hit && !hasVs.isEmpty then
              for (c, p, ind, rj) in hasVs do
                if let some amoEx := kb.atMostOne S clsList drQ p then
                  let iseeds := kb.indSeeds.getD ind #[] ++ vseeds
                  let Sy := subClose iseeds
                  if Sy.contains (3 * e) then
                    let ex := #[rj] ++ pathRules kb S (3 * c) ++ amoEx ++ vextra ++ pathRules kb Sy (3 * e)
                    added := added.push (3 * a, { parent := 3 * a, rule := ri, extra := ex })
                    hit := true; break
            if !hit && !someVs.isEmpty then
              for (c, p, dClass, rj) in someVs do
                if let some amoEx := kb.atMostOne S clsList drQ p then
                  let (dseeds, dextra) := kb.valSeedsWith S q (some dClass) none rj
                  let Sy := subClose dseeds
                  if Sy.contains (3 * e) then
                    let ex := #[rj] ++ pathRules kb S (3 * c) ++ amoEx ++ dextra ++ pathRules kb Sy (3 * e)
                    added := added.push (3 * a, { parent := 3 * a, rule := ri, extra := ex })
                    hit := true; break
        -- 6. comp (only when branching is allowed)
        if allowBranch && !kb.comps.isEmpty && kb.nClash > 0 then
          let sSeeds := S.toArray.map fun (u, _) => (u, noRule)
          for (a, b, ri) in kb.comps do
            if !S.contains (3 * a) then
              let Sb := subClose (sSeeds.push (3 * b, noRule))
              if let some cr := subClash Sb then
                let mut ex := cr
                for (u, _) in S.toArray do ex := ex ++ pathRules kb S u
                added := added.push (3 * a, { parent := 3 * a, rule := ri, extra := ex })
            if !S.contains (3 * b) then
              let Sa := subClose (sSeeds.push (3 * a, noRule))
              if let some cr := subClash Sa then
                let mut ex := cr
                for (u, _) in S.toArray do ex := ex ++ pathRules kb S u
                added := added.push (3 * b, { parent := 3 * b, rule := ri, extra := ex })
        -- 7. union (at top level and one level inside value restrictions)
        if (allowBranch || d >= 1) && !kb.unions.isEmpty then
          let sSeeds := S.toArray.map fun (u, _) => (u, noRule)
          for c in clsList do
            for (bs, ri) in kb.unions.getD c #[] do
              let mut live : Array (Atoms × Array Nat) := #[]
              let mut deadJust : Array Nat := #[]
              for b in bs do
                let Cb := subClose (sSeeds.push (3 * b, noRule))
                match subClash Cb with
                | some cr => deadJust := deadJust ++ cr
                | none => live := live.push (Cb, #[])
              if live.size > 0 then
                let C0 := live[0]!.1
                for (k, _) in C0.toArray do
                  if !S.contains k && live.all (fun (C, _) => C.contains k) then
                    let mut ex := pathRules kb S (3 * c) ++ deadJust
                    for (C, _) in live do ex := ex ++ pathRules kb C k
                    added := added.push (k, { parent := k, rule := ri, extra := ex })
        -- 7b. oneOf (only when branching is allowed)
        if allowBranch && !kb.oneOfs.isEmpty then
          let sSeeds := S.toArray.map fun (u, _) => (u, noRule)
          for c in clsList do
            for (is, ri) in kb.oneOfs.getD c #[] do
              let mut live : Array (Atoms × Array Nat) := #[]
              let mut deadJust : Array Nat := #[]
              for ind in is do
                let Ci := subClose (kb.indSeeds.getD ind #[] ++ sSeeds)
                match subClash Ci with
                | some cr => deadJust := deadJust ++ cr
                | none => live := live.push (Ci, #[])
              if live.size > 0 then
                let C0 := live[0]!.1
                for (k, _) in C0.toArray do
                  if !S.contains k && live.all (fun (C, _) => C.contains k) then
                    let mut ex := pathRules kb S (3 * c) ++ deadJust
                    for (C, _) in live do ex := ex ++ pathRules kb C k
                    added := added.push (k, { parent := k, rule := ri, extra := ex })
        if added.isEmpty then break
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
      return S
    let clashFn (S : Atoms) : Option (Array Nat) := Id.run do
      if let some r := kb.clash0 S then return some r
      if kb.nClash == 0 then return none
      for (p, d?, ind?, ri, a3) in kb.needs S do
        let (vseeds, vextra) := kb.valSeedsWith S p d? ind? ri
        let Sy := subClose vseeds
        if let some r := subClash Sy then
          return some (#[ri] ++ pathRules kb S a3 ++ vextra ++ r)
      if !kb.unions.isEmpty then
        let sSeeds := S.toArray.map fun (u, _) => (u, noRule)
        for c in classAtoms S do
          for (bs, ri) in kb.unions.getD c #[] do
            let mut allClash := true
            let mut just := #[ri] ++ pathRules kb S (3 * c)
            for b in bs do
              let Cb := subClose (sSeeds.push (3 * b, noRule))
              match subClash Cb with
              | some cr => just := just ++ cr
              | none => allClash := false; break
            if allClash then return some just
      if !kb.oneOfs.isEmpty then
        let sSeeds := S.toArray.map fun (u, _) => (u, noRule)
        for c in classAtoms S do
          for (is, ri) in kb.oneOfs.getD c #[] do
            let mut allClash := true
            let mut just := #[ri] ++ pathRules kb S (3 * c)
            for ind in is do
              let Ci := subClose (kb.indSeeds.getD ind #[] ++ sSeeds)
              match subClash Ci with
              | some cr => just := just ++ cr
              | none => allClash := false; break
            if allClash then return some just
      return none
    (closeFn, clashFn)

/-- Full closure from seeds at depth `d`. -/
def KB.closeWith (kb : KB) (d : Nat) (seeds : Array (Nat × Nat)) : Atoms :=
  (kb.engineD true d).1 seeds

/-- A contradiction among the atoms of one thing or in the values it must have, at depth `d`. -/
def KB.clashWith (kb : KB) (d : Nat) (S : Atoms) : Option (Array Nat) :=
  (kb.engineD true d).2 S

/-- Full closure from seeds. -/
def KB.close (kb : KB) (seeds : Array (Nat × Nat)) : Atoms :=
  kb.closeWith witnessDepth seeds

/-- A contradiction among the atoms of one thing or in the values it must have. -/
def KB.clash (kb : KB) (S : Atoms) : Option (Array Nat) :=
  kb.clashWith witnessDepth S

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
            if let some amoEx := kb.atMostOne S clsList dr p2 then
              return some (#[ri, rj] ++ amoEx)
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
              if let some amoEx := kb.atMostOne S clsList dr p2 then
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
    let S := kb.closeWith d (kb.indSeeds.getD i #[])
    if let some r := kb.clashWith d S then return some r
    if let some r := kb.clashFact i S then return some r
  for (a, b, ri) in kb.overlaps do
    let S := kb.closeWith d #[(3 * a, ri), (3 * b, ri)]
    if let some r := kb.clashWith d S then return some (#[ri] ++ r)
  return none

/-- Any contradiction in the rules: units, an individual, or an `overlap`. -/
def KB.incons (kb : KB) (onlyInds : Option (Array Nat) := none) : Option (Array Nat) :=
  kb.inconsWith witnessDepth onlyInds

end MetaOntology
