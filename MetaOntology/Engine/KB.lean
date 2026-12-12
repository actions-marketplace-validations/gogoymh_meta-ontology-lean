import MetaOntology.Read.Workspace
import MetaOntology.Logic.Judge

/-!
# Fast derivation with provenance

The same one-premise derivation as `judge` (atoms `3a`, `3p+1`, `3p+2`, edges
from `edgesOf`, several-premise steps from `hornOf`, values a thing must have
from `needs`), on hash maps, remembering which rule produced each step. It is
used to search; every finding it reports is then confirmed by `judge` on the
minimal rule set, which is what the soundness theorems cover.
-/

namespace MetaOntology

abbrev Atoms := Std.HashMap Nat (Nat × Nat)  -- atom -> (parent atom, rule index); seeds point to themselves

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
  /-- property -> (superproperty, rule index) -/
  supP : Std.HashMap Nat (Array (Nat × Nat)) := {}
  /-- how many rules can make a thing contradict itself (`disj`, `maxCard`) -/
  nClash : Nat := 0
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
  | .minCard a p n => kb := { kb with minC := pushMap kb.minC a (p, n, i) }
  | .maxCard a p n => kb := { kb with maxC := pushMap kb.maxC a (p, n, i), nClash := kb.nClash + 1 }
  | .subProp p q => kb := { kb with subPropD := kb.subPropD.insert (p, q) i, supP := pushMap kb.supP p (q, i) }
  | .inter _ bs =>
    let mut hs : Std.HashMap Nat (Array Nat) := kb.horn
    for b in bs.eraseDups do hs := pushMap hs (3 * b) i
    kb := { kb with horn := hs }
  | .someVal a p d => kb := { kb with someV := pushMap kb.someV a (p, d, i) }
  | .allVal a p d => kb := { kb with allV := pushMap kb.allV a (p, d, i) }
  | .isA j a => kb := { kb with indSeeds := pushMap kb.indSeeds j (3 * a, i) }
  | .notA j a => kb := { kb with notA := pushMap kb.notA j (a, i) }
  | .edge p j k =>
    kb := { kb with indSeeds := pushMap (pushMap kb.indSeeds j (3 * p + 1, i)) k (3 * p + 2, i) }
    if j == k then kb := { kb with loops := kb.loops.push (p, j, i) }
  | .attr p j v =>
    kb := { kb with indSeeds := pushMap kb.indSeeds j (3 * p + 1, i), attrs := kb.attrs.push (p, j, v, i) }
  | .enum p vals => kb := { kb with enums := pushMap kb.enums p (vals, i) }
  | .irrefl p => kb := { kb with irrefl := kb.irrefl.insert p i }
  | .unit p u => kb := { kb with units := kb.units.push (p, u, i) }
  | .sameUnit p q => kb := { kb with sameUnit := kb.sameUnit.push (p, q, i) }
  | .overlap a b => kb := { kb with overlaps := kb.overlaps.push (a, b, i) }
  | _ => pure ()
  return kb

def KB.ofRules (rs : Array RuleRec) : KB := rs.foldl KB.add {}

def KB.addAll (kb : KB) (rs : Array RuleRec) : KB := rs.foldl KB.add kb

/-- Breadth-first closure from seeds, with the step that reached each atom. -/
def KB.close (kb : KB) (seeds : Array (Nat × Nat)) : Atoms := Id.run do
  let mut seen : Atoms := {}
  let mut queue : Array Nat := #[]
  for (s, ri) in seeds do
    if !seen.contains s then
      seen := seen.insert s (s, ri)
      queue := queue.push s
  let mut k := 0
  while k < queue.size do
    let u := queue[k]!
    k := k + 1
    for (v, ri) in kb.adj.getD u #[] do
      if !seen.contains v then
        seen := seen.insert v (u, ri)
        queue := queue.push v
    for ri in kb.horn.getD u #[] do
      if let some { rule := .inter a bs, .. } := kb.rules[ri]? then
        let c := 3 * a
        if !seen.contains c && bs.all (fun b => seen.contains (3 * b)) then
          seen := seen.insert c (u, ri)
          queue := queue.push c
  return seen

/-- Seeds with no rule behind them (a hypothetical thing). -/
def hyp (atoms : List Nat) : Array (Nat × Nat) := (atoms.map fun a => (a, 1000000000)).toArray

def noRule : Nat := 1000000000

/-- Rules on the paths from the seeds to `a`: an intersection step follows
every premise. -/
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
    | some (p, ri) =>
      if ri != noRule then out := out.push ri
      if p == cur then continue
      match kb.rules[ri]? with
      | some { rule := .inter _ bs, .. } => for b in bs.reverse do todo := todo.push (3 * b)
      | _ => todo := todo.push p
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
    for (p, n, ri) in kb.minC.getD a #[] do
      for b3 in atoms do
        if b3 % 3 != 0 then continue
        for (q, m, rj) in kb.maxC.getD (b3 / 3) #[] do
          if m < n then
            if p == q then
              return some (#[ri, rj] ++ pathRules kb S (3 * a) ++ pathRules kb S b3)
            match kb.subPropD.get? (p, q) with
            | some rk => return some (#[ri, rj, rk] ++ pathRules kb S (3 * a) ++ pathRules kb S b3)
            | none => pure ()
  return none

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

/-- Subproperty rules from `p` up to `q`. -/
def propPath (up : Std.HashMap Nat (Nat × Nat)) (q : Nat) : Array Nat := Id.run do
  let mut out := #[]
  let mut cur := q
  let mut fuel := 10000
  while fuel > 0 do
    fuel := fuel - 1
    match up.get? cur with
    | some (par, ri) =>
      if ri != noRule then out := out.push ri
      if par == cur then break
      cur := par
    | none => break
  return out

/-- Values a thing with atoms `S` must have: (property, required class, rule, class atom). -/
def KB.needs (kb : KB) (S : Atoms) : Array (Nat × Option Nat × Nat × Nat) := Id.run do
  let mut out := #[]
  for (a3, _) in S.toArray.qsort (fun x y => x.1 < y.1) do
    if a3 % 3 != 0 then continue
    for (p, d, ri) in kb.someV.getD (a3 / 3) #[] do out := out.push (p, some d, ri, a3)
    for (p, n, ri) in kb.minC.getD (a3 / 3) #[] do
      if n > 0 then out := out.push (p, none, ri, a3)
  return out

/-- A contradiction in a thing or, `k` values deep, in a value it must have
(the same search as `clashX`). -/
def KB.clashD (kb : KB) : Nat → Atoms → Option (Array Nat)
  | 0, S => kb.clash0 S
  | k + 1, S => Id.run do
    if let some r := kb.clash0 S then return some r
    if kb.nClash == 0 then return none
    let ns := kb.needs S
    if ns.isEmpty then return none
    -- every `allVal` that applies to the thing: (property, class, rule, class atom)
    let mut alls : Array (Nat × Nat × Nat × Nat) := #[]
    if !kb.allV.isEmpty then
      for (b3, _) in S.toArray.qsort (fun x y => x.1 < y.1) do
        if b3 % 3 != 0 then continue
        for (q, e, rj) in kb.allV.getD (b3 / 3) #[] do alls := alls.push (q, e, rj, b3)
    for (p, d?, ri, a3) in ns do
      let up := kb.propUp p
      let mut seeds : Array (Nat × Nat) := #[(3 * p + 2, ri)]
      if let some d := d? then seeds := seeds.push (3 * d, ri)
      let used := alls.filter fun (q, _, _, _) => up.contains q
      for (_, e, rj, _) in used do seeds := seeds.push (3 * e, rj)
      let Sy := kb.close seeds
      if let some r := kb.clashD k Sy then
        let mut just := #[ri] ++ pathRules kb S a3
        for (q, _, rj, b3) in used do just := just ++ #[rj] ++ pathRules kb S b3 ++ propPath up q
        just := just ++ propPath up p
        return some (just ++ r)
    return none

/-- A contradiction among the atoms of one thing or in the values it must have. -/
def KB.clash (kb : KB) (S : Atoms) : Option (Array Nat) := kb.clashD witnessDepth S

/-- Contradictions only an individual can have. -/
def KB.clashFact (kb : KB) (i : Nat) (S : Atoms) : Option (Array Nat) := Id.run do
  for (a, ri) in kb.notA.getD i #[] do
    if S.contains (3 * a) then return some (#[ri] ++ pathRules kb S (3 * a))
  for (p, j, v, ri) in kb.attrs do
    if j == i then
      for (vals, rj) in kb.enums.getD p #[] do
        if !vals.contains v then return some #[ri, rj]
  for (p, j, ri) in kb.loops do
    if j == i then
      if let some rj := kb.irrefl.get? p then return some #[ri, rj]
  return none

/-- Individuals that have facts. -/
def KB.individuals (kb : KB) : Array Nat :=
  let a := kb.indSeeds.toArray.map (·.1) ++ kb.notA.toArray.map (·.1)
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

/-- Any contradiction in the rules: units, an individual, or an `overlap`. -/
def KB.incons (kb : KB) (onlyInds : Option (Array Nat) := none) : Option (Array Nat) := Id.run do
  if let some r := kb.unitClash then return some r
  for i in onlyInds.getD kb.individuals do
    let S := kb.close (kb.indSeeds.getD i #[])
    if let some r := kb.clash S then return some r
    if let some r := kb.clashFact i S then return some r
  for (a, b, ri) in kb.overlaps do
    let S := kb.close #[(3 * a, ri), (3 * b, ri)]
    if let some r := kb.clash S then return some (#[ri] ++ r)
  return none

end MetaOntology
