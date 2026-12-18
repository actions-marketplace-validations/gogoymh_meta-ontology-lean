import MetaOntology.Engine.KB

/-!
# Rules about a property, found with provenance

The search side of `derivesProp` (Judge.lean): what every subject and every value of
a `p` pair is (`KB.propInfo`), and whether a property rule follows from it
(`KB.propJust`), with the rules behind it. As for classes, a finding made here is
then confirmed by the verified judge on its minimal rule set
(`prop_proved_sound`).
-/

namespace MetaOntology

/-- What the rules say about the two ends of a `p` pair. -/
structure PropInfo where
  /-- atoms of the subject -/
  subj : Atoms := {}
  /-- atoms of the value -/
  val : Atoms := {}
  /-- rules behind the atoms the value starts from -/
  valExtra : Array Nat := #[]
  /-- the atoms the value starts from -/
  valSeeds : Array Nat := #[]
  /-- an end was taken over from the ontology alone (`KB.propInfoFrom`): its atoms are
  right and the rules behind them belong to another KB -/
  borrowed : Bool := false
  /-- the rules under which there is no `p` pair at all -/
  clash : Option (Array Nat) := none
  deriving Inhabited

/-- Close both ends of a hypothetical `p` pair. -/
def KB.propInfo (kb : KB) (p : Nat) : PropInfo :=
  let (S, c1) := kb.closeAndClash (hyp [3 * p + 1])
  match c1 with
  | some rs => { subj := S, clash := some rs }
  | none =>
    let (seeds, extra) := kb.valSeedsWith S p none none noRule
    let (V, c2) := kb.closeAndClash seeds
    { subj := S, val := V, valExtra := extra, valSeeds := seeds.map (·.1), clash := c2.map (· ++ extra) }

/-- The atoms some rule that joins ontologies reaches (`KB.ownRules`): what `kb` says
of the others is what their ontology alone says. -/
def KB.joined (kb : KB) : Std.HashSet Nat :=
  kb.below ((kb.rules.extract kb.ownRules kb.rules.size).flatMap fun r =>
    r.rule.terms.toArray.flatMap fun t => #[3 * t, 3 * t + 1, 3 * t + 2])

/-- `kb.propInfo p` for a merge `kb` whose mappings reach only the atoms `reached`
(`KB.joined`), with the ends they do not reach taken from `own`, what the
ontology of `p` alone says. The atoms and whether there is a clash are those of the
full closures; the rules behind a borrowed end are not (`borrowed`). -/
def KB.propInfoFrom (kb : KB) (p : Nat) (own : PropInfo) (reached : Std.HashSet Nat) : PropInfo :=
  let subjIn := reached.contains (3 * p + 1)
  let (S, c1) := if subjIn then kb.closeAndClash (hyp [3 * p + 1]) else (own.subj, none)
  match c1 with
  | some rs => { subj := S, clash := some rs }
  | none =>
    let (seeds, extra) := kb.valSeedsWith S p none none noRule
    let atoms := seeds.map (·.1)
    if !reached.contains (3 * p + 2) && atoms.all own.valSeeds.contains then
      { subj := S, val := own.val, valExtra := extra, valSeeds := atoms, borrowed := true }
    else
      let (V, c2) := kb.closeAndClash seeds
      { subj := S, val := V, valExtra := extra, valSeeds := atoms, clash := c2.map (· ++ extra), borrowed := !subjIn }

/-- `q` relates the pairs of `p` the other way round: the rules, or none. -/
def KB.invPath (kb : KB) (p q : Nat) : Option (Array Nat) :=
  ((kb.propInvs p).find? (·.1 == q)).map (·.2)

/-- `q` is at or above `p`: the rules, or none. -/
def KB.upPath (kb : KB) (p q : Nat) : Option (Array Nat) :=
  if kb.propReaches p q then some (kb.propDirPathTo p q) else none

/-- The rules under which the atoms `S` of one thing and `T` of another keep the two
things apart: two disjoint classes, one on each side. -/
def KB.apartJust (kb : KB) (S T : Atoms) : Option (Array Nat) := Id.run do
  if kb.disj.isEmpty then return none
  for z in classAtoms S do
    for (w, ri) in kb.disj.getD z #[] do
      if T.contains (3 * w) then return some (#[ri] ++ pathRules kb S (3 * z) ++ pathRules kb T (3 * w))
  return none

/-- `disjPropJust` without a closure of both ends together: declared, or the two
subjects or the two values lie in disjoint classes. -/
def KB.disjPropDirect (kb : KB) (p q : Nat) (ip iq : PropInfo) : Option (Array Nat) := Id.run do
  for (a, b, ri) in kb.disjProps do
    for (x, y) in [(p, q), (q, p)] do
      if let (some r1, some r2) := (kb.upPath x a, kb.upPath y b) then return some (#[ri] ++ r1 ++ r2)
      if let (some r1, some r2) := (kb.invPath x a, kb.invPath y b) then return some (#[ri] ++ r1 ++ r2)
  if let some rs := kb.apartJust ip.subj iq.subj then return some rs
  return (kb.apartJust ip.val iq.val).map (· ++ ip.valExtra ++ iq.valExtra)

/-- `propJust` of "nothing has itself as its `p`" without a closure of both ends
together: declared, or the two ends lie in disjoint classes. -/
def KB.irreflDirect (kb : KB) (p : Nat) (info : PropInfo) : Option (Array Nat) := Id.run do
  for (q, ri) in kb.irrefl.toArray do
    if let some path := kb.upPath p q then return some (#[ri] ++ path)
  for (a, b, ri) in kb.disjProps do
    for (x, y) in [(a, b), (b, a)] do
      if let (some r1, some r2) := (kb.upPath p x, kb.invPath p y) then return some (#[ri] ++ r1 ++ r2)
  return (kb.apartJust info.subj info.val).map (· ++ info.valExtra)

/-- The rules under which no pair is both a `p` and a `q` pair. -/
def KB.disjPropJust (kb : KB) (p q : Nat) (ip iq : PropInfo) : Option (Array Nat) := Id.run do
  if let some rs := kb.disjPropDirect p q ip iq then return some rs
  if let some rs := (kb.closeAndClash (hyp [3 * p + 1, 3 * q + 1])).2 then return some rs
  return (kb.closeAndClash (hyp [3 * p + 2, 3 * q + 2])).2

/-- The rules that prove a property rule, given what they say about its property
(`info`, of `r.prop`), or none (`derivesProp`, Judge.lean). A property without any
pair meets every rule. -/
def KB.propJust (kb : KB) (info : PropInfo) (r : PropRule) : Option (Array Nat) := Id.run do
  if let some rs := info.clash then return some rs
  match r with
  | .dom _ a =>
    if info.subj.contains (3 * a) then return some (pathRules kb info.subj (3 * a))
  | .rng _ a =>
    if info.val.contains (3 * a) then return some (info.valExtra ++ pathRules kb info.val (3 * a))
  | .subProp p q => return kb.upPath p q
  | .func p => return kb.atMostOne info.subj (classAtoms info.subj) p (kb.propDirReach p) p
  | .invFunc p =>
    for (q, path) in kb.propInvs p do
      if let some ri := kb.funcP.get? q then return some (#[ri] ++ path)
      if !kb.maxC.isEmpty then
        for b in classAtoms info.val do
          for (f, m, ri) in kb.maxC.getD b #[] do
            if f == q && m ≤ 1 then
              return some (#[ri] ++ path ++ info.valExtra ++ pathRules kb info.val (3 * b))
    if !kb.keyOf.isEmpty then
      for a in classAtoms info.subj do
        for (q, ri) in kb.keyOf.getD a #[] do
          if let some path := kb.upPath p q then
            return some (#[ri] ++ path ++ pathRules kb info.subj (3 * a))
  | .symm p => return kb.invPath p p
  | .trans p =>
    for (q, ri) in kb.transP.toArray do
      if let (some r1, some r2) := (kb.upPath p q, kb.upPath q p) then return some (#[ri] ++ r1 ++ r2)
      if let (some r1, some r2) := (kb.invPath p q, kb.invPath q p) then return some (#[ri] ++ r1 ++ r2)
  | .irrefl p =>
    if let some rs := kb.irreflDirect p info then return some rs
    return (kb.closeAndClash (hyp [3 * p + 1, 3 * p + 2])).2
  | .disjProp p q => return kb.disjPropJust p q info (kb.propInfo q)
  | .unusable _ => pure ()
  return none

/-- The properties below any of some classes or beside them: with an atom in the
reverse closure of `classes`. -/
def KB.propsBelow (kb : KB) (atoms : Array Nat) : Array Nat :=
  (kb.belowOrdered atoms).filterMap fun a => if a % 3 != 0 then some (a / 3) else none

/-- The properties a declared disjointness keeps apart from `p` in the merge `kb` and
not in its ontology alone, as far as the two ends of `p` show it: one end of both lies
in two disjoint classes, at least one of them new (`own`: what the ontology alone says
of `p`; `isOwn`: the classes of that ontology), or two disjoint properties are above
them. A pair whose new class is on the other side is found from that side. The pairs
to check with `disjPropDirect`. -/
def KB.disjPartners (kb : KB) (p : Nat) (info own : PropInfo) (isOwn : Nat → Bool) : Std.HashSet Nat := Id.run do
  if kb.disj.isEmpty && kb.disjProps.isEmpty then return {}
  let mut out : Std.HashSet Nat := {}
  for (S, So, e) in [(info.subj, own.subj, 1), (info.val, own.val, 2)] do
    let mut ws : Std.HashSet Nat := {}
    for z in classAtoms S do
      let old := So.contains (3 * z)
      for (w, _) in kb.disj.getD z #[] do
        if !(old && isOwn w) then ws := ws.insert (3 * w)
    if ws.isEmpty then continue
    for a in kb.belowOrdered ws.toArray do
      if a % 3 == e then out := out.insert (a / 3)
  for (a, b, _) in kb.disjProps do
    for (x, y) in [(a, b), (b, a)] do
      if kb.propReaches p x then out := (kb.propsBelow #[3 * y + 1]).foldl (·.insert ·) out
      if (kb.invPath p x).isSome then out := (kb.propsBelow #[3 * y + 2]).foldl (·.insert ·) out
  return out

/-- Is all that the ontology `kb` says of the two ends of a property what it says of one
class each? `info` is its `KB.propInfo`, `closeOf d` the closure of the class `d`, given
for the classes a check searches for new rules (`none` for the helper classes). The
subject then has the atoms of that class and of properties alone, and no choice between
classes hangs on the property. So as long as a merge puts no property of another
ontology beside or above it, every new rule about the property follows from a new rule
about the two classes, and it can have no pair only if one of them is empty: the search
over the classes finds the general rule. -/
def KB.plainEnds (kb : KB) (info : PropInfo) (closeOf : Nat → Option Atoms) : Bool :=
  info.clash.isNone && [info.subj, info.val].all fun S =>
    let cs := classAtoms S
    (cs.isEmpty || cs.any fun d => match closeOf d with
      | some T => cs.all fun e => T.contains (3 * e)
      | none => false) &&
    (kb.anyUnions.isEmpty || S.toArray.all fun (t, _) =>
      (kb.anyUnions.getD t #[]).all fun (as, _) => as.any fun a => S.contains (3 * a))

/-- The properties a mapping touches, by id: those with an atom among `atoms` (the
atoms below the mapped terms, `KB.belowOrdered`), and those whose values a class
restricts to a class among them, with the properties below. -/
def KB.propsTouched (kb : KB) (atoms : Array Nat) : Array Nat := Id.run do
  let mut out : Std.HashSet Nat := {}
  for a in atoms do
    if a % 3 != 0 then out := out.insert (a / 3)
  if !kb.allV.isEmpty then
    let fillers : Std.HashSet Nat := atoms.foldl (fun s a => if a % 3 == 0 then s.insert (a / 3) else s) {}
    let mut seeds : Array Nat := #[]
    for (_, rs) in kb.allV.toArray do
      for (p, e, _) in rs do
        if fillers.contains e && !out.contains p then seeds := seeds ++ #[3 * p + 1, 3 * p + 2]
    if !seeds.isEmpty then
      for a in kb.belowOrdered seeds do
        if a % 3 != 0 then out := out.insert (a / 3)
  return out.toArray.qsort (· < ·)

end MetaOntology
