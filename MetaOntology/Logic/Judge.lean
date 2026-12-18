import MetaOntology.Logic.Syntax

/-!
# The judge

`judge rules claim` answers `proved`, `refuted` with a finite model, or
`unknown`. Everything here is structurally recursive, so the Lean kernel can
evaluate it with `decide +kernel` on a small rule set; that is how kernel
proofs are produced.

Derivation works on atoms about one thing `x`:
`3a` means "x is an `a`", `3p+1` means "x has a `p` value",
`3p+2` means "x is a `p` value of something".
Most derivation steps have one premise, so closing a set of atoms is graph
reachability; the steps of an intersection definition have several premises
and are added in rounds (`closure`). A required value (`someVal`, `minCard`)
is a second thing with atoms of its own: it is a `p` value, it is in the
required class, and it is in every class an `allVal` rule of the first thing
gives `p` values. When that second thing cannot exist, neither can the first
(`clashX`, a few levels deep).
-/

namespace MetaOntology

/-- Remove duplicates, keeping the last copy. -/
def dedup {α} [DecidableEq α] : List α → List α
  | [] => []
  | a :: l => if a ∈ dedup l then dedup l else a :: dedup l

/-- One-premise derivation steps a rule contributes. -/
def edgesOf : Rule → List (Nat × Nat)
  | .sub a b => [(3 * a, 3 * b)]
  | .defn a b p _ => [(3 * a, 3 * b), (3 * a, 3 * p + 1)]
  | .minCard a p n => if 0 < n then [(3 * a, 3 * p + 1)] else []
  | .subProp p q => [(3 * p + 1, 3 * q + 1), (3 * p + 2, 3 * q + 2)]
  | .dom p a => [(3 * p + 1, 3 * a)]
  | .rng p a => [(3 * p + 2, 3 * a)]
  | .domAny p [a] => [(3 * p + 1, 3 * a)]
  | .rngAny p [a] => [(3 * p + 2, 3 * a)]
  | .someVal a p _ => [(3 * a, 3 * p + 1)]
  | .hasVal a p _ => [(3 * a, 3 * p + 1)]
  | .hasLit a p _ => [(3 * a, 3 * p + 1)]
  | .union a [b] => [(3 * a, 3 * b)]
  | .inv p q => [(3 * p + 1, 3 * q + 2), (3 * p + 2, 3 * q + 1),
                 (3 * q + 1, 3 * p + 2), (3 * q + 2, 3 * p + 1)]
  | .symm p => [(3 * p + 1, 3 * p + 2), (3 * p + 2, 3 * p + 1)]
  | .minCardRev a p n => if n = 1 then [(3 * p + 1, 3 * a)] else []
  | .self a p => [(3 * a, 3 * p + 1), (3 * a, 3 * p + 2)]
  | _ => []

def ruleEdges (rules : List Rule) : List (Nat × Nat) := rules.flatMap edgesOf

/-- Several-premise derivation steps: all premises give the conclusion. -/
def hornOf : Rule → List (List Nat × Nat)
  | .inter a bs => [(bs.map (3 * ·), 3 * a)]
  | _ => []

def ruleHorn (rules : List Rule) : List (List Nat × Nat) := rules.flatMap hornOf

/-- Atoms derivable in one step that are not in `S` yet. -/
def step (E : List (Nat × Nat)) (S : List Nat) : List Nat :=
  dedup ((E.filter fun e => decide (e.1 ∈ S) && !decide (e.2 ∈ S)).map Prod.snd)

/-- Repeat `step` at most `k` times, stopping at a fixpoint. -/
def reachF (E : List (Nat × Nat)) : Nat → List Nat → List Nat
  | 0, S => S
  | k + 1, S => if step E S = [] then S else reachF E k (S ++ step E S)

/-- All atoms reachable from `S`. The fuel is always enough (see
`reach_closed`). -/
def reach (E : List (Nat × Nat)) (S : List Nat) : List Nat :=
  reachF E ((dedup S).length + E.length + 1) (dedup S)

/-- Conclusions of several-premise steps whose premises are all in `S`. -/
def hornStep (H : List (List Nat × Nat)) (S : List Nat) : List Nat :=
  dedup ((H.filter fun h => h.1.all (fun b => decide (b ∈ S)) && !decide (h.2 ∈ S)).map Prod.snd)

/-- Alternate reachability and several-premise steps, at most `k` rounds. -/
def closeF (E : List (Nat × Nat)) (H : List (List Nat × Nat)) : Nat → List Nat → List Nat
  | 0, S => reach E S
  | k + 1, S =>
    let T := reach E S
    let n := hornStep H T
    if n = [] then T else closeF E H k (T ++ n)

/-- Depth-0 closure: one-premise steps and intersection definitions. -/
def close0 (rules : List Rule) (S : List Nat) : List Nat :=
  closeF (ruleEdges rules) (ruleHorn rules) (ruleHorn rules).length S

/-- Directed property steps: `2 * p` means forward `(x, y)`, `2 * p + 1` means
backward `(y, x)`. -/
def propDirEdges (rules : List Rule) : List (Nat × Nat) :=
  rules.flatMap fun r => match r with
    | .subProp p q => [(2 * p, 2 * q), (2 * p + 1, 2 * q + 1)]
    | .inv p q => [(2 * p, 2 * q + 1), (2 * p + 1, 2 * q),
                   (2 * q, 2 * p + 1), (2 * q + 1, 2 * p)]
    | .symm p => [(2 * p, 2 * p + 1), (2 * p + 1, 2 * p)]
    | _ => []

/-- Properties above `p` by subproperty, inverse and symmetry rules, `p`
included: a `p` pair `(x, y)` is a `q` pair `(x, y)`. -/
def propUp (rules : List Rule) (p : Nat) : List Nat :=
  (reach (propDirEdges rules) [2 * p]).filterMap fun k =>
    if k % 2 = 0 then some (k / 2) else none

/-- Inverse properties above `p`: a `p` pair `(x, y)` is a `q` pair `(y, x)`. -/
def propInv (rules : List Rule) (p : Nat) : List Nat :=
  (reach (propDirEdges rules) [2 * p]).filterMap fun k =>
    if k % 2 = 1 then some (k / 2) else none

/-- Directed edges between individuals along property `q`. -/
def indEdges (rules : List Rule) (q : Nat) : List (Nat × Nat) :=
  rules.flatMap fun r => match r with
    | .edge r' u v =>
      (if q ∈ propUp rules r' then [(u, v)] else []) ++
      (if q ∈ propInv rules r' then [(v, u)] else [])
    | _ => []

/-- Individuals reachable from `i` by zero or more `q`-steps when `q` is
transitive, otherwise just `[i]`. -/
def indTrans (rules : List Rule) (q i : Nat) : List Nat :=
  if .trans q ∈ rules then reach (indEdges rules q) [i] else [i]

/-- Atoms the facts give individual `i`. -/
def seedsInd (rules : List Rule) (i : Nat) : List Nat :=
  rules.flatMap fun r => match r with
    | .isA j a => if j = i then [3 * a] else []
    | .edge p j k => (if j = i then [3 * p + 1] else []) ++ (if k = i then [3 * p + 2] else [])
    | .attr p j _ => if j = i then [3 * p + 1] else []
    | .oneOf a is => if i ∈ is then [3 * a] else []
    | _ => []

/-- `q` is under a functional property: a thing has at most one `q` value. -/
def funcUp (rules : List Rule) (q : Nat) : Bool :=
  rules.any fun r => match r with
    | .func f => decide (f ∈ propUp rules q)
    | _ => false

/-- A `p` value of a thing with atoms `T` has all its `q'` values in `e`: the thing
is in `∀q.e` (an `allVal` of a class of `T`) with `q` transitive, above `p` and
above `q'`. A `q'` value of the value is then a `q` value of the thing. -/
def transAllVal (rules : List Rule) (T : List Nat) (p q' e : Nat) : Bool :=
  rules.any fun r => match r with
    | .allVal b q e' =>
      decide (3 * b ∈ T) && decide (e' = e) && decide (.trans q ∈ rules) &&
        decide (q ∈ propUp rules p) && decide (q ∈ propUp rules q')
    | _ => false

/-- The thing with atoms `T` is outside class `a`: a class of `T` is the complement
of `a` or of a direct superclass of `a`. -/
def outsideOf (rules : List Rule) (T : List Nat) (a : Nat) : Bool :=
  rules.any fun r => match r with
    | .comp b c =>
      (decide (3 * b ∈ T) && (decide (a = c) || decide (Rule.sub a c ∈ rules))) ||
      (decide (3 * c ∈ T) && (decide (a = b) || decide (Rule.sub a b ∈ rules)))
    | _ => false

/-- The complements of class `d`. -/
def compsOf (rules : List Rule) (d : Nat) : List Nat :=
  rules.filterMap fun r => match r with
    | .comp a b => if a = d then some b else if b = d then some a else none
    | _ => none

/-- Classes every `p` value of a thing with atoms `T` is in because the thing is
outside `∃q.d` (`someValRev a q d`, `q` above `p`): the value is not in `d`, so it
is in each complement of `d`. -/
def compVals (rules : List Rule) (T : List Nat) (p : Nat) : List Nat :=
  rules.flatMap fun r => match r with
    | .someValRev a q d =>
      if decide (q ∈ propUp rules p) && outsideOf rules T a then (compsOf rules d).map (3 * ·) else []
    | _ => []

/-- Atoms of a `p` value, in every class of `ds`, of a thing with atoms `T`.
The value is in every class an `allVal` of the thing gives `p` values. When an
inverse `q` of `p` relates the value back to the thing, the value has a `q` value
in each class of the thing (`someValRev`), and, when `q` is functional, all its
`q` values are in each class of the thing (`allValRev`). The value is also in the
complements of `compVals`. -/
def valSeeds (rules : List Rule) (T : List Nat) (p : Nat) (ds : List Nat) : List Nat :=
  (3 * p + 2) :: (ds.map (3 * ·) ++
    (propInv rules p).map (fun q => 3 * q + 1) ++ compVals rules T p ++
    rules.flatMap fun r => match r with
      | .allVal b q e => if decide (3 * b ∈ T) && decide (q ∈ propUp rules p) then [3 * e] else []
      | .someValRev a q e => if decide (3 * e ∈ T) && decide (q ∈ propInv rules p) then [3 * a] else []
      | .allValRev a q e =>
        if (decide (3 * e ∈ T) && decide (q ∈ propInv rules p) && funcUp rules q) ||
            transAllVal rules T p q e then [3 * a] else []
      | _ => [])

/-- Atoms of a thing that is not in `e`: it is in each complement of `e` and of
each direct subclass of `e`. -/
def notInSeeds (rules : List Rule) (e : Nat) : List Nat :=
  (compsOf rules e ++ rules.flatMap fun r => match r with
    | .sub b e' => if e' = e then compsOf rules b else []
    | _ => []).map (3 * ·)

/-- A thing with atoms `T` outside a class that is "every `q` value is in `e`" or
less (`allValRev a q e`, the thing outside `a`) has a `q` value not in `e`. -/
def outsideVals (rules : List Rule) (T : List Nat) : List (Nat × List Nat) :=
  rules.flatMap fun r => match r with
    | .allValRev a q e =>
      if outsideOf rules T a then [(q, valSeeds rules T q [] ++ notInSeeds rules e)] else []
    | _ => []

/-- True when `q` and `p` share a functional or maxCard≤1 superproperty active on `T`. -/
def isAtMostOne (rules : List Rule) (T : List Nat) (q p : Nat) : Bool :=
  rules.any fun r => match r with
    | .func f => decide (f ∈ propUp rules q) && decide (f ∈ propUp rules p)
    | .maxCard b f m => decide (m ≤ 1) && decide (3 * b ∈ T) &&
        decide (f ∈ propUp rules q) && decide (f ∈ propUp rules p)
    | _ => false

/-- Seed lists of required `q`-values of a thing with atoms `T`. -/
def witnessSeedsFor (rules : List Rule) (T : List Nat) (q : Nat) : List (List Nat) :=
  rules.flatMap fun r => match r with
    | .someVal c p d =>
        if decide (3 * c ∈ T) && decide (q ∈ propUp rules p) then [valSeeds rules T p [d]] else []
    | .hasVal c p i =>
        if decide (3 * c ∈ T) && decide (q ∈ propUp rules p) then [seedsInd rules i ++ valSeeds rules T p []] else []
    | _ => []

/-- Greedily pick pairwise-incompatible witness seed lists. -/
def disjointWitnesses (subClose : List Nat → List Nat) (subClash : List Nat → Bool)
    (acc : List (List Nat)) : List (List Nat) → List (List Nat)
  | [] => acc
  | s :: rest =>
    if acc.all (fun t => subClash (subClose (s ++ t))) then
      disjointWitnesses subClose subClash (s :: acc) rest
    else
      disjointWitnesses subClose subClash acc rest

/-- A contradiction among the atoms of one thing. -/
def clashC (rules : List Rule) (S : List Nat) : Bool :=
  rules.any fun r => match r with
    | .disj a b => decide (3 * a ∈ S) && decide (3 * b ∈ S)
    | .comp a b => decide (3 * a ∈ S) && decide (3 * b ∈ S)
    | .union a bs => bs.isEmpty && decide (3 * a ∈ S)
    | .oneOf a is => is.isEmpty && decide (3 * a ∈ S)
    | .hasLit a p v => decide (3 * a ∈ S) && rules.any fun r' => match r' with
        | .enum q vals => decide (q ∈ propUp rules p) && !decide (v ∈ vals)
        | .hasLit a2 p2 v2 => decide (3 * a2 ∈ S) && !decide (v = v2) && isAtMostOne rules S p p2
        | _ => false
    | .minCard a p n => rules.any fun r' => match r' with
        | .maxCard b q m =>
            decide (m < n) && decide (3 * a ∈ S) && decide (3 * b ∈ S) &&
              decide (q ∈ propUp rules p)
        | .func q =>
            decide (1 < n) && decide (3 * a ∈ S) && decide (q ∈ propUp rules p)
        | _ => false
    | .maxCard b q m =>
        decide (m = 0) && decide (3 * b ∈ S) && decide (3 * q + 1 ∈ S)
    | .disjProp p q => S.any fun k =>
        !decide (k % 3 = 0) && decide (p ∈ propUp rules (k / 3)) && decide (q ∈ propUp rules (k / 3))
    | _ => false

/-- `T` already contains the complement of class `a`. -/
def complementIn (rules : List Rule) (a : Nat) (T : List Nat) : Bool :=
  rules.any fun r => match r with
    | .comp b c =>
      (decide (b = a) && decide (3 * c ∈ T)) || (decide (c = a) && decide (3 * b ∈ T))
    | _ => false

/-- Class `a` is below class `b`: the same class, or `b` follows from `a` at depth 0. -/
def belowCls (rules : List Rule) (a b : Nat) : Bool :=
  decide (a = b) || decide (3 * b ∈ close0 rules [3 * a])

/-- `a` and `b` are the same class at depth 0. -/
def equivCls (rules : List Rule) (a b : Nat) : Bool :=
  belowCls rules a b && belowCls rules b a

/-- Sides `(member, outside)` of `comp c1 c2` with the member in `T` and the
outside class not in `T`. -/
def compSides (T : List Nat) (c1 c2 : Nat) : List (Nat × Nat) :=
  (if decide (3 * c1 ∈ T) && !decide (3 * c2 ∈ T) then [(c1, c2)] else []) ++
  (if decide (3 * c2 ∈ T) && !decide (3 * c1 ∈ T) then [(c2, c1)] else [])

/-- Atoms `compBack` adds.
A member of the complement of "every `p` value is in `f`" (`allValRev u p f`,
`u` below the outside class) has a `p` value outside `f`. When that outside
class is below `f`, the value sits in the member class. A symmetric property
then sends the value back to the subject, so an all-values restriction on the
member puts the subject in its target. When the filler is the member class and
`p` is functional, that value is the only one and it sits in the outside class,
so a reverse all-values restriction of the outside class holds of the subject. -/
def compBackStep (rules : List Rule) (T : List Nat) : List Nat :=
  dedup (rules.flatMap fun r => match r with
    | .comp c1 c2 =>
        (compSides T c1 c2).flatMap fun (mem, out) =>
          rules.flatMap fun ru => match ru with
            | .allValRev u p f =>
              if belowCls rules u out then
                (if belowCls rules out f && decide (p ∈ propInv rules p) then
                  rules.filterMap fun rc => match rc with
                    | .allVal c q d =>
                      if belowCls rules mem c && decide (q ∈ propUp rules p) &&
                          !decide (3 * d ∈ T) then some (3 * d) else none
                    | _ => none
                else []) ++
                (if equivCls rules f mem && funcUp rules p then
                  rules.filterMap fun rv => match rv with
                    | .allValRev v q g =>
                      if decide (q = p) && belowCls rules out g && !decide (3 * v ∈ T) then
                        some (3 * v) else none
                    | _ => none
                else [])
              else []
            | _ => []
    | _ => [])

/-- Atoms the missed patterns add in one round.
A class that is exactly "no `q` value", or exactly "every `q` value is in `d`",
forces an outgoing `q` on its complement. A symmetric `someVal` into a class
whose `p` values lie in `d` puts the subject in `d`. `compBack` puts the subject
in the target of an all-values restriction reached by the complement's own value. -/
def patternStep (rules : List Rule) (T : List Nat) : List Nat :=
  dedup ((rules.flatMap fun r => match r with
    | .maxCardRev a q n =>
      if n = 0 && complementIn rules a T && !decide (3 * q + 1 ∈ T) then [3 * q + 1] else []
    | .allValRev a q _ =>
      if complementIn rules a T && !decide (3 * q + 1 ∈ T) then [3 * q + 1] else []
    | .someVal a p b =>
      if !decide (3 * a ∈ T) || !decide (.symm p ∈ rules) then []
      else rules.filterMap fun r' => match r' with
        | .allVal b' q d =>
          if b' = b && q = p && !decide (3 * d ∈ T) then some (3 * d) else none
        | _ => none
    | _ => []) ++ compBackStep rules T)

/-- Atoms derivable in one round from reverse restriction rules, complements and
unions, using lower-depth closure and clash checks. -/
def revStepBase (rules : List Rule) (subClose : List Nat → List Nat)
    (subClash : List Nat → Bool) (T : List Nat) : List Nat :=
  dedup (rules.flatMap fun r => match r with
    | .hasValRev a q j =>
      if 3 * a ∈ T then []
      else if rules.any (fun r' => match r' with
        | .hasVal c p i =>
            decide (3 * c ∈ T) && decide (q ∈ propUp rules p) && decide (j ∈ indTrans rules q i)
        | _ => false)
      then [3 * a] else []
    | .hasLitRev a q v =>
      if 3 * a ∈ T then []
      else if rules.any (fun r' => match r' with
        | .hasLit c p v' => decide (3 * c ∈ T) && decide (v' = v) && decide (q ∈ propUp rules p)
        | .defn c _ p v' => decide (3 * c ∈ T) && decide (v' = v) && decide (q ∈ propUp rules p)
        | _ => false)
      then [3 * a] else []
    | .defn a b q v =>
      if 3 * a ∈ T || !(3 * b ∈ T) then []
      else if rules.any (fun r' => match r' with
        | .hasLit c p v' => decide (3 * c ∈ T) && decide (v' = v) && decide (q ∈ propUp rules p)
        | .defn c _ p v' => decide (3 * c ∈ T) && decide (v' = v) && decide (q ∈ propUp rules p)
        | _ => false)
      then [3 * a] else []
    | .minCardRev a q n =>
      if 3 * a ∈ T then []
      else if n = 0 || rules.any (fun r' => match r' with
        | .minCard c p m => decide (3 * c ∈ T) && decide (n ≤ m) && decide (q ∈ propUp rules p)
        | _ => false) ||
        decide (n ≤ (disjointWitnesses subClose subClash [] (witnessSeedsFor rules T q)).length)
      then [3 * a] else []
    | .maxCardRev a q n =>
      if 3 * a ∈ T then []
      else if rules.any (fun r' => match r' with
        | .maxCard c p m => decide (3 * c ∈ T) && decide (m ≤ n) && decide (p ∈ propUp rules q)
        | .func p => decide (1 ≤ n) && decide (p ∈ propUp rules q)
        | _ => false)
      then [3 * a] else []
    | .someValRev a q e =>
      if 3 * a ∈ T then []
      else if rules.any (fun r' => match r' with
        | .someVal c p d =>
            decide (3 * c ∈ T) && decide (q ∈ propUp rules p) &&
              decide (3 * e ∈ subClose (valSeeds rules T p [d]))
        | .minCard c p m =>
            decide (3 * c ∈ T) && decide (0 < m) && decide (q ∈ propUp rules p) &&
              decide (3 * e ∈ subClose (valSeeds rules T p []))
        | .hasVal c p i =>
            decide (3 * c ∈ T) && decide (q ∈ propUp rules p) &&
              (indTrans rules q i).any (fun j =>
                decide (3 * e ∈ subClose (seedsInd rules j ++ valSeeds rules T q [])))
        | _ => false)
      then [3 * a] else []
    | .allValRev a q e =>
      if 3 * a ∈ T then []
      else
        let vq := valSeeds rules T q []
        let cvq := subClose vq
        if decide (3 * e ∈ cvq) || subClash cvq || rules.any (fun r' => match r' with
          | .maxCard c p m =>
              decide (3 * c ∈ T) && decide (m = 0) && decide (p ∈ propUp rules q)
          | .hasVal c p i =>
              decide (3 * c ∈ T) && isAtMostOne rules T q p &&
                decide (3 * e ∈ subClose (seedsInd rules i ++ vq))
          | .someVal c p d =>
              decide (3 * c ∈ T) && isAtMostOne rules T q p &&
                decide (3 * e ∈ subClose (valSeeds rules T q [d]))
          | _ => false)
        then [3 * a] else []
    | .union c bs =>
      if 3 * c ∈ T then
        let branches := bs.map fun b => subClose (3 * b :: T)
        let live := branches.filter fun C => !subClash C
        match live with
        | [] => []
        | C0 :: rest => C0.filter fun k => !(k ∈ T) && rest.all (fun C => decide (k ∈ C))
      else []
    | .oneOf c is =>
      if 3 * c ∈ T then
        let branches := is.map fun i => subClose (seedsInd rules i ++ T)
        let live := branches.filter fun C => !subClash C
        match live with
        | [] => []
        | C0 :: rest => C0.filter fun k => !(k ∈ T) && rest.all (fun C => decide (k ∈ C))
      else []
    | .chain p q r =>
      if 3 * r + 1 ∈ T then []
      else if rules.any (fun r' => match r' with
        | .someVal c p' d =>
            decide (3 * c ∈ T) && decide (p ∈ propUp rules p') &&
              decide (3 * q + 1 ∈ subClose (valSeeds rules T p' [d]))
        | .minCard c p' m =>
            decide (3 * c ∈ T) && decide (0 < m) && decide (p ∈ propUp rules p') &&
              decide (3 * q + 1 ∈ subClose (valSeeds rules T p' []))
        | .hasVal c p' i =>
            decide (3 * c ∈ T) && decide (p ∈ propUp rules p') &&
              decide (3 * q + 1 ∈ subClose (seedsInd rules i ++ valSeeds rules T p' []))
        | _ => false)
      then [3 * r + 1] else []
    | _ => [])

/-- Properties of the values a thing with atoms `T` must have, by `someVal`,
`minCard` and `hasVal`. -/
def neededProps (rules : List Rule) (T : List Nat) : List Nat :=
  rules.flatMap fun r => match r with
    | .someVal a p _ | .hasVal a p _ => if 3 * a ∈ T then [p] else []
    | .minCard a p n => if 3 * a ∈ T ∧ 0 < n then [p] else []
    | _ => []

/-- Values a thing with atoms `T` has, each with the property that relates it:
one per `p` value atom (`3p+1`) whose property is not above a property of a
`someVal`, `minCard` or `hasVal` of the thing (`freeVals`), and one per each of
those (`allVals`). -/
def freeVals (rules : List Rule) (T : List Nat) : List (Nat × List Nat) :=
  let cov := (neededProps rules T).flatMap (propUp rules)
  (dedup (T.filterMap fun k => if k % 3 = 1 ∧ ¬ k / 3 ∈ cov then some (k / 3) else none)).map
    fun p => (p, valSeeds rules T p [])

def allVals (rules : List Rule) (T : List Nat) : List (Nat × List Nat) :=
  (rules.flatMap fun r => match r with
    | .someVal a p d => if 3 * a ∈ T then [(p, valSeeds rules T p [d])] else []
    | .minCard a p n => if 3 * a ∈ T ∧ 0 < n then [(p, valSeeds rules T p [])] else []
    | .hasVal a p i => if 3 * a ∈ T then [(p, seedsInd rules i ++ valSeeds rules T p [])] else []
    | _ => []) ++ freeVals rules T ++ outsideVals rules T

/-- A thing with atoms `C` has a `q` value in `e`: a class of `C` is `∃q'.e` with
`q'` below `q`. With `q` transitive, a `q` value with such a value puts the thing
in `∃q.e` too. -/
def transIn (rules : List Rule) (C : List Nat) (q e : Nat) : Bool :=
  rules.any fun r => match r with
    | .someVal a q' e' => decide (e' = e) && decide (q ∈ propUp rules q') && decide (3 * a ∈ C)
    | _ => false

/-- Some rule can carry a fact from a `p` value back to the thing. -/
def backRelevant (rules : List Rule) (p : Nat) : Bool :=
  rules.any fun r => match r with
    | .allVal _ q _ | .someVal _ q _ => decide (q ∈ propInv rules p)
    | .someValRev _ q _ => decide (q ∈ propUp rules p)
    | _ => false

/-- Atoms a value gives back to the thing. A value related back by an inverse `q`
puts the thing in the class an `allVal` of the value gives `q` values, and, when
`q` is functional, in the class a `someVal` of the value requires. A value in `e`
puts the thing in each `someValRev` class of `e`. -/
def backAtoms (rules : List Rule) (subClose : List Nat → List Nat) (T : List Nat) : List Nat :=
  dedup ((allVals rules T).flatMap fun pr =>
    if backRelevant rules pr.1 then
      let C := subClose pr.2
      rules.filterMap fun r => match r with
        | .allVal b q e =>
          if 3 * b ∈ C ∧ q ∈ propInv rules pr.1 ∧ ¬ 3 * e ∈ T then some (3 * e) else none
        | .someVal b q d =>
          if 3 * b ∈ C ∧ q ∈ propInv rules pr.1 ∧ funcUp rules q ∧ ¬ 3 * d ∈ T then some (3 * d) else none
        | .someValRev a q e =>
          if (3 * e ∈ C ∨ (.trans q ∈ rules ∧ transIn rules C q e)) ∧ q ∈ propUp rules pr.1 ∧ ¬ 3 * a ∈ T
          then some (3 * a) else none
        | _ => none
    else [])

/-- A value of a thing with atoms `T` that only a `p` value atom gives clashes
(`needsSeeds` covers the others). Core rules never need it (`engine_core`). -/
def valClash (rules : List Rule) (subClose : List Nat → List Nat)
    (subClash : List Nat → Bool) (T : List Nat) : Bool :=
  !rules.all Rule.isCore && (freeVals rules T).any fun pr => subClash (subClose pr.2)

/-- Properties that relate a thing with atoms `T` to itself: a transitive `p` that
is its own inverse (symmetric), once the thing has a `p` value, and everything
above it. -/
def loopProps (rules : List Rule) (T : List Nat) : List Nat :=
  dedup (T.flatMap fun k =>
    if k % 3 ≠ 0 ∧ .trans (k / 3) ∈ rules ∧ k / 3 ∈ propInv rules (k / 3)
    then propUp rules (k / 3) else [])

/-- Atoms a thing gets from being its own `q` value. -/
def loopAtoms (rules : List Rule) (T : List Nat) : List Nat :=
  match loopProps rules T with
  | [] => []
  | L => dedup (rules.filterMap fun r => match r with
    | .allVal b q e => if 3 * b ∈ T ∧ q ∈ L ∧ ¬ 3 * e ∈ T then some (3 * e) else none
    | .someValRev a q e => if 3 * e ∈ T ∧ q ∈ L ∧ ¬ 3 * a ∈ T then some (3 * a) else none
    | .someVal b q d => if 3 * b ∈ T ∧ q ∈ L ∧ funcUp rules q ∧ ¬ 3 * d ∈ T then some (3 * d) else none
    | _ => none)

/-- A thing is its own `q` value for an irreflexive `q`. -/
def loopClash (rules : List Rule) (T : List Nat) : Bool :=
  (loopProps rules T).any fun q => decide (.irrefl q ∈ rules)

/-- A member of `a` is `p`-related to itself, or everything is, and some property
above `p` is irreflexive. -/
def selfClash (rules : List Rule) (T : List Nat) : Bool :=
  rules.any fun r => match r with
    | .self a p => decide (3 * a ∈ T) && rules.any fun r' => match r' with
        | .irrefl q => decide (q ∈ propUp rules p)
        | _ => false
    | .refl p => rules.any fun r' => match r' with
        | .irrefl q => decide (q ∈ propUp rules p)
        | _ => false
    | _ => false

/-- Two required values along properties under one functional property (or a
maximum of one) are the same value, in both classes. -/
def mergeClash (rules : List Rule) (subClose : List Nat → List Nat)
    (subClash : List Nat → Bool) (T : List Nat) : Bool :=
  let ws := rules.filterMap fun r => match r with
    | .someVal a p d => if 3 * a ∈ T then some (p, d) else none
    | _ => none
  ws.any fun w => ws.any fun w' =>
    !decide (w.2 = w'.2) && isAtMostOne rules T w.1 w'.1 &&
      subClash (subClose (valSeeds rules T w.1 [w.2, w'.2]))

/-- A value `y` of a thing (along `p`) is outside a class that is "every `q` value
is in `e`" or less, so `y` has a `q` value not in `e`; `q` is an inverse of `p`,
so the thing is a `q` value of `y`; `y` has at most one `q` value, so that value is
the thing, which then is not in `e`. A thing in `e` clashes. -/
def backAllClash (rules : List Rule) (subClose : List Nat → List Nat) (T : List Nat) : Bool :=
  !rules.all Rule.isCore && (allVals rules T).any fun pr =>
    let hit (C : List Nat) : Bool := rules.any fun r => match r with
      | .allValRev a q e =>
        decide (3 * e ∈ T) && decide (q ∈ propInv rules pr.1) && isAtMostOne rules C q q &&
          outsideOf rules C a
      | _ => false
    -- the rules decide whether the value's closure can matter before it is computed
    rules.any (fun r => match r with
      | .allValRev _ q e => decide (3 * e ∈ T) && decide (q ∈ propInv rules pr.1)
      | _ => false) && hit (subClose pr.2)

/-- Disjunctions that hold of a thing with atoms `T`: in each, at least one branch
(a list of atoms) holds. A thing is in a class or in its complement; it has a `q`
value or is in a class defined as "no `q` value" or "every `q` value is in `e`";
a thing with a `p` value is in one class of a domain union, a `p` value is in
one class of a range union. -/
def splitsOf (rules : List Rule) (T : List Nat) : List (List (List Nat)) :=
  rules.filterMap fun r => match r with
    | .comp a b =>
      if 3 * a ∈ T ∨ 3 * b ∈ T then none else some [[3 * a], [3 * b]]
    | .maxCardRev a q 0 =>
      if 3 * a ∈ T ∨ 3 * q + 1 ∈ T then none else some [[3 * a], [3 * q + 1]]
    | .allValRev a q _ =>
      if 3 * a ∈ T ∨ 3 * q + 1 ∈ T then none else some [[3 * a], [3 * q + 1]]
    | .domAny p as =>
      if 3 * p + 1 ∈ T ∧ as.length ≠ 1 ∧ ¬ as.any (fun a => decide (3 * a ∈ T))
      then some (as.map fun a => [3 * a]) else none
    | .rngAny p as =>
      if 3 * p + 2 ∈ T ∧ as.length ≠ 1 ∧ ¬ as.any (fun a => decide (3 * a ∈ T))
      then some (as.map fun a => [3 * a]) else none
    | _ => none

/-- The closures of the branches of one disjunction that do not clash. -/
def liveBranches (subClose : List Nat → List Nat) (subClash : List Nat → Bool)
    (T : List Nat) (sp : List (List Nat)) : List (List Nat) :=
  (sp.map fun B => subClose (B ++ T)).filter fun C => !subClash C

/-- Atoms not in `T` that every live branch of a disjunction derives. -/
def commonAtoms (subClose : List Nat → List Nat) (subClash : List Nat → Bool)
    (T : List Nat) (sp : List (List Nat)) : List Nat :=
  match liveBranches subClose subClash T sp with
  | [] => []
  | C0 :: rest => C0.filter fun k => !decide (k ∈ T) && rest.all (fun C => decide (k ∈ C))

/-- Atoms the case splits of `splitsOf` add in one round. -/
def splitStep (rules : List Rule) (subClose : List Nat → List Nat)
    (subClash : List Nat → Bool) (T : List Nat) : List Nat :=
  dedup ((splitsOf rules T).flatMap (commonAtoms subClose subClash T))

/-- Some disjunction of `splitsOf` has no live branch. -/
def splitClash (rules : List Rule) (subClose : List Nat → List Nat)
    (subClash : List Nat → Bool) (T : List Nat) : Bool :=
  (splitsOf rules T).any fun sp => sp.all fun B => subClash (subClose (B ++ T))

def revStep (rules : List Rule) (subClose : List Nat → List Nat)
    (subClash : List Nat → Bool) (T : List Nat) : List Nat :=
  dedup (revStepBase rules subClose subClash T ++ patternStep rules T ++
    splitStep rules subClose subClash T ++ backAtoms rules subClose T ++ loopAtoms rules T)

/-- Alternate `close0` and `revStep`, at most `k` rounds. -/
def closeLoop (rules : List Rule) (subClose : List Nat → List Nat)
    (subClash : List Nat → Bool) : Nat → List Nat → List Nat
  | 0, S => close0 rules S
  | k + 1, S =>
    let T := close0 rules S
    let n := revStep rules subClose subClash T
    if n = [] then T else closeLoop rules subClose subClash k (T ++ n)

/-- Seed sets of values a thing with atoms `T` must have. -/
def needsSeeds (rules : List Rule) (T : List Nat) : List (List Nat) :=
  rules.flatMap fun r => match r with
    | .someVal a p d => if 3 * a ∈ T then [valSeeds rules T p [d]] else []
    | .minCard a p n => if 3 * a ∈ T ∧ 0 < n then [valSeeds rules T p []] else []
    | .hasVal a p i => if 3 * a ∈ T then [seedsInd rules i ++ valSeeds rules T p []] else []
    | .hasLit a p _ => if 3 * a ∈ T then [valSeeds rules T p []] else []
    | _ => []

/-- A contradiction in a thing, in a value it must have, in every branch of a
case split, or in every branch of a union it belongs to. -/
def clashStep (rules : List Rule) (subClose : List Nat → List Nat)
    (subClash : List Nat → Bool) (T : List Nat) : Bool :=
  clashC rules T ||
  (needsSeeds rules T).any (fun seeds => subClash (subClose seeds)) ||
  splitClash rules subClose subClash T ||
  valClash rules subClose subClash T ||
  loopClash rules T ||
  selfClash rules T ||
  mergeClash rules subClose subClash T ||
  backAllClash rules subClose T ||
  rules.any fun r => match r with
    | .union a bs => decide (3 * a ∈ T) && bs.all (fun b => subClash (subClose (3 * b :: T)))
    | .oneOf a is => decide (3 * a ∈ T) && is.all (fun i => subClash (subClose (seedsInd rules i ++ T)))
    | _ => false

/-- Layered closure and clash engine, structurally recursive on nesting depth. -/
def engine (rules : List Rule) : Nat → (List Nat → List Nat) × (List Nat → Bool)
  | 0 => (close0 rules, clashC rules)
  | d + 1 =>
    let (c, k) := engine rules d
    (closeLoop rules c k (rules.length + 1), clashStep rules c k)

/-- How many levels deep reverse restrictions, unions, complements and required
values are unfolded by default. -/
def witnessDepth : Nat := 3

/-- Depths tried first: most claims need no deeper unfolding, and each level
multiplies the case splits of the level below. -/
def shallowDepths : List Nat := [1, 2]

/-- Depths the judge tries before the certificate search: the shallow ones, then
the default depth (each within the cost bound of the caller). -/
def beforeProverDepths : List Nat := shallowDepths ++ [witnessDepth]

/-- Depths tried after the certificate search. -/
def deepDepths : List Nat := [5, 8]

/-- Witness depths tried in order, shallow first, until one proves a claim. -/
def progressiveDepths : List Nat := beforeProverDepths ++ deepDepths

/-- All atoms derivable from `S` at nesting depth `d`. -/
def closureWith (d : Nat) (rules : List Rule) (S : List Nat) : List Nat := (engine rules d).1 S

/-- A contradiction in a thing with atoms `T` at nesting depth `d`. -/
def clashWWith (d : Nat) (rules : List Rule) (T : List Nat) : Bool := (engine rules d).2 T

/-- All atoms derivable from `S`. -/
def closure (rules : List Rule) (S : List Nat) : List Nat := closureWith witnessDepth rules S

/-- A contradiction in a thing with atoms `T`. -/
def clashW (rules : List Rule) (T : List Nat) : Bool := clashWWith witnessDepth rules T

/-- Contradictions that only an individual can have. -/
def clashFact (rules : List Rule) (i : Nat) (S : List Nat) : Bool :=
  rules.any fun r => match r with
    | .notA j a => decide (j = i) && decide (3 * a ∈ S)
    | .diffInd j k => decide (j = i) && decide (k = i)
    | .attr p j v => decide (j = i) && rules.any fun r' => match r' with
        | .enum q vals => decide (q ∈ propUp rules p) && !decide (v ∈ vals)
        | .attr p2 j2 v2 => decide (j2 = i) && !decide (v = v2) && isAtMostOne rules S p p2
        | _ => false
    | .disjProp p q => rules.any fun r' => match r' with
        | .edge p1 j k => decide (j = i) && rules.any fun r'' => match r'' with
            | .edge p2 j2 k2 => decide (j2 = i) && decide (k2 = k) &&
                decide (p ∈ propUp rules p1) && decide (q ∈ propUp rules p2)
            | _ => false
        | _ => false
    | .edge p j k => decide (j = i) && rules.any fun r' => match r' with
        | .irrefl q => decide (k = i) && decide (q ∈ propUp rules p)
        | .edge p2 j2 k2 => decide (j2 = i) && isAtMostOne rules S p p2 &&
            rules.any fun r'' => match r'' with
              | .diffInd d1 d2 =>
                  (decide (d1 = k) && decide (d2 = k2)) || (decide (d1 = k2) && decide (d2 = k))
              | _ => false
        | _ => false
    | _ => false

def individuals (rules : List Rule) : List Nat :=
  dedup (rules.flatMap fun r => match r with
    | .isA i _ | .notA i _ | .attr _ i _ | .hasVal _ _ i | .hasValRev _ _ i => [i]
    | .edge _ i j | .diffInd i j => [i, j]
    | .oneOf _ is => is
    | _ => [])

def unitEdges (rules : List Rule) : List (Nat × Nat) :=
  rules.flatMap fun r => match r with
    | .sameUnit p q => [(p, q), (q, p)]
    | _ => []

/-- Two properties tied by `sameUnit` declare different units. -/
def unitClash (rules : List Rule) : Bool :=
  rules.any fun r => match r with
    | .unit p u => rules.any fun r' => match r' with
        | .unit q v => !decide (u = v) && decide (q ∈ reach (unitEdges rules) [p])
        | _ => false
    | _ => false

/-- The rules have no model, by a contradiction the derivation finds at depth `d`. -/
def inconsBWith (d : Nat) (rules : List Rule) : Bool :=
  unitClash rules ||
  (individuals rules).any (fun i =>
    let S := closureWith d rules (seedsInd rules i)
    clashWWith d rules S || clashFact rules i S) ||
  rules.any fun r => match r with
    | .overlap a b => clashWWith d rules (closureWith d rules [3 * a, 3 * b])
    | _ => false

/-- The rules have no model, by a contradiction the derivation finds. -/
def inconsB (rules : List Rule) : Bool := inconsBWith witnessDepth rules

/-- Atoms the subject of a property rule's hypothetical pair starts from. -/
def PropRule.seeds : PropRule → List Nat
  | .dom p _ | .rng p _ | .subProp p _ | .func p | .invFunc p | .symm p | .trans p
  | .unusable p => [3 * p + 1]
  | .irrefl p => [3 * p + 1, 3 * p + 2]
  | .disjProp p q => [3 * p + 1, 3 * q + 1]

/-- Atoms a claim starts from: one hypothetical thing. -/
def Claim.seeds : Claim → List Nat
  | .prop r => r.seeds
  | .sub a _ => [3 * a]
  | .disj a b => [3 * a, 3 * b]
  | .empty a => [3 * a]
  | .incons => []

/-- Atoms of the subject of a `p` pair. -/
def subjWith (d : Nat) (rules : List Rule) (p : Nat) : List Nat :=
  closureWith d rules [3 * p + 1]

/-- Atoms of the value of a `p` pair: what the range of `p` and the subject's
restrictions give it. -/
def valWith (d : Nat) (rules : List Rule) (p : Nat) : List Nat :=
  closureWith d rules (valSeeds rules (subjWith d rules p) p [])

/-- No pair can be a `p` pair: its subject or its value contradicts the rules. -/
def unusableWith (d : Nat) (rules : List Rule) (p : Nat) : Bool :=
  clashWWith d rules (subjWith d rules p) || clashWWith d rules (valWith d rules p)

/-- Two things with the same `p` value (atoms `V`), themselves with atoms `T`, are
the same: an inverse of `p` has at most one value, or `p` identifies a class of `T`. -/
def isAtMostOneSubj (rules : List Rule) (T V : List Nat) (p : Nat) : Bool :=
  rules.any fun r => match r with
    | .func f => decide (f ∈ propInv rules p)
    | .maxCard b f m => decide (m ≤ 1) && decide (3 * b ∈ V) && decide (f ∈ propInv rules p)
    | .key a q => decide (3 * a ∈ T) && decide (q ∈ propUp rules p)
    | _ => false

/-- The property rule follows by derivation at depth `d`: from what a hypothetical
pair must be, or because there is no such pair. -/
def derivesProp (d : Nat) (rules : List Rule) : PropRule → Bool
  | .dom p a => decide (3 * a ∈ subjWith d rules p) || unusableWith d rules p
  | .rng p a => decide (3 * a ∈ valWith d rules p) || unusableWith d rules p
  | .subProp p q => decide (q ∈ propUp rules p) || unusableWith d rules p
  | .func p => isAtMostOne rules (subjWith d rules p) p p || unusableWith d rules p
  | .invFunc p =>
    isAtMostOneSubj rules (subjWith d rules p) (valWith d rules p) p || unusableWith d rules p
  | .symm p => decide (p ∈ propInv rules p) || unusableWith d rules p
  | .trans p => (rules.any fun r => match r with
      | .trans q => (decide (q ∈ propUp rules p) && decide (p ∈ propUp rules q)) ||
          (decide (q ∈ propInv rules p) && decide (p ∈ propInv rules q))
      | _ => false) || unusableWith d rules p
  | .irrefl p => (rules.any fun r => match r with
      | .irrefl q => decide (q ∈ propUp rules p)
      | .disjProp a b => decide (a ∈ propUp rules p) && decide (b ∈ propInv rules p) ||
          decide (a ∈ propInv rules p) && decide (b ∈ propUp rules p)
      | _ => false) ||
      clashWWith d rules (closureWith d rules [3 * p + 1, 3 * p + 2]) || unusableWith d rules p
  | .disjProp p q => (rules.any fun r => match r with
      | .disjProp a b => (decide (a ∈ propUp rules p) && decide (b ∈ propUp rules q)) ||
          (decide (a ∈ propUp rules q) && decide (b ∈ propUp rules p)) ||
          (decide (a ∈ propInv rules p) && decide (b ∈ propInv rules q)) ||
          (decide (a ∈ propInv rules q) && decide (b ∈ propInv rules p))
      | _ => false) ||
      clashWWith d rules (closureWith d rules [3 * p + 1, 3 * q + 1]) ||
      clashWWith d rules (closureWith d rules [3 * p + 2, 3 * q + 2]) ||
      unusableWith d rules p || unusableWith d rules q
  | .unusable p => unusableWith d rules p

/-- The claim follows by derivation at depth `d`. -/
def derivesWith (d : Nat) (rules : List Rule) (c : Claim) : Bool :=
  inconsBWith d rules ||
  match c with
  | .sub a b =>
      let S := closureWith d rules [3 * a]
      decide (3 * b ∈ S) || clashWWith d rules S
  | .disj a b => clashWWith d rules (closureWith d rules [3 * a, 3 * b])
  | .empty a => clashWWith d rules (closureWith d rules [3 * a])
  | .incons => false
  | .prop r => derivesProp d rules r

/-- The claim follows by derivation. -/
def derives (rules : List Rule) (c : Claim) : Bool := derivesWith witnessDepth rules c

/-! ## Finite models -/

/-- Elements of a finite model: nodes and data values. -/
inductive Elt where
  | node (k : Nat)
  | val (s : String)
  deriving Repr, DecidableEq, Inhabited, Hashable, Ord

/-- A finite model written out as lists. Classes in `cofin` hold for every
element EXCEPT those listed in `cls`, allowing countermodels with complements
and universal reverse definitions over the infinite element type `Elt`. -/
structure FinModel where
  cls : List (Nat × Elt)
  rel : List (Nat × Elt × Elt)
  inds : List (Nat × Elt)
  units : List (Nat × String)
  cofin : List Nat := []
  deriving Repr, Inhabited, DecidableEq

namespace FinModel

def holdsCls (m : FinModel) (a : Nat) (x : Elt) : Bool :=
  if a ∈ m.cofin then !decide ((a, x) ∈ m.cls) else decide ((a, x) ∈ m.cls)

def ind (m : FinModel) (i : Nat) : Elt :=
  match m.inds.find? (fun e => decide (e.1 = i)) with
  | some e => e.2
  | none => .node 0

def unitOf (m : FinModel) (p : Nat) : String :=
  match m.units.find? (fun e => decide (e.1 = p)) with
  | some e => e.2
  | none => ""

/-- Distinct `p` values of `x`. -/
def succ (m : FinModel) (p : Nat) (x : Elt) : List Elt :=
  dedup (m.rel.filterMap fun e => if e.1 = p ∧ e.2.1 = x then some e.2.2 else none)

/-- The finite model as a model. -/
def toModel (m : FinModel) : Model where
  E := Elt
  cls a x := m.holdsCls a x = true
  rel p x y := (p, x, y) ∈ m.rel
  ind := m.ind
  lit := .val
  unitOf := m.unitOf
  lit_inj s t h := by cases h; rfl

/-- Does the finite model meet one rule? Every quantifier runs over a finite
list, so this is a plain computation. -/
def checkRule (m : FinModel) : Rule → Bool
  | .sub a b =>
      if a ∈ m.cofin then
        decide (b ∈ m.cofin) && m.cls.all fun e => !decide (e.1 = b) || decide ((a, e.2) ∈ m.cls)
      else
        m.cls.all fun e => !decide (e.1 = a) || m.holdsCls b e.2
  | .disj a b =>
      if a ∈ m.cofin then
        !(b ∈ m.cofin) && m.cls.all fun e => !decide (e.1 = b) || decide ((a, e.2) ∈ m.cls)
      else
        m.cls.all fun e => !decide (e.1 = a) || !m.holdsCls b e.2
  | .subProp p q => m.rel.all fun e => !decide (e.1 = p) || decide ((q, e.2) ∈ m.rel)
  | .dom p a => m.rel.all fun e => !decide (e.1 = p) || m.holdsCls a e.2.1
  | .rng p a => m.rel.all fun e => !decide (e.1 = p) || m.holdsCls a e.2.2
  | .domAny p as => m.rel.all fun e => !decide (e.1 = p) || as.any fun a => m.holdsCls a e.2.1
  | .rngAny p as => m.rel.all fun e => !decide (e.1 = p) || as.any fun a => m.holdsCls a e.2.2
  | .minCard a p n => !(a ∈ m.cofin) &&
      m.cls.all fun e => !decide (e.1 = a) || decide (n ≤ (m.succ p e.2).length)
  | .maxCard a p n => !(a ∈ m.cofin) &&
      m.cls.all fun e => !decide (e.1 = a) || decide ((m.succ p e.2).length ≤ n)
  | .enum p vals => m.rel.all fun e => !decide (e.1 = p) || vals.any fun v => decide (e.2.2 = .val v)
  | .key a p => m.rel.all fun e => !decide (e.1 = p) || !m.holdsCls a e.2.1 ||
      m.rel.all fun e' => !decide (e'.1 = p) || !decide (e'.2.2 = e.2.2) ||
        !m.holdsCls a e'.2.1 || decide (e'.2.1 = e.2.1)
  | .irrefl p => m.rel.all fun e => !decide (e.1 = p) || !decide (e.2.1 = e.2.2)
  | .defn a b p v =>
      !(a ∈ m.cofin) &&
      (m.cls.all fun e => !decide (e.1 = a) ||
        (m.holdsCls b e.2 && decide ((p, e.2, Elt.val v) ∈ m.rel))) &&
      (m.rel.all fun e => !decide (e.1 = p) || !decide (e.2.2 = Elt.val v) ||
        !m.holdsCls b e.2.1 || m.holdsCls a e.2.1)
  | .unit p u => decide (m.unitOf p = u)
  | .sameUnit p q => decide (m.unitOf p = m.unitOf q)
  | .overlap a b =>
      (m.holdsCls a (.node 0) && m.holdsCls b (.node 0)) ||
      (!(a ∈ m.cofin) && m.cls.any fun e => decide (e.1 = a) && m.holdsCls b e.2)
  | .isA i a => m.holdsCls a (m.ind i)
  | .notA i a => !m.holdsCls a (m.ind i)
  | .edge p i j => decide ((p, m.ind i, m.ind j) ∈ m.rel)
  | .attr p i v => decide ((p, m.ind i, Elt.val v) ∈ m.rel)
  | .someVal a p d => !(a ∈ m.cofin) &&
      m.cls.all fun e => !decide (e.1 = a) || m.rel.any fun r =>
        decide (r.1 = p) && decide (r.2.1 = e.2) && m.holdsCls d r.2.2
  | .allVal a p d => !(a ∈ m.cofin) &&
      m.cls.all fun e => !decide (e.1 = a) || m.rel.all fun r =>
        !decide (r.1 = p) || !decide (r.2.1 = e.2) || m.holdsCls d r.2.2
  | .inter a bs => match bs.find? (fun b => !(b ∈ m.cofin)) with
    | none => false
    | some b => m.cls.all fun e => !decide (e.1 = b) ||
        !(bs.all fun c => m.holdsCls c e.2) || m.holdsCls a e.2
  | .hasVal a p i => !(a ∈ m.cofin) &&
      m.cls.all fun e => !decide (e.1 = a) || decide ((p, e.2, m.ind i) ∈ m.rel)
  | .hasLit a p v => !(a ∈ m.cofin) &&
      m.cls.all fun e => !decide (e.1 = a) || decide ((p, e.2, Elt.val v) ∈ m.rel)
  | .union a bs => !(a ∈ m.cofin) &&
      m.cls.all fun e => !decide (e.1 = a) || bs.any fun b => m.holdsCls b e.2
  | .comp a b =>
      (decide (a ∈ m.cofin) != decide (b ∈ m.cofin)) &&
      (m.cls.all fun e => !decide (e.1 = a) || decide ((b, e.2) ∈ m.cls)) &&
      (m.cls.all fun e => !decide (e.1 = b) || decide ((a, e.2) ∈ m.cls))
  | .inv p q =>
      (m.rel.all fun e => !decide (e.1 = p) || decide ((q, e.2.2, e.2.1) ∈ m.rel)) &&
      (m.rel.all fun e => !decide (e.1 = q) || decide ((p, e.2.2, e.2.1) ∈ m.rel))
  | .trans p =>
      m.rel.all fun e => !decide (e.1 = p) ||
        m.rel.all fun e' => !decide (e'.1 = p) || !decide (e.2.2 = e'.2.1) ||
          decide ((p, e.2.1, e'.2.2) ∈ m.rel)
  | .symm p =>
      m.rel.all fun e => !decide (e.1 = p) || decide ((p, e.2.2, e.2.1) ∈ m.rel)
  | .someValRev a p d =>
      m.rel.all fun e => !decide (e.1 = p) || !m.holdsCls d e.2.2 || m.holdsCls a e.2.1
  | .allValRev a p d => decide (a ∈ m.cofin) &&
      m.cls.all fun e => !decide (e.1 = a) || m.rel.any fun r =>
        decide (r.1 = p) && decide (r.2.1 = e.2) && !m.holdsCls d r.2.2
  | .hasValRev a p i =>
      m.rel.all fun e => !decide (e.1 = p) || !decide (e.2.2 = m.ind i) || m.holdsCls a e.2.1
  | .hasLitRev a p v =>
      m.rel.all fun e => !decide (e.1 = p) || !decide (e.2.2 = Elt.val v) || m.holdsCls a e.2.1
  | .minCardRev a p n =>
      if n = 0 then decide (a ∈ m.cofin) && m.cls.all fun e => !decide (e.1 = a)
      else m.rel.all fun e => !decide (e.1 = p) ||
        !decide (n ≤ (m.succ p e.2.1).length) || m.holdsCls a e.2.1
  | .func p =>
      m.rel.all fun e => !decide (e.1 = p) ||
        m.rel.all fun e' => !decide (e'.1 = p) || !decide (e'.2.1 = e.2.1) ||
          decide (e'.2.2 = e.2.2)
  | .maxCardRev a p n => decide (a ∈ m.cofin) &&
      m.cls.all fun e => !decide (e.1 = a) || decide (n < (m.succ p e.2).length)
  | .oneOf a is =>
      !(a ∈ m.cofin) &&
      (m.cls.all fun e => !decide (e.1 = a) || is.any fun i => decide (e.2 = m.ind i)) &&
      (is.all fun i => decide ((a, m.ind i) ∈ m.cls))
  | .diffInd i j => !decide (m.ind i = m.ind j)
  | .chain p q r =>
      m.rel.all fun e => !decide (e.1 = p) ||
        m.rel.all fun e' => !decide (e'.1 = q) || !decide (e.2.2 = e'.2.1) ||
          decide ((r, e.2.1, e'.2.2) ∈ m.rel)
  | .disjProp p q =>
      m.rel.all fun e => !decide (e.1 = p) || !decide ((q, e.2.1, e.2.2) ∈ m.rel)
  | .self a p => !(a ∈ m.cofin) &&
      m.cls.all fun e => !decide (e.1 = a) || decide ((p, e.2, e.2) ∈ m.rel)
  | .selfRev a p =>
      m.rel.all fun e => !decide (e.1 = p) || !decide (e.2.1 = e.2.2) || m.holdsCls a e.2.1
  -- A finite relation cannot witness a pair for every individual.
  | .refl _ => false

def checkAll (m : FinModel) (rules : List Rule) : Bool := rules.all m.checkRule

/-- Does the finite model break the property rule? -/
def violatesProp (m : FinModel) : PropRule → Bool
  | .dom p a => m.rel.any fun e => decide (e.1 = p) && !m.holdsCls a e.2.1
  | .rng p a => m.rel.any fun e => decide (e.1 = p) && !m.holdsCls a e.2.2
  | .subProp p q => m.rel.any fun e => decide (e.1 = p) && !decide ((q, e.2) ∈ m.rel)
  | .func p => m.rel.any fun e => decide (e.1 = p) && m.rel.any fun e' =>
      decide (e'.1 = p) && decide (e'.2.1 = e.2.1) && !decide (e.2.2 = e'.2.2)
  | .invFunc p => m.rel.any fun e => decide (e.1 = p) && m.rel.any fun e' =>
      decide (e'.1 = p) && decide (e'.2.2 = e.2.2) && !decide (e.2.1 = e'.2.1)
  | .symm p => m.rel.any fun e => decide (e.1 = p) && !decide ((p, e.2.2, e.2.1) ∈ m.rel)
  | .trans p => m.rel.any fun e => decide (e.1 = p) && m.rel.any fun e' =>
      decide (e'.1 = p) && decide (e'.2.1 = e.2.2) && !decide ((p, e.2.1, e'.2.2) ∈ m.rel)
  | .irrefl p => m.rel.any fun e => decide (e.1 = p) && decide (e.2.1 = e.2.2)
  | .disjProp p q => m.rel.any fun e => decide (e.1 = p) && decide ((q, e.2) ∈ m.rel)
  | .unusable p => m.rel.any fun e => decide (e.1 = p)

/-- Does the finite model break the claim? -/
def violates (m : FinModel) : Claim → Bool
  | .sub a b =>
      (m.holdsCls a (.node 0) && !m.holdsCls b (.node 0)) ||
      (!(a ∈ m.cofin) && m.cls.any fun e => decide (e.1 = a) && !m.holdsCls b e.2)
  | .disj a b =>
      (m.holdsCls a (.node 0) && m.holdsCls b (.node 0)) ||
      (!(a ∈ m.cofin) && m.cls.any fun e => decide (e.1 = a) && m.holdsCls b e.2)
  | .empty a =>
      m.holdsCls a (.node 0) ||
      (!(a ∈ m.cofin) && m.cls.any fun e => decide (e.1 = a))
  | .incons => true
  | .prop r => m.violatesProp r

/-- Element as a Lean source expression, for generated kernel proofs. -/
def _root_.MetaOntology.Elt.toLean : Elt → String
  | .node k => s!".node {k}"
  | .val s => s!".val {repr s}"

/-- Finite model as a Lean source expression, for generated kernel proofs. -/
def toLean (m : FinModel) : String :=
  let clsStr := ", ".intercalate (m.cls.map fun (a, e) => s!"({a}, {e.toLean})")
  let relStr := ", ".intercalate (m.rel.map fun (p, x, y) => s!"({p}, {x.toLean}, {y.toLean})")
  let indsStr := ", ".intercalate (m.inds.map fun (i, e) => s!"({i}, {e.toLean})")
  let unitsStr := ", ".intercalate (m.units.map fun (p, u) => s!"({p}, {repr u})")
  let cofinStr := ", ".intercalate (m.cofin.map toString)
  if m.cofin.isEmpty then
    s!"(\{ cls := [{clsStr}], rel := [{relStr}], inds := [{indsStr}], units := [{unitsStr}] } : FinModel)"
  else
    s!"(\{ cls := [{clsStr}], rel := [{relStr}], inds := [{indsStr}], units := [{unitsStr}], cofin := [{cofinStr}] } : FinModel)"

end FinModel

/-! ## Building a countermodel -/

/-- Class atoms of a set, decoded. -/
def classesOf (S : List Nat) : List Nat :=
  S.filterMap fun k => if k % 3 = 0 then some (k / 3) else none

/-- The one-thing model of the claim's closure. For core rules this is always a
countermodel when the claim is not derived. -/
def coreModel (rules : List Rule) (c : Claim) : FinModel where
  cls := (classesOf (reach (ruleEdges rules) c.seeds)).map fun a => (a, .node 0)
  rel := []
  inds := []
  units := []

/-- Values a node with atoms `T` gets in a countermodel: `(p, ds, n)` means `n`
distinct `p` values in every class of `ds`. -/
def needsN (rules : List Rule) (T : List Nat) : List (Nat × List Nat × Nat) :=
  rules.flatMap fun r => match r with
    | .someVal a p d => if 3 * a ∈ T then [(p, [d], 1)] else []
    | .minCard a p n => if 3 * a ∈ T ∧ 0 < n then [(p, [], n)] else []
    | _ => []

/-- Same atoms, as sets. -/
def sameAtoms (S T : List Nat) : Bool :=
  S.all (fun s => decide (s ∈ T)) && T.all (fun t => decide (t ∈ S))

/-- One required value of node `x` (atoms `T`): a node with the atoms the value
must have. A single value reuses a node that has exactly those atoms, so a cycle
of required values closes; `n` values get `n` new nodes. -/
def addVal (rules : List Rule) (x : Elt) (T : List Nat)
    (acc : List (Elt × List Nat) × List (Nat × Elt × Elt) × Nat) (need : Nat × List Nat × Nat) :
    List (Elt × List Nat) × List (Nat × Elt × Elt) × Nat :=
  let (nodes, rel, next) := acc
  let (p, ds, n) := need
  let U := closure rules (valSeeds rules T p ds)
  if n = 1 then
    match nodes.find? (fun nd => sameAtoms nd.2 U) with
    | some (y, _) => (nodes, (p, x, y) :: rel, next)
    | none => (nodes ++ [(.node next, U)], (p, x, .node next) :: rel, next + 1)
  else
    let ys := (List.range n).map fun t => Elt.node (next + t)
    (nodes ++ ys.map (·, U), ys.map (p, x, ·) ++ rel, next + n)

/-- Give every node, in order, the values it must have, for at most `fuel`
nodes. -/
def growVals (rules : List Rule) : Nat → List (Elt × List Nat) → List (Nat × Elt × Elt) → Nat → Nat →
    List (Elt × List Nat) × List (Nat × Elt × Elt)
  | 0, nodes, rel, _, _ => (nodes, rel)
  | fuel + 1, nodes, rel, i, next =>
    match nodes[i]? with
    | none => (nodes, rel)
    | some (x, T) =>
      let (nodes, rel, next) := (needsN rules T).foldl (addVal rules x T) (nodes, rel, next)
      growVals rules fuel nodes rel (i + 1) next

/-- Transitive closure step for one property on a finite relation list. -/
def transCloseStep (p : Nat) (rel : List (Nat × Elt × Elt)) : List (Nat × Elt × Elt) :=
  let ps := rel.filter fun e => decide (e.1 = p)
  dedup (rel ++ ps.flatMap fun e => ps.filterMap fun e' =>
    if e.2.2 = e'.2.1 then some (p, e.2.1, e'.2.2) else none)

/-- One round of `p ∘ q ⊑ r` on a finite relation list. -/
def chainCloseStep (p q r : Nat) (rel : List (Nat × Elt × Elt)) : List (Nat × Elt × Elt) :=
  let ps := rel.filter fun e => decide (e.1 = p)
  let qs := rel.filter fun e => decide (e.1 = q)
  dedup (rel ++ ps.flatMap fun e => qs.filterMap fun e' =>
    if e.2.2 = e'.2.1 then some (r, e.2.1, e'.2.2) else none)

/-- Close relations under `subProp`, `inv`, `symm`, `trans`, and (two rounds of) `chain`. -/
def closeRel (rules : List Rule) (rel0 : List (Nat × Elt × Elt)) : List (Nat × Elt × Elt) :=
  let rel1 := dedup (rel0.flatMap fun (p, x, y) =>
    (propUp rules p).map (fun q => (q, x, y)) ++
    (propInv rules p).map (fun q => (q, y, x)))
  let tprops := dedup (rules.filterMap fun r => match r with | .trans p => some p | _ => none)
  let rel2 := tprops.foldl (fun acc p => transCloseStep p (transCloseStep p acc)) rel1
  let chains := rules.filterMap fun r => match r with | .chain p q r => some (p, q, r) | _ => none
  let rel2 := if chains.isEmpty then rel2 else
    let up (rel : List (Nat × Elt × Elt)) := dedup (rel.flatMap fun (p, x, y) =>
      (propUp rules p).map (fun q => (q, x, y)) ++ (propInv rules p).map (fun q => (q, y, x)))
    let round (rel : List (Nat × Elt × Elt)) :=
      up (chains.foldl (fun acc (p, q, r) => chainCloseStep p q r acc) rel)
    round (round rel2)
  dedup (rel2.flatMap fun (p, x, y) =>
    (propUp rules p).map (fun q => (q, x, y)) ++
    (propInv rules p).map (fun q => (q, y, x)))

/-- Pick a non-clashing branch for each `union` rule that applies to `T`,
preferring a branch that avoids the claim's target class when refuting. -/
def pickUnions (rules : List Rule) (c : Claim) (T : List Nat) : List Nat :=
  let avoid := match c with
    | .sub _ b | .prop (.dom _ b) | .prop (.rng _ b) => some (3 * b)
    | _ => none
  rules.foldl (fun acc r => match r with
    | .union a bs =>
      if 3 * a ∈ acc && !(bs.any fun b => decide (3 * b ∈ acc)) then
        let ok (b : Nat) := !clashW rules (closure rules (3 * b :: acc))
        let chosen := match avoid with
          | some t => (bs.find? (fun b => ok b && !(t ∈ closure rules (3 * b :: acc)))).orElse (fun _ => bs.find? ok)
          | none => bs.find? ok
        match chosen with
        | some b => closure rules (3 * b :: acc)
        | none => acc
      else acc
    | _ => acc) T

/-- The other things of the hypothetical pairs a property rule speaks of, with
their atoms, and the pairs: `(p, i, j)`, where thing 0 is the subject of
`PropRule.seeds` and thing `k + 1` the `k`-th listed here. -/
def PropRule.shape : PropRule → List (List Nat) × List (Nat × Nat × Nat)
  | .dom p _ | .rng p _ | .subProp p _ | .symm p | .unusable p => ([[3 * p + 2]], [(p, 0, 1)])
  | .func p => ([[3 * p + 2], [3 * p + 2]], [(p, 0, 1), (p, 0, 2)])
  | .invFunc p => ([[3 * p + 1], [3 * p + 2]], [(p, 0, 2), (p, 1, 2)])
  | .trans p => ([[3 * p + 2, 3 * p + 1], [3 * p + 2]], [(p, 0, 1), (p, 1, 2)])
  | .irrefl p => ([], [(p, 0, 0)])
  | .disjProp p q => ([[3 * p + 2, 3 * q + 2]], [(p, 0, 1), (q, 0, 1)])

def Claim.shape : Claim → List (List Nat) × List (Nat × Nat × Nat)
  | .prop r => r.shape
  | _ => ([], [])

/-- A best-effort countermodel for rule sets beyond the core: one node per
individual, one witness for the claim, one per `overlap` rule, data values for
definitions, and nodes for required values. The checker decides whether it
works. -/
def extModel (rules : List Rule) (c : Claim) : FinModel :=
  let inds := individuals rules
  let base := (inds.foldl max 0) + 2
  let ovs : List (Nat × Nat) := rules.filterMap fun r => match r with
    | .overlap a b => some (a, b)
    | _ => none
  -- (element, seed atoms)
  let elems : List (Elt × List Nat) :=
    [(.node 0, c.seeds)] ++
    inds.map (fun i => (.node (i + 1), seedsInd rules i)) ++
    (ovs.zipIdx.map fun (ab, j) => (.node (base + j), [3 * ab.1, 3 * ab.2])) ++
    (c.shape.1.zipIdx.map fun (s, j) =>
      -- a value of the subject is in every class the subject's restrictions give it
      (.node (base + ovs.length + j), s ++ c.shape.2.flatMap fun e =>
        if e.2.1 = 0 ∧ e.2.2 = j + 1 then valSeeds rules (closure rules c.seeds) e.1 [] else []))
  let hypNode (k : Nat) : Elt := if k = 0 then .node 0 else .node (base + ovs.length + (k - 1))
  let hypRel : List (Nat × Elt × Elt) := c.shape.2.map fun e => (e.1, hypNode e.2.1, hypNode e.2.2)
  let typed0 : List (Elt × List Nat) := elems.map fun (x, s) => (x, pickUnions rules c (closure rules s))
  let (typed, valRel) := growVals rules 64 typed0 [] 0 (base + ovs.length + c.shape.1.length + 1)
  let cls0 : List (Nat × Elt) := dedup (typed.flatMap fun (x, T) => (classesOf T).map fun a => (a, x))
  let factRel : List (Nat × Elt × Elt) := rules.filterMap fun r => match r with
    | .edge p i j => some (p, .node (i + 1), .node (j + 1))
    | .attr p i v => some (p, .node (i + 1), .val v)
    | _ => none
  let defRel : List (Nat × Elt × Elt) := typed.flatMap fun (x, T) =>
    rules.filterMap fun r => match r with
      | .defn a _ p v => if 3 * a ∈ T then some (p, x, .val v) else none
      | .hasVal a p i => if 3 * a ∈ T then some (p, x, .node (i + 1)) else none
      | .hasLit a p v => if 3 * a ∈ T then some (p, x, .val v) else none
      | _ => none
  let rel := closeRel rules (hypRel ++ factRel ++ defRel ++ valRel)
  -- For `comp a b`, make `a` cofinite with exceptions matching `b`
  let cofin : List Nat := dedup (rules.filterMap fun r => match r with
    | .comp a _ => some a
    | .allValRev a _ _ => some a
    | .maxCardRev a _ _ => some a
    | _ => none)
  let cls1 := cls0.filter fun e => !(e.1 ∈ cofin)
  let compExc := rules.flatMap fun r => match r with
    | .comp a b =>
      if a ∈ cofin && !(b ∈ cofin) then
        cls1.filterMap fun e => if e.1 = b then some (a, e.2) else none
      else []
    | _ => []
  let cls := dedup (cls1 ++ compExc)
  let unitProps := dedup (rules.flatMap fun r => match r with
    | .unit p _ => [p]
    | .sameUnit p q => [p, q]
    | _ => [])
  let units := unitProps.map fun p =>
    let comp := reach (unitEdges rules) [p]
    (p, (rules.findSome? fun r => match r with
      | .unit q u => if q ∈ comp then some u else none
      | _ => none).getD "")
  { cls := cls
    rel := rel
    inds := inds.map fun i => (i, .node (i + 1))
    units := units
    cofin := cofin }

/-! ## The judge -/

/-- The answer of the judge. -/
inductive Verdict where
  | proved
  | refuted (m : FinModel)
  | unknown
  deriving Repr, Inhabited

def Verdict.isProved : Verdict → Bool
  | .proved => true
  | _ => false

def Verdict.isRefuted : Verdict → Bool
  | .refuted _ => true
  | _ => false

def Verdict.model? : Verdict → Option FinModel
  | .refuted m => some m
  | _ => none

/-- Try a candidate countermodel; keep it only if the checker accepts it. -/
def tryModel (rules : List Rule) (c : Claim) (m : FinModel) : Verdict :=
  if m.checkAll rules && m.violates c then .refuted m else .unknown

/-- Proved (at witness depth `depth`), refuted with a checked finite model, or unknown. -/
def judgeWith (depth : Nat) (rules : List Rule) (c : Claim) : Verdict :=
  if derivesWith depth rules c then .proved
  else if rules.all Rule.isCore && c.isClass then tryModel rules c (coreModel rules c)
  else tryModel rules c (extModel rules c)

/-- Proved, refuted with a checked finite model, or unknown. -/
def judge (rules : List Rule) (c : Claim) : Verdict :=
  judgeWith witnessDepth rules c

/-- Try `judgeWith` at increasing depths until the claim is decided, returning the
verdict together with the depth that produced it. -/
def judgeProgressive (rules : List Rule) (c : Claim) (depths : List Nat := progressiveDepths) :
    Verdict × Nat :=
  let rec go : List Nat → Verdict × Nat
    | [] => (judge rules c, witnessDepth)
    | [d] => (judgeWith d rules c, d)
    | d :: rest =>
      match judgeWith d rules c with
      | .proved => (.proved, d)
      | .refuted m => (.refuted m, d)
      | .unknown => go rest
  go depths

/-- Find a checked finite model satisfying every rule in `rules`. Tries the
empty model first (O(|rules|)), then falls back to `extModel rules .incons`. -/
def consistencyModel (rules : List Rule) : Option FinModel :=
  let empty : FinModel := { cls := [], rel := [], inds := [], units := [] }
  if empty.checkAll rules then some empty
  else
    let m := extModel rules .incons
    if m.checkAll rules then some m else none

end MetaOntology
