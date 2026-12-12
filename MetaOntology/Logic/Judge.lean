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

/-- All atoms derivable from `S`. Each round adds a new conclusion, so the
number of several-premise steps is enough rounds. -/
def closure (rules : List Rule) (S : List Nat) : List Nat :=
  closeF (ruleEdges rules) (ruleHorn rules) (ruleHorn rules).length S

/-- Subproperty steps only. -/
def propEdges (rules : List Rule) : List (Nat × Nat) :=
  rules.flatMap fun r => match r with
    | .subProp p q => [(p, q)]
    | _ => []

/-- Properties above `p` by subproperty rules, `p` included: a `p` pair is a
pair of each of them. -/
def propUp (rules : List Rule) (p : Nat) : List Nat := reach (propEdges rules) [p]

/-- Values a thing with atoms `T` must have: a `p` value in every class of `ds`. -/
def needs (rules : List Rule) (T : List Nat) : List (Nat × List Nat) :=
  rules.flatMap fun r => match r with
    | .someVal a p d => if 3 * a ∈ T then [(p, [d])] else []
    | .minCard a p n => if 3 * a ∈ T ∧ 0 < n then [(p, [])] else []
    | _ => []

/-- Atoms of a `p` value, in every class of `ds`, of a thing with atoms `T`. -/
def valSeeds (rules : List Rule) (T : List Nat) (p : Nat) (ds : List Nat) : List Nat :=
  (3 * p + 2) :: (ds.map (3 * ·) ++ rules.flatMap fun r => match r with
    | .allVal b q e => if decide (3 * b ∈ T) && decide (q ∈ propUp rules p) then [3 * e] else []
    | _ => [])

/-- A contradiction among the atoms of one thing. -/
def clashC (rules : List Rule) (S : List Nat) : Bool :=
  rules.any fun r => match r with
    | .disj a b => decide (3 * a ∈ S) && decide (3 * b ∈ S)
    | .minCard a p n => rules.any fun r' => match r' with
        | .maxCard b q m =>
            decide (m < n) && decide (3 * a ∈ S) && decide (3 * b ∈ S) &&
              (decide (p = q) || rules.any fun r'' => match r'' with
                | .subProp p' q' => decide (p' = p) && decide (q' = q)
                | _ => false)
        | _ => false
    | _ => false

/-- A contradiction in a thing with atoms `T`, or in a value it must have,
looking `k` values deep. -/
def clashX (rules : List Rule) : Nat → List Nat → Bool
  | 0, T => clashC rules T
  | k + 1, T => clashC rules T || (needs rules T).any fun n =>
      clashX rules k (closure rules (valSeeds rules T n.1 n.2))

/-- How many values deep a contradiction is looked for. -/
def witnessDepth : Nat := 3

def clashW (rules : List Rule) (T : List Nat) : Bool := clashX rules witnessDepth T

/-- Atoms the facts give individual `i`. -/
def seedsInd (rules : List Rule) (i : Nat) : List Nat :=
  rules.flatMap fun r => match r with
    | .isA j a => if j = i then [3 * a] else []
    | .edge p j k => (if j = i then [3 * p + 1] else []) ++ (if k = i then [3 * p + 2] else [])
    | .attr p j _ => if j = i then [3 * p + 1] else []
    | _ => []

/-- Contradictions that only an individual can have. -/
def clashFact (rules : List Rule) (i : Nat) (S : List Nat) : Bool :=
  rules.any fun r => match r with
    | .notA j a => decide (j = i) && decide (3 * a ∈ S)
    | .attr p j v => decide (j = i) && rules.any fun r' => match r' with
        | .enum q vals => decide (q = p) && !decide (v ∈ vals)
        | _ => false
    | .edge p j k => decide (j = i) && decide (k = i) && rules.any fun r' => match r' with
        | .irrefl q => decide (q = p)
        | _ => false
    | _ => false

def individuals (rules : List Rule) : List Nat :=
  dedup (rules.flatMap fun r => match r with
    | .isA i _ | .notA i _ | .attr _ i _ => [i]
    | .edge _ i j => [i, j]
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

/-- The rules have no model, by a contradiction the derivation finds. -/
def inconsB (rules : List Rule) : Bool :=
  unitClash rules ||
  (individuals rules).any (fun i =>
    let S := closure rules (seedsInd rules i)
    clashW rules S || clashFact rules i S) ||
  rules.any fun r => match r with
    | .overlap a b => clashW rules (closure rules [3 * a, 3 * b])
    | _ => false

/-- Atoms a claim starts from: one hypothetical thing. -/
def Claim.seeds : Claim → List Nat
  | .sub a _ => [3 * a]
  | .disj a b => [3 * a, 3 * b]
  | .empty a => [3 * a]
  | .incons => []

/-- The claim follows by derivation. -/
def derives (rules : List Rule) (c : Claim) : Bool :=
  inconsB rules ||
  match c with
  | .sub a b =>
      let S := closure rules [3 * a]
      decide (3 * b ∈ S) || clashW rules S
  | .disj a b => clashW rules (closure rules [3 * a, 3 * b])
  | .empty a => clashW rules (closure rules [3 * a])
  | .incons => false

/-! ## Finite models -/

/-- Elements of a finite model: nodes and data values. -/
inductive Elt where
  | node (k : Nat)
  | val (s : String)
  deriving Repr, DecidableEq, Inhabited, Hashable, Ord

/-- A finite model written out as lists. -/
structure FinModel where
  cls : List (Nat × Elt)
  rel : List (Nat × Elt × Elt)
  inds : List (Nat × Elt)
  units : List (Nat × String)
  deriving Repr, Inhabited, DecidableEq

namespace FinModel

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
  cls a x := (a, x) ∈ m.cls
  rel p x y := (p, x, y) ∈ m.rel
  ind := m.ind
  lit := .val
  unitOf := m.unitOf
  lit_inj s t h := by cases h; rfl

/-- Does the finite model meet one rule? Every quantifier runs over a finite
list, so this is a plain computation. -/
def checkRule (m : FinModel) : Rule → Bool
  | .sub a b => m.cls.all fun e => !decide (e.1 = a) || decide ((b, e.2) ∈ m.cls)
  | .disj a b => m.cls.all fun e => !decide (e.1 = a) || !decide ((b, e.2) ∈ m.cls)
  | .subProp p q => m.rel.all fun e => !decide (e.1 = p) || decide ((q, e.2) ∈ m.rel)
  | .dom p a => m.rel.all fun e => !decide (e.1 = p) || decide ((a, e.2.1) ∈ m.cls)
  | .rng p a => m.rel.all fun e => !decide (e.1 = p) || decide ((a, e.2.2) ∈ m.cls)
  | .domAny p as => m.rel.all fun e => !decide (e.1 = p) || as.any fun a => decide ((a, e.2.1) ∈ m.cls)
  | .rngAny p as => m.rel.all fun e => !decide (e.1 = p) || as.any fun a => decide ((a, e.2.2) ∈ m.cls)
  | .minCard a p n => m.cls.all fun e => !decide (e.1 = a) || decide (n ≤ (m.succ p e.2).length)
  | .maxCard a p n => m.cls.all fun e => !decide (e.1 = a) || decide ((m.succ p e.2).length ≤ n)
  | .enum p vals => m.rel.all fun e => !decide (e.1 = p) || vals.any fun v => decide (e.2.2 = .val v)
  | .key a p => m.rel.all fun e => !decide (e.1 = p) || decide ((a, e.2.1) ∉ m.cls) ||
      m.rel.all fun e' => !decide (e'.1 = p) || !decide (e'.2.2 = e.2.2) ||
        decide ((a, e'.2.1) ∉ m.cls) || decide (e'.2.1 = e.2.1)
  | .irrefl p => m.rel.all fun e => !decide (e.1 = p) || !decide (e.2.1 = e.2.2)
  | .defn a b p v =>
      (m.cls.all fun e => !decide (e.1 = a) ||
        (decide ((b, e.2) ∈ m.cls) && decide ((p, e.2, Elt.val v) ∈ m.rel))) &&
      (m.cls.all fun e => !decide (e.1 = b) || !decide ((p, e.2, Elt.val v) ∈ m.rel) ||
        decide ((a, e.2) ∈ m.cls))
  | .unit p u => decide (m.unitOf p = u)
  | .sameUnit p q => decide (m.unitOf p = m.unitOf q)
  | .overlap a b => m.cls.any fun e => decide (e.1 = a) && decide ((b, e.2) ∈ m.cls)
  | .isA i a => decide ((a, m.ind i) ∈ m.cls)
  | .notA i a => !decide ((a, m.ind i) ∈ m.cls)
  | .edge p i j => decide ((p, m.ind i, m.ind j) ∈ m.rel)
  | .attr p i v => decide ((p, m.ind i, Elt.val v) ∈ m.rel)
  | .someVal a p d => m.cls.all fun e => !decide (e.1 = a) || m.rel.any fun r =>
      decide (r.1 = p) && decide (r.2.1 = e.2) && decide ((d, r.2.2) ∈ m.cls)
  | .allVal a p d => m.cls.all fun e => !decide (e.1 = a) || m.rel.all fun r =>
      !decide (r.1 = p) || !decide (r.2.1 = e.2) || decide ((d, r.2.2) ∈ m.cls)
  | .inter a bs => match bs with
    | [] => false
    | b :: rest => m.cls.all fun e => !decide (e.1 = b) ||
        !(rest.all fun c => decide ((c, e.2) ∈ m.cls)) || decide ((a, e.2) ∈ m.cls)

def checkAll (m : FinModel) (rules : List Rule) : Bool := rules.all m.checkRule

/-- Does the finite model break the claim? -/
def violates (m : FinModel) : Claim → Bool
  | .sub a b => m.cls.any fun e => decide (e.1 = a) && !decide ((b, e.2) ∈ m.cls)
  | .disj a b => m.cls.any fun e => decide (e.1 = a) && decide ((b, e.2) ∈ m.cls)
  | .empty a => m.cls.any fun e => decide (e.1 = a)
  | .incons => true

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
    (ovs.zipIdx.map fun (ab, j) => (.node (base + j), [3 * ab.1, 3 * ab.2]))
  let typed0 : List (Elt × List Nat) := elems.map fun (x, s) => (x, closure rules s)
  let (typed, valRel) := growVals rules 64 typed0 [] 0 (base + ovs.length + 1)
  let cls : List (Nat × Elt) := typed.flatMap fun (x, T) => (classesOf T).map fun a => (a, x)
  let factRel : List (Nat × Elt × Elt) := rules.filterMap fun r => match r with
    | .edge p i j => some (p, .node (i + 1), .node (j + 1))
    | .attr p i v => some (p, .node (i + 1), .val v)
    | _ => none
  let defRel : List (Nat × Elt × Elt) := typed.flatMap fun (x, T) =>
    rules.filterMap fun r => match r with
      | .defn a _ p v => if 3 * a ∈ T then some (p, x, .val v) else none
      | _ => none
  let rel0 := factRel ++ defRel ++ valRel
  let rel := dedup (rel0.flatMap fun (p, x, y) => (propUp rules p).map fun q => (q, x, y))
  let unitProps := dedup (rules.flatMap fun r => match r with
    | .unit p _ => [p]
    | .sameUnit p q => [p, q]
    | _ => [])
  let units := unitProps.map fun p =>
    let comp := reach (unitEdges rules) [p]
    (p, (rules.findSome? fun r => match r with
      | .unit q u => if q ∈ comp then some u else none
      | _ => none).getD "")
  { cls := dedup cls
    rel := rel
    inds := inds.map fun i => (i, .node (i + 1))
    units := units }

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

/-- Proved, refuted with a checked finite model, or unknown. -/
def judge (rules : List Rule) (c : Claim) : Verdict :=
  if derives rules c then .proved
  else if rules.all Rule.isCore then tryModel rules c (coreModel rules c)
  else tryModel rules c (extModel rules c)

end MetaOntology
