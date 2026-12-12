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
Every derivation step has one premise, so closing a set of atoms is graph
reachability.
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
  | _ => []

def ruleEdges (rules : List Rule) : List (Nat × Nat) := rules.flatMap edgesOf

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
  let E := ruleEdges rules
  unitClash rules ||
  (individuals rules).any (fun i =>
    let S := reach E (seedsInd rules i)
    clashC rules S || clashFact rules i S) ||
  rules.any fun r => match r with
    | .overlap a b => clashC rules (reach E [3 * a, 3 * b])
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
      let S := reach (ruleEdges rules) [3 * a]
      decide (3 * b ∈ S) || clashC rules S
  | .disj a b => clashC rules (reach (ruleEdges rules) [3 * a, 3 * b])
  | .empty a => clashC rules (reach (ruleEdges rules) [3 * a])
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

/-- Properties above `p`, `p` included. -/
def superProps (rules : List Rule) (p : Nat) : List Nat :=
  (reach (ruleEdges rules) [3 * p + 1]).filterMap fun k =>
    if k % 3 = 1 then some (k / 3) else none

/-- A best-effort countermodel for rule sets beyond the core: one node per
individual, one witness for the claim, one per `overlap` rule, data values for
definitions, and fresh nodes for required values. The checker decides whether
it works. -/
def extModel (rules : List Rule) (c : Claim) : FinModel :=
  let E := ruleEdges rules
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
  let typed : List (Elt × List Nat) := elems.map fun (x, s) => (x, classesOf (reach E s))
  let cls0 : List (Nat × Elt) := typed.flatMap fun (x, as) => as.map fun a => (a, x)
  let factRel : List (Nat × Elt × Elt) := rules.filterMap fun r => match r with
    | .edge p i j => some (p, .node (i + 1), .node (j + 1))
    | .attr p i v => some (p, .node (i + 1), .val v)
    | _ => none
  let defRel : List (Nat × Elt × Elt) := typed.flatMap fun (x, as) =>
    rules.filterMap fun r => match r with
      | .defn a _ p v => if a ∈ as then some (p, x, .val v) else none
      | _ => none
  -- fresh successors for `minCard` (one level deep)
  let fresh0 := base + ovs.length + 1
  let needs : List (Elt × Nat × Nat) := typed.flatMap fun (x, as) =>
    rules.filterMap fun r => match r with
      | .minCard a p n => if a ∈ as ∧ 0 < n then some (x, p, n) else none
      | _ => none
  let freshNodes : List (Elt × Nat × Elt) := (needs.zipIdx.flatMap fun ((x, p, n), j) =>
    (List.range n).map fun t => (x, p, Elt.node (fresh0 + j * 64 + t)))
  let freshRel := freshNodes.map fun (x, p, y) => (p, x, y)
  let freshCls : List (Nat × Elt) := freshNodes.flatMap fun (_, p, y) =>
    (classesOf (reach E [3 * p + 2])).map fun a => (a, y)
  let rel0 := factRel ++ defRel ++ freshRel
  let rel := dedup (rel0.flatMap fun (p, x, y) => (superProps rules p).map fun q => (q, x, y))
  let unitProps := dedup (rules.flatMap fun r => match r with
    | .unit p _ => [p]
    | .sameUnit p q => [p, q]
    | _ => [])
  let units := unitProps.map fun p =>
    let comp := reach (unitEdges rules) [p]
    (p, (rules.findSome? fun r => match r with
      | .unit q u => if q ∈ comp then some u else none
      | _ => none).getD "")
  { cls := dedup (cls0 ++ freshCls)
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
