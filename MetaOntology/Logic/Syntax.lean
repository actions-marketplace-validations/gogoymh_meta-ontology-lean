/-!
# Structure layer: rules, claims and their meaning

Every ontology, mapping, layer and case is read into values of these types.
Inputs are never translated into Lean source; they become data, so a reader
bug cannot introduce an axiom.

Ids are global numbers. Classes and properties share one id space;
individuals have their own.
-/

namespace MetaOntology

/-- One rule of the structure layer. -/
inductive Rule where
  /-- every `a` is a `b` -/
  | sub (a b : Nat)
  /-- nothing is both `a` and `b` -/
  | disj (a b : Nat)
  /-- every `p` pair is a `q` pair -/
  | subProp (p q : Nat)
  /-- every subject of `p` is an `a` (all listed domains hold) -/
  | dom (p a : Nat)
  /-- every object of `p` is an `a` -/
  | rng (p a : Nat)
  /-- every subject of `p` is in one of `as` (schema.org `domainIncludes`) -/
  | domAny (p : Nat) (as : List Nat)
  /-- every object of `p` is in one of `as` -/
  | rngAny (p : Nat) (as : List Nat)
  /-- every `a` has at least `n` distinct `p` values -/
  | minCard (a p n : Nat)
  /-- every `a` has at most `n` distinct `p` values -/
  | maxCard (a p n : Nat)
  /-- every value of `p` is one of `vals` -/
  | enum (p : Nat) (vals : List String)
  /-- two `a`s that share a `p` value are the same thing -/
  | key (a p : Nat)
  /-- nothing is `p`-related to itself -/
  | irrefl (p : Nat)
  /-- `a` is exactly the `b`s whose `p` has value `v` -/
  | defn (a b p : Nat) (v : String)
  /-- the values of `p` are measured in `u` -/
  | unit (p : Nat) (u : String)
  /-- `p` and `q` must use the same unit (added by a property mapping) -/
  | sameUnit (p q : Nat)
  /-- something is both `a` and `b` -/
  | overlap (a b : Nat)
  /-- individual `i` is an `a` -/
  | isA (i a : Nat)
  /-- individual `i` is not an `a` -/
  | notA (i a : Nat)
  /-- individual `i` is `p`-related to individual `j` -/
  | edge (p i j : Nat)
  /-- individual `i` has `p` value `v` -/
  | attr (p i : Nat) (v : String)
  /-- every `a` has a `p` value that is a `d` (OWL `someValuesFrom`) -/
  | someVal (a p d : Nat)
  /-- every `p` value of an `a` is a `d` (OWL `allValuesFrom`) -/
  | allVal (a p d : Nat)
  /-- whatever is in every class of `bs` is an `a` (the other half of a class
  defined as the intersection of named classes) -/
  | inter (a : Nat) (bs : List Nat)
  /-- every `a` has individual `i` as a `p` value (OWL `hasValue` with individual) -/
  | hasVal (a p i : Nat)
  /-- every `a` has literal `v` as a `p` value (OWL `hasValue` with literal) -/
  | hasLit (a p : Nat) (v : String)
  /-- every `a` is in at least one class of `bs` (OWL `unionOf`, forward half) -/
  | union (a : Nat) (bs : List Nat)
  /-- `a` is the complement of `b`: `x` is in `a` iff `x` is not in `b` (OWL `complementOf`) -/
  | comp (a b : Nat)
  /-- `p` and `q` are inverses of each other (OWL `inverseOf`) -/
  | inv (p q : Nat)
  /-- `p` is transitive (OWL `TransitiveProperty`) -/
  | trans (p : Nat)
  /-- `p` is symmetric (OWL `SymmetricProperty`) -/
  | symm (p : Nat)
  /-- anything with a `p` value in `d` is an `a` (reverse of `someValuesFrom`) -/
  | someValRev (a p d : Nat)
  /-- anything whose `p` values are all in `d` is an `a` (reverse of `allValuesFrom`) -/
  | allValRev (a p d : Nat)
  /-- anything with individual `i` as a `p` value is an `a` (reverse of `hasValue` individual) -/
  | hasValRev (a p i : Nat)
  /-- anything with literal `v` as a `p` value is an `a` (reverse of `hasValue` literal) -/
  | hasLitRev (a p : Nat) (v : String)
  /-- anything with at least `n` distinct `p` values is an `a` (reverse of `minCardinality`) -/
  | minCardRev (a p n : Nat)
  /-- `p` is functional: everything has at most one `p` value (OWL `FunctionalProperty`) -/
  | func (p : Nat)
  /-- anything with at most `n` distinct `p` values is an `a` (reverse of `maxCardinality`) -/
  | maxCardRev (a p n : Nat)
  /-- `a` is exactly the listed individuals (OWL `oneOf`) -/
  | oneOf (a : Nat) (is : List Nat)
  /-- individuals `i` and `j` are distinct (OWL `differentFrom`) -/
  | diffInd (i j : Nat)
  /-- a `p` value of a thing followed by a `q` value of that value is an `r`
  value of the thing: `p ∘ q ⊑ r` (OWL `propertyChainAxiom`) -/
  | chain (p q r : Nat)
  /-- no pair is both a `p` pair and a `q` pair (OWL `propertyDisjointWith`) -/
  | disjProp (p q : Nat)
  /-- every member of `a` is `p`-related to itself (OWL `hasSelf`, forward) -/
  | self (a p : Nat)
  /-- anything `p`-related to itself is a member of `a` (OWL `hasSelf`, reverse) -/
  | selfRev (a p : Nat)
  /-- every individual is `p`-related to itself (OWL `ReflexiveProperty`) -/
  | refl (p : Nat)
  deriving Repr, Inhabited, DecidableEq, Hashable, Ord

/-- Class and property ids a rule names (individuals and literals left out). -/
def Rule.terms : Rule → List Nat
  | .sub a b | .disj a b | .subProp a b | .dom a b | .rng a b | .key a b
  | .sameUnit a b | .overlap a b | .comp a b | .inv a b | .disjProp a b => [a, b]
  | .domAny p as | .rngAny p as | .union p as => p :: as
  | .minCard a p _ | .maxCard a p _ | .hasVal a p _ | .hasLit a p _
  | .hasValRev a p _ | .hasLitRev a p _ | .minCardRev a p _ | .maxCardRev a p _
  | .self a p | .selfRev a p => [a, p]
  | .enum p _ | .irrefl p | .unit p _ | .trans p | .symm p | .func p | .refl p => [p]
  | .defn a b p _ => [a, b, p]
  | .isA _ a | .notA _ a | .oneOf a _ => [a]
  | .edge p _ _ | .attr p _ _ => [p]
  | .someVal a p d | .allVal a p d | .someValRev a p d | .allValRev a p d => [a, p, d]
  | .inter a bs => a :: bs
  | .diffInd _ _ => []
  | .chain p q r => [p, q, r]

/-- Property ids a rule names. -/
def Rule.props : Rule → List Nat
  | .subProp p q | .sameUnit p q | .inv p q | .disjProp p q => [p, q]
  | .dom p _ | .rng p _ | .domAny p _ | .rngAny p _ | .enum p _ | .irrefl p | .unit p _
  | .trans p | .symm p | .func p | .edge p _ _ | .attr p _ _ | .refl p => [p]
  | .minCard _ p _ | .maxCard _ p _ | .hasVal _ p _ | .hasLit _ p _ | .key _ p
  | .hasValRev _ p _ | .hasLitRev _ p _ | .minCardRev _ p _ | .maxCardRev _ p _
  | .defn _ _ p _ | .someVal _ p _ | .allVal _ p _ | .someValRev _ p _ | .allValRev _ p _
  | .self _ p | .selfRev _ p => [p]
  | .chain p q r => [p, q, r]
  | _ => []

/-- Core rules: the fragment in which every class claim is decided. -/
def Rule.isCore : Rule → Bool
  | .sub .. | .disj .. | .subProp .. | .dom .. | .rng .. => true
  | _ => false

/-- A rule about one property, as a question: what a mapping may add to an
ontology that never said it. -/
inductive PropRule where
  /-- every subject of `p` is an `a` -/
  | dom (p a : Nat)
  /-- every object of `p` is an `a` -/
  | rng (p a : Nat)
  /-- every `p` pair is a `q` pair -/
  | subProp (p q : Nat)
  /-- everything has at most one `p` value -/
  | func (p : Nat)
  /-- everything is the `p` value of at most one thing -/
  | invFunc (p : Nat)
  /-- every `p` pair holds both ways -/
  | symm (p : Nat)
  /-- `p` is transitive -/
  | trans (p : Nat)
  /-- nothing is `p`-related to itself -/
  | irrefl (p : Nat)
  /-- no pair is both a `p` pair and a `q` pair -/
  | disjProp (p q : Nat)
  /-- `p` can have no pair at all -/
  | unusable (p : Nat)
  deriving Repr, Inhabited, DecidableEq, Hashable

/-- What the judge is asked. -/
inductive Claim where
  /-- every `a` is a `b` -/
  | sub (a b : Nat)
  /-- nothing can be both `a` and `b` -/
  | disj (a b : Nat)
  /-- `a` is necessarily empty -/
  | empty (a : Nat)
  /-- the rules have no model at all -/
  | incons
  /-- a rule about a property -/
  | prop (r : PropRule)
  deriving Repr, Inhabited, DecidableEq, Hashable

/-- A model: a set of things, a subset per class, a set of pairs per property. -/
structure Model where
  E : Type
  cls : Nat → E → Prop
  rel : Nat → E → E → Prop
  ind : Nat → E
  lit : String → E
  unitOf : Nat → String
  lit_inj : ∀ s t, lit s = lit t → s = t

namespace Rule

/-- The condition a model must meet for one rule. Anything not written down is
left open: it is neither true nor false. -/
def holds (M : Model) : Rule → Prop
  | .sub a b => ∀ x, M.cls a x → M.cls b x
  | .disj a b => ∀ x, M.cls a x → M.cls b x → False
  | .subProp p q => ∀ x y, M.rel p x y → M.rel q x y
  | .dom p a => ∀ x y, M.rel p x y → M.cls a x
  | .rng p a => ∀ x y, M.rel p x y → M.cls a y
  | .domAny p as => ∀ x y, M.rel p x y → ∃ a ∈ as, M.cls a x
  | .rngAny p as => ∀ x y, M.rel p x y → ∃ a ∈ as, M.cls a y
  | .minCard a p n => ∀ x, M.cls a x → ∃ l : List M.E, l.Nodup ∧ n ≤ l.length ∧ ∀ y ∈ l, M.rel p x y
  | .maxCard a p n => ∀ x, M.cls a x → ∀ l : List M.E, l.Nodup → (∀ y ∈ l, M.rel p x y) → l.length ≤ n
  | .enum p vals => ∀ x y, M.rel p x y → ∃ v ∈ vals, y = M.lit v
  | .key a p => ∀ x x' y, M.cls a x → M.cls a x' → M.rel p x y → M.rel p x' y → x = x'
  | .irrefl p => ∀ x, M.rel p x x → False
  | .defn a b p v => ∀ x, M.cls a x ↔ (M.cls b x ∧ M.rel p x (M.lit v))
  | .unit p u => M.unitOf p = u
  | .sameUnit p q => M.unitOf p = M.unitOf q
  | .overlap a b => ∃ x, M.cls a x ∧ M.cls b x
  | .isA i a => M.cls a (M.ind i)
  | .notA i a => M.cls a (M.ind i) → False
  | .edge p i j => M.rel p (M.ind i) (M.ind j)
  | .attr p i v => M.rel p (M.ind i) (M.lit v)
  | .someVal a p d => ∀ x, M.cls a x → ∃ y, M.rel p x y ∧ M.cls d y
  | .allVal a p d => ∀ x y, M.cls a x → M.rel p x y → M.cls d y
  | .inter a bs => ∀ x, (∀ b ∈ bs, M.cls b x) → M.cls a x
  | .hasVal a p i => ∀ x, M.cls a x → M.rel p x (M.ind i)
  | .hasLit a p v => ∀ x, M.cls a x → M.rel p x (M.lit v)
  | .union a bs => ∀ x, M.cls a x → ∃ b ∈ bs, M.cls b x
  | .comp a b => ∀ x, M.cls a x ↔ ¬ M.cls b x
  | .inv p q => ∀ x y, M.rel p x y ↔ M.rel q y x
  | .trans p => ∀ x y z, M.rel p x y → M.rel p y z → M.rel p x z
  | .symm p => ∀ x y, M.rel p x y → M.rel p y x
  | .someValRev a p d => ∀ x, (∃ y, M.rel p x y ∧ M.cls d y) → M.cls a x
  | .allValRev a p d => ∀ x, (∀ y, M.rel p x y → M.cls d y) → M.cls a x
  | .hasValRev a p i => ∀ x, M.rel p x (M.ind i) → M.cls a x
  | .hasLitRev a p v => ∀ x, M.rel p x (M.lit v) → M.cls a x
  | .minCardRev a p n => ∀ x, (∃ l : List M.E, l.Nodup ∧ n ≤ l.length ∧ ∀ y ∈ l, M.rel p x y) → M.cls a x
  | .func p => ∀ x y z, M.rel p x y → M.rel p x z → y = z
  | .maxCardRev a p n => ∀ x, (∀ l : List M.E, l.Nodup → (∀ y ∈ l, M.rel p x y) → l.length ≤ n) → M.cls a x
  | .oneOf a is => ∀ x, M.cls a x ↔ ∃ i ∈ is, x = M.ind i
  | .diffInd i j => M.ind i ≠ M.ind j
  | .chain p q r => ∀ x y z, M.rel p x y → M.rel q y z → M.rel r x z
  | .disjProp p q => ∀ x y, M.rel p x y → M.rel q x y → False
  | .self a p => ∀ x, M.cls a x → M.rel p x x
  | .selfRev a p => ∀ x, M.rel p x x → M.cls a x
  | .refl p => ∀ x, M.rel p x x

end Rule

/-- `M` satisfies every rule in the list. -/
def Sat (M : Model) (rules : List Rule) : Prop := ∀ r ∈ rules, r.holds M

/-- The meaning of a property rule in one model. -/
def PropRule.holds (M : Model) : PropRule → Prop
  | .dom p a => ∀ x y, M.rel p x y → M.cls a x
  | .rng p a => ∀ x y, M.rel p x y → M.cls a y
  | .subProp p q => ∀ x y, M.rel p x y → M.rel q x y
  | .func p => ∀ x y z, M.rel p x y → M.rel p x z → y = z
  | .invFunc p => ∀ x y z, M.rel p x z → M.rel p y z → x = y
  | .symm p => ∀ x y, M.rel p x y → M.rel p y x
  | .trans p => ∀ x y z, M.rel p x y → M.rel p y z → M.rel p x z
  | .irrefl p => ∀ x, M.rel p x x → False
  | .disjProp p q => ∀ x y, M.rel p x y → M.rel q x y → False
  | .unusable p => ∀ x y, M.rel p x y → False

/-- The same property rule as a rule an ontology can state. "At most one subject
per value" is written with an inverse property (`inv q p`, `func q`), so it has
no single rule; "no pair at all" is a property disjoint with itself. -/
def PropRule.rule? : PropRule → Option Rule
  | .dom p a => some (.dom p a)
  | .rng p a => some (.rng p a)
  | .subProp p q => some (.subProp p q)
  | .func p => some (.func p)
  | .invFunc _ => none
  | .symm p => some (.symm p)
  | .trans p => some (.trans p)
  | .irrefl p => some (.irrefl p)
  | .disjProp p q => some (.disjProp p q)
  | .unusable p => some (.disjProp p p)

/-- The property rule and the rule it is written as mean the same. -/
theorem PropRule.rule?_holds {M : Model} {r : PropRule} {q : Rule} (h : r.rule? = some q) :
    q.holds M ↔ r.holds M := by
  cases r <;> simp only [PropRule.rule?, Option.some.injEq, reduceCtorEq] at h <;> subst h
  case unusable p => exact ⟨fun h x y hxy => h x y hxy hxy, fun h x y hxy _ => h x y hxy⟩
  all_goals exact Iff.rfl

/-- "At most one subject per value" is what an inverse with at most one value says. -/
theorem PropRule.invFunc_holds {M : Model} {p q : Nat} (h : (Rule.inv q p).holds M) :
    (PropRule.invFunc p).holds M ↔ (Rule.func q).holds M :=
  ⟨fun hp x y z hxy hxz => hp y z x ((h x y).mp hxy) ((h x z).mp hxz),
   fun hq x y z hxz hyz => hq z x y ((h z x).mpr hxz) ((h z y).mpr hyz)⟩

/-- The meaning of a claim in one model. -/
def Claim.holds (M : Model) : Claim → Prop
  | .sub a b => ∀ x, M.cls a x → M.cls b x
  | .disj a b => ∀ x, M.cls a x → M.cls b x → False
  | .empty a => ∀ x, M.cls a x → False
  | .incons => False
  | .prop r => r.holds M

/-- The claim is about classes, not about a property. -/
def Claim.isClass : Claim → Bool
  | .prop _ => false
  | _ => true

/-- The claim holds in every model of the rules. -/
def Entails (rules : List Rule) (c : Claim) : Prop := ∀ M : Model, Sat M rules → c.holds M

/-- A rule follows from the rules: it holds in every model of them. -/
def EntailsRule (rules : List Rule) (r : Rule) : Prop := ∀ M : Model, Sat M rules → r.holds M

/-- The rules have a model. -/
def Consistent (rules : List Rule) : Prop := ∃ M : Model, Sat M rules

end MetaOntology
