import MetaOntology.Logic.Syntax
import Std.Data.HashSet.Lemmas

/-!
# Query coverage proofs: compound, relational, existential, multi-hop and aggregation bounds

Proves soundness of query translation across equivalence (`same`) and subsumption
(`narrower`, `broader`) mappings for:
- class queries (`cls`)
- compound conditions (`and`, `or`)
- relational / existential role restrictions (`rel`)
- multi-hop relation chains (`hop`)
- attribute filters (`hasAttr`)
- existential boolean queries (`evalExists`)
- finite aggregation count and non-negative sum bounds (`count_bounds`, `sum_bounds`)

Also formalizes coverage classification (`full`, `partialLower`, `partialUpper`,
`withheld`) from mapping direction, key correspondence, and data completeness.
-/

namespace MetaOntology

/-- A structured query over classes, properties, and literal attributes. -/
inductive Query where
  | cls (a : Nat)
  | and (q1 q2 : Query)
  | or (q1 q2 : Query)
  | rel (p : Nat) (q : Query)
  | hop (ps : List Nat) (q : Query)
  | hasAttr (p : Nat) (v : String)
  deriving Repr, Inhabited, DecidableEq

/-- Multi-hop relational path semantics: `relChain M [p1, ..., pk] x y`. -/
def relChain (M : Model) : List Nat → M.E → M.E → Prop
  | [], x, y => x = y
  | p :: ps, x, y => ∃ z, M.rel p x z ∧ relChain M ps z y

/-- Semantics of a query in a model `M` for candidate answer `x`. -/
def Query.eval (M : Model) : Query → M.E → Prop
  | .cls a, x => M.cls a x
  | .and q1 q2, x => q1.eval M x ∧ q2.eval M x
  | .or q1 q2, x => q1.eval M x ∨ q2.eval M x
  | .rel p q, x => ∃ y, M.rel p x y ∧ q.eval M y
  | .hop ps q, x => ∃ y, relChain M ps x y ∧ q.eval M y
  | .hasAttr p v, x => M.rel p x (M.lit v)

/-- Existential (boolean) query semantics: does there exist at least one answer? -/
def Query.evalExists (M : Model) (q : Query) : Prop :=
  ∃ x, q.eval M x

/-- Translate a query using class map `cf` and property map `pf`. -/
def Query.translate (cf pf : Nat → Nat) : Query → Query
  | .cls a => .cls (cf a)
  | .and q1 q2 => .and (q1.translate cf pf) (q2.translate cf pf)
  | .or q1 q2 => .or (q1.translate cf pf) (q2.translate cf pf)
  | .rel p q => .rel (pf p) (q.translate cf pf)
  | .hop ps q => .hop (ps.map pf) (q.translate cf pf)
  | .hasAttr p v => .hasAttr (pf p) v

/-- Class IDs referenced in a query. -/
def Query.classes : Query → List Nat
  | .cls a => [a]
  | .and q1 q2 => q1.classes ++ q2.classes
  | .or q1 q2 => q1.classes ++ q2.classes
  | .rel _ q => q.classes
  | .hop _ q => q.classes
  | .hasAttr _ _ => []

/-- Property IDs referenced in a query. -/
def Query.props : Query → List Nat
  | .cls _ => []
  | .and q1 q2 => q1.props ++ q2.props
  | .or q1 q2 => q1.props ++ q2.props
  | .rel p q => p :: q.props
  | .hop ps q => ps ++ q.props
  | .hasAttr p _ => [p]

theorem relChain_sub {M : Model} {rules : List Rule} {pf : Nat → Nat}
    (hM : Sat M rules) :
    ∀ {ps : List Nat},
      (∀ p ∈ ps, Rule.subProp (pf p) p ∈ rules) →
      ∀ {x y}, relChain M (ps.map pf) x y → relChain M ps x y
  | [], _, _, _, h => h
  | p :: ps, hp, x, y, ⟨z, hxz, hzy⟩ =>
    have hp0 : Rule.subProp (pf p) p ∈ rules := hp p (by simp)
    have hps : ∀ q ∈ ps, Rule.subProp (pf q) q ∈ rules := fun q hq => hp q (by simp [hq])
    ⟨z, hM _ hp0 x z hxz, relChain_sub hM hps hzy⟩

theorem relChain_sup {M : Model} {rules : List Rule} {pf : Nat → Nat}
    (hM : Sat M rules) :
    ∀ {ps : List Nat},
      (∀ p ∈ ps, Rule.subProp p (pf p) ∈ rules) →
      ∀ {x y}, relChain M ps x y → relChain M (ps.map pf) x y
  | [], _, _, _, h => h
  | p :: ps, hp, x, y, ⟨z, hxz, hzy⟩ =>
    have hp0 : Rule.subProp p (pf p) ∈ rules := hp p (by simp)
    have hps : ∀ q ∈ ps, Rule.subProp q (pf q) ∈ rules := fun q hq => hp q (by simp [hq])
    ⟨z, hM _ hp0 x z hxz, relChain_sup hM hps hzy⟩

/-- Sound lower-bound transfer: if every target class/property in `q` is narrower
than (subsumed by) the source concept, every answer to the translated query is a
valid answer to the original query. -/
theorem query_transfer_sub (rules : List Rule) (cf pf : Nat → Nat) :
    ∀ (q : Query),
      (∀ a ∈ q.classes, Rule.sub (cf a) a ∈ rules) →
      (∀ p ∈ q.props, Rule.subProp (pf p) p ∈ rules) →
      ∀ M : Model, Sat M rules → ∀ x, (q.translate cf pf).eval M x → q.eval M x
  | .cls a, hc, _, M, hM, x, hx =>
    hM _ (hc a (by simp [Query.classes])) x hx
  | .and q1 q2, hc, hp, M, hM, x, ⟨h1, h2⟩ =>
    ⟨query_transfer_sub rules cf pf q1
        (fun a ha => hc a (by simp [Query.classes, ha]))
        (fun p hpp => hp p (by simp [Query.props, hpp])) M hM x h1,
     query_transfer_sub rules cf pf q2
        (fun a ha => hc a (by simp [Query.classes, ha]))
        (fun p hpp => hp p (by simp [Query.props, hpp])) M hM x h2⟩
  | .or q1 q2, hc, hp, M, hM, x, hx =>
    hx.elim
      (fun h1 => Or.inl (query_transfer_sub rules cf pf q1
        (fun a ha => hc a (by simp [Query.classes, ha]))
        (fun p hpp => hp p (by simp [Query.props, hpp])) M hM x h1))
      (fun h2 => Or.inr (query_transfer_sub rules cf pf q2
        (fun a ha => hc a (by simp [Query.classes, ha]))
        (fun p hpp => hp p (by simp [Query.props, hpp])) M hM x h2))
  | .rel p q, hc, hp, M, hM, x, ⟨y, hxy, hy⟩ =>
    ⟨y, hM _ (hp p (by simp [Query.props])) x y hxy,
     query_transfer_sub rules cf pf q
        (fun a ha => hc a (by simp [Query.classes, ha]))
        (fun r hr => hp r (by simp [Query.props, hr])) M hM y hy⟩
  | .hop ps q, hc, hp, M, hM, x, ⟨y, hxy, hy⟩ =>
    ⟨y, relChain_sub hM (fun r hr => hp r (by simp [Query.props, hr])) hxy,
     query_transfer_sub rules cf pf q
        (fun a ha => hc a (by simp [Query.classes, ha]))
        (fun r hr => hp r (by simp [Query.props, hr])) M hM y hy⟩
  | .hasAttr p v, _, hp, M, hM, x, hx =>
    hM _ (hp p (by simp [Query.props])) x (M.lit v) hx

/-- Sound upper-bound transfer: if every source class/property in `q` is subsumed
by the target concept (`broader`), every answer to the original query is contained
in the translated query's answers. -/
theorem query_transfer_sup (rules : List Rule) (cf pf : Nat → Nat) :
    ∀ (q : Query),
      (∀ a ∈ q.classes, Rule.sub a (cf a) ∈ rules) →
      (∀ p ∈ q.props, Rule.subProp p (pf p) ∈ rules) →
      ∀ M : Model, Sat M rules → ∀ x, q.eval M x → (q.translate cf pf).eval M x
  | .cls a, hc, _, M, hM, x, hx =>
    hM _ (hc a (by simp [Query.classes])) x hx
  | .and q1 q2, hc, hp, M, hM, x, ⟨h1, h2⟩ =>
    ⟨query_transfer_sup rules cf pf q1
        (fun a ha => hc a (by simp [Query.classes, ha]))
        (fun p hpp => hp p (by simp [Query.props, hpp])) M hM x h1,
     query_transfer_sup rules cf pf q2
        (fun a ha => hc a (by simp [Query.classes, ha]))
        (fun p hpp => hp p (by simp [Query.props, hpp])) M hM x h2⟩
  | .or q1 q2, hc, hp, M, hM, x, hx =>
    hx.elim
      (fun h1 => Or.inl (query_transfer_sup rules cf pf q1
        (fun a ha => hc a (by simp [Query.classes, ha]))
        (fun p hpp => hp p (by simp [Query.props, hpp])) M hM x h1))
      (fun h2 => Or.inr (query_transfer_sup rules cf pf q2
        (fun a ha => hc a (by simp [Query.classes, ha]))
        (fun p hpp => hp p (by simp [Query.props, hpp])) M hM x h2))
  | .rel p q, hc, hp, M, hM, x, ⟨y, hxy, hy⟩ =>
    ⟨y, hM _ (hp p (by simp [Query.props])) x y hxy,
     query_transfer_sup rules cf pf q
        (fun a ha => hc a (by simp [Query.classes, ha]))
        (fun r hr => hp r (by simp [Query.props, hr])) M hM y hy⟩
  | .hop ps q, hc, hp, M, hM, x, ⟨y, hxy, hy⟩ =>
    ⟨y, relChain_sup hM (fun r hr => hp r (by simp [Query.props, hr])) hxy,
     query_transfer_sup rules cf pf q
        (fun a ha => hc a (by simp [Query.classes, ha]))
        (fun r hr => hp r (by simp [Query.props, hr])) M hM y hy⟩
  | .hasAttr p v, _, hp, M, hM, x, hx =>
    hM _ (hp p (by simp [Query.props])) x (M.lit v) hx

/-- Exact query transfer across `same` mappings for all compound, relational,
multi-hop, and attribute queries. -/
theorem query_transfer_exact (rules : List Rule) (cf pf : Nat → Nat) (q : Query)
    (hc : ∀ a ∈ q.classes, Rule.sub a (cf a) ∈ rules ∧ Rule.sub (cf a) a ∈ rules)
    (hp : ∀ p ∈ q.props, Rule.subProp p (pf p) ∈ rules ∧ Rule.subProp (pf p) p ∈ rules) :
    ∀ M : Model, Sat M rules → ∀ x, (q.translate cf pf).eval M x ↔ q.eval M x :=
  fun M hM x =>
    ⟨query_transfer_sub rules cf pf q (fun a ha => (hc a ha).2) (fun p hpp => (hp p hpp).2) M hM x,
     query_transfer_sup rules cf pf q (fun a ha => (hc a ha).1) (fun p hpp => (hp p hpp).1) M hM x⟩

/-- Existential query lower bound: a witness in the translated query implies a witness
in the original query. -/
theorem exists_transfer_sub (rules : List Rule) (cf pf : Nat → Nat) (q : Query)
    (hc : ∀ a ∈ q.classes, Rule.sub (cf a) a ∈ rules)
    (hp : ∀ p ∈ q.props, Rule.subProp (pf p) p ∈ rules) :
    ∀ M : Model, Sat M rules → (q.translate cf pf).evalExists M → q.evalExists M :=
  fun M hM ⟨x, hx⟩ => ⟨x, query_transfer_sub rules cf pf q hc hp M hM x hx⟩

/-- Existential query upper bound: a witness in the original query implies a witness
in the translated query. -/
theorem exists_transfer_sup (rules : List Rule) (cf pf : Nat → Nat) (q : Query)
    (hc : ∀ a ∈ q.classes, Rule.sub a (cf a) ∈ rules)
    (hp : ∀ p ∈ q.props, Rule.subProp p (pf p) ∈ rules) :
    ∀ M : Model, Sat M rules → q.evalExists M → (q.translate cf pf).evalExists M :=
  fun M hM ⟨x, hx⟩ => ⟨x, query_transfer_sup rules cf pf q hc hp M hM x hx⟩

/-- Exact existential query equivalence across `same` mappings. -/
theorem exists_transfer_exact (rules : List Rule) (cf pf : Nat → Nat) (q : Query)
    (hc : ∀ a ∈ q.classes, Rule.sub a (cf a) ∈ rules ∧ Rule.sub (cf a) a ∈ rules)
    (hp : ∀ p ∈ q.props, Rule.subProp p (pf p) ∈ rules ∧ Rule.subProp (pf p) p ∈ rules) :
    ∀ M : Model, Sat M rules → ((q.translate cf pf).evalExists M ↔ q.evalExists M) :=
  fun M hM =>
    ⟨exists_transfer_sub rules cf pf q (fun a ha => (hc a ha).2) (fun p hpp => (hp p hpp).2) M hM,
     exists_transfer_sup rules cf pf q (fun a ha => (hc a ha).1) (fun p hpp => (hp p hpp).1) M hM⟩

/-! ## Finite aggregation bounds (count and non-negative sum) -/

/-- Count bound: if every element matching `p` also matches `q`, then the count of
`p`-answers over any finite universe `U` is at most the count of `q`-answers. -/
theorem count_bounds {α : Type} (U : List α) (p q : α → Bool)
    (h : ∀ x ∈ U, p x = true → q x = true) :
    (U.filter p).length ≤ (U.filter q).length := by
  induction U with
  | nil => simp
  | cons a xs ih =>
    have hxs : ∀ x ∈ xs, p x = true → q x = true := fun x hx => h x (by simp [hx])
    have ih' := ih hxs
    cases hp : p a with
    | false =>
      cases hq : q a with
      | false => simp [hp, hq, ih']
      | true => simp [hp, hq]; omega
    | true =>
      have hq : q a = true := h a (by simp) hp
      simp [hp, hq]
      omega

/-- Exact count equality when predicates agree on the finite universe `U`. -/
theorem count_exact {α : Type} (U : List α) (p q : α → Bool)
    (h : ∀ x ∈ U, p x = true ↔ q x = true) :
    (U.filter p).length = (U.filter q).length :=
  Nat.le_antisymm
    (count_bounds U p q fun x hx hp => (h x hx).mp hp)
    (count_bounds U q p fun x hx hq => (h x hx).mpr hq)

/-- Non-negative sum helper over a list. -/
def sumNat {α : Type} (w : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => w x + sumNat w xs

/-- Sum bound: if `p` implies `q` on `U` and weights are `Nat`, then
`sumNat w (U.filter p) ≤ sumNat w (U.filter q)`. -/
theorem sum_bounds {α : Type} (U : List α) (w : α → Nat) (p q : α → Bool)
    (h : ∀ x ∈ U, p x = true → q x = true) :
    sumNat w (U.filter p) ≤ sumNat w (U.filter q) := by
  induction U with
  | nil => simp [sumNat]
  | cons a xs ih =>
    have hxs : ∀ x ∈ xs, p x = true → q x = true := fun x hx => h x (by simp [hx])
    have ih' := ih hxs
    cases hp : p a with
    | false =>
      cases hq : q a with
      | false => simp [hp, hq, ih']
      | true => simp [hp, hq, sumNat]; omega
    | true =>
      have hq : q a = true := h a (by simp) hp
      simp [hp, hq, sumNat]
      omega

/-- Exact sum equality when predicates agree on `U`. -/
theorem sum_exact {α : Type} (U : List α) (w : α → Nat) (p q : α → Bool)
    (h : ∀ x ∈ U, p x = true ↔ q x = true) :
    sumNat w (U.filter p) = sumNat w (U.filter q) :=
  Nat.le_antisymm
    (sum_bounds U w p q fun x hx hp => (h x hx).mp hp)
    (sum_bounds U w q p fun x hx hq => (h x hx).mpr hq)

/-! ## Coverage classification by mapping direction, key correspondence, and completeness -/

inductive MapDir where
  | exact
  | narrower
  | broader
  | mixed
  | unmapped
  deriving Repr, BEq, DecidableEq, Inhabited

inductive KeyCorr where
  | aligned
  | partial_
  | none_
  deriving Repr, BEq, DecidableEq, Inhabited

inductive Completeness where
  | complete
  | partial_
  | unknown
  deriving Repr, BEq, DecidableEq, Inhabited

inductive QueryCoverage where
  | full
  | partialLower
  | partialUpper
  | withheld
  deriving Repr, BEq, DecidableEq, Inhabited

def QueryCoverage.name : QueryCoverage → String
  | .full => "full"
  | .partialLower => "partial"
  | .partialUpper => "partial"
  | .withheld => "withheld"

def QueryCoverage.boundKind : QueryCoverage → String
  | .full => "exact"
  | .partialLower => "lower_bound"
  | .partialUpper => "upper_bound"
  | .withheld => "none"

/-- Determine the sound coverage guarantee from mapping direction, key correspondence,
and target data completeness. -/
def classifyCoverage (dir : MapDir) (keys : KeyCorr) (comp : Completeness) : QueryCoverage :=
  match keys, comp, dir with
  | .none_, _, _ => .withheld
  | _, .unknown, _ => .withheld
  | _, _, .mixed => .withheld
  | _, _, .unmapped => .withheld
  | .aligned, .complete, .exact => .full
  | .aligned, .complete, .narrower => .partialLower
  | .aligned, .complete, .broader => .partialUpper
  | .aligned, .partial_, .exact => .partialLower
  | .aligned, .partial_, .narrower => .partialLower
  | .aligned, .partial_, .broader => .withheld
  | .partial_, .complete, .exact => .partialLower
  | .partial_, .complete, .narrower => .partialLower
  | .partial_, .complete, .broader => .withheld
  | .partial_, .partial_, .exact => .partialLower
  | .partial_, .partial_, .narrower => .partialLower
  | .partial_, .partial_, .broader => .withheld

/-- Full coverage is only ever claimed when mapping is exact, keys are aligned,
and data is complete. -/
theorem coverage_full_requires_all {d : MapDir} {k : KeyCorr} {c : Completeness}
    (h : classifyCoverage d k c = .full) :
    d = .exact ∧ k = .aligned ∧ c = .complete := by
  cases k <;> cases c <;> cases d <;> simp [classifyCoverage] at h <;> exact ⟨rfl, rfl, rfl⟩

/-- Missing key correspondence always withholds judgment. -/
theorem coverage_withheld_no_keys (d : MapDir) (c : Completeness) :
    classifyCoverage d .none_ c = .withheld := by
  cases c <;> cases d <;> rfl

/-- Unknown data completeness always withholds judgment. -/
theorem coverage_withheld_unknown_completeness (d : MapDir) (k : KeyCorr) :
    classifyCoverage d k .unknown = .withheld := by
  cases k <;> cases d <;> rfl

/-- Guarded coverage classification: requires both verified mappings (`verified = true`)
and scope compatibility or an explicit justified bridge (`scopeAllowed = true`) before
delegating to `classifyCoverage`. -/
def classifyGuardedCoverage (verified : Bool) (scopeAllowed : Bool)
    (dir : MapDir) (keys : KeyCorr) (comp : Completeness) : QueryCoverage :=
  if verified && scopeAllowed then
    classifyCoverage dir keys comp
  else
    .withheld

/-- Full guarded coverage requires verified mappings, allowed scope propagation,
exact mapping direction, aligned keys, and complete data. -/
theorem guarded_coverage_full_requires_all {v s : Bool} {d : MapDir} {k : KeyCorr} {c : Completeness}
    (h : classifyGuardedCoverage v s d k c = .full) :
    v = true ∧ s = true ∧ d = .exact ∧ k = .aligned ∧ c = .complete := by
  cases v with
  | false => simp [classifyGuardedCoverage] at h
  | true =>
    cases s with
    | false => simp [classifyGuardedCoverage] at h
    | true =>
      simp [classifyGuardedCoverage] at h
      have ⟨hd, hk, hc⟩ := coverage_full_requires_all h
      exact ⟨rfl, rfl, hd, hk, hc⟩

/-- Unverified mappings always withhold query coverage. -/
theorem guarded_coverage_withheld_unverified (s : Bool) (d : MapDir) (k : KeyCorr) (c : Completeness) :
    classifyGuardedCoverage false s d k c = .withheld := by
  rfl

/-- Blocked cross-scope propagation always withholds query coverage. -/
theorem guarded_coverage_withheld_scope_blocked (v : Bool) (d : MapDir) (k : KeyCorr) (c : Completeness) :
    classifyGuardedCoverage v false d k c = .withheld := by
  cases v <;> rfl


/-! ## Finite observations

The input is an ontology's finite extension of each class (including inherited
membership), directed edges, and literal facts. It need not satisfy the merged
rules. Paths below are specified from the start, evaluated from the end. -/

abbrev AnswerSet := Std.HashSet String

structure Observations where
  members : Std.HashMap Nat AnswerSet := {}
  edges : Std.HashMap Nat (List (String × String)) := {}
  literals : Std.HashMap (Nat × String) AnswerSet := {}
  deriving Inhabited

namespace Observations

def path (o : Observations) : List Nat → String → String → Prop
  | [], x, y => x = y
  | p :: ps, x, y => ∃ z, (x, z) ∈ o.edges.getD p [] ∧ o.path ps z y

def holds (o : Observations) : Query → String → Prop
  | .cls c, x => x ∈ o.members.getD c {}
  | .and l r, x => o.holds l x ∧ o.holds r x
  | .or l r, x => o.holds l x ∨ o.holds r x
  | .hasAttr p v, x => x ∈ o.literals.getD (p, v) {}
  | .rel p q, x => ∃ y, (x, y) ∈ o.edges.getD p [] ∧ o.holds q y
  | .hop ps q, x => ∃ y, o.path ps x y ∧ o.holds q y

def predecessors (o : Observations) (p : Nat) (ys : AnswerSet) : AnswerSet :=
  .ofList (((o.edges.getD p []).filter fun e => ys.contains e.2).map Prod.fst)

def evaluate (o : Observations) : Query → AnswerSet
  | .cls c => o.members.getD c {}
  | .and l r => o.evaluate l ∩ o.evaluate r
  | .or l r => o.evaluate l ∪ o.evaluate r
  | .hasAttr p v => o.literals.getD (p, v) {}
  | .rel p q => o.predecessors p (o.evaluate q)
  | .hop ps q => ps.foldr o.predecessors (o.evaluate q)

def answers (o : Observations) (q : Query) : List String :=
  (o.evaluate q).toList.mergeSort (· ≤ ·)

private theorem step (o : Observations) (x : String) (p : Nat) (ys : AnswerSet) :
    x ∈ o.predecessors p ys ↔ ∃ y, (x, y) ∈ o.edges.getD p [] ∧ y ∈ ys := by
  simp [predecessors, Std.HashSet.mem_ofList, List.mem_map, Prod.exists,
    Std.HashSet.contains_iff_mem]

private theorem walk (o : Observations) (ps : List Nat) (ys : AnswerSet) (x : String) :
    x ∈ ps.foldr o.predecessors ys ↔ ∃ y, o.path ps x y ∧ y ∈ ys := by
  induction ps generalizing x with
  | nil => simp [path]
  | cons p ps ih =>
    simp only [List.foldr_cons, step, ih, path]
    constructor
    · rintro ⟨z, e, y, h, m⟩
      exact ⟨y, ⟨z, e, h⟩, m⟩
    · rintro ⟨y, ⟨z, e, h⟩, m⟩
      exact ⟨z, e, y, h, m⟩

end Observations

theorem observed_answers_iff (o : Observations) (q : Query) (x : String) :
    x ∈ o.answers q ↔ o.holds q x := by
  rw [Observations.answers, List.mem_mergeSort, Std.HashSet.mem_toList]
  induction q generalizing x <;>
    simp only [Observations.evaluate, Observations.holds, Observations.step, Observations.walk, *]
  · rw [← Std.HashSet.contains_iff_mem, Std.HashSet.mem_inter_iff]
    simp only [Std.HashSet.contains_iff_mem, *]
  · rw [← Std.HashSet.contains_iff_mem, Std.HashSet.mem_union_iff]
    simp only [Std.HashSet.contains_iff_mem, *]


/-- On the very list counted by the command, each witness occurs once.
The existential answer is the nonemptiness of this list. -/
theorem observed_answers_exact (o : Observations) (q : Query) :
    (o.answers q).Nodup ∧ (∀ x, x ∈ o.answers q ↔ o.holds q x) ∧
    ((o.answers q).isEmpty = false ↔ ∃ x, o.holds q x) := by
  refine ⟨?_, observed_answers_iff o q, ?_⟩
  · apply (List.mergeSort_perm _ _).nodup_iff.mpr
    exact Std.HashSet.distinct_toList.imp fun h => by simpa using h
  · simp only [← observed_answers_iff]
    cases o.answers q <;> simp

end MetaOntology
