import MetaOntology.Logic.Soundness
import MetaOntology.Logic.ProofSoundness

/-!
# The eight theorems of requirement 2

1. `proved_sound`        proof side soundness
2. `refuted_sound`       refutation side soundness
3. `core_decided`        core rules are always decided
4. `preserve_comp`       rule preservation of `same` mappings composes
5. `verified_symmetry`   a verified mapping followed by a symmetry is verified
6. `no_way_back`         a layer that merges two concepts cannot be undone
7. `question_transfer`   questions moved along `same` keep their answers,
                          along `narrower` their answers shrink
8. `witness_consistent`  a set of cases meeting every rule shows consistency
9. `chain_sound`         the property chain step of the judge is sound
10. `fresh_class_conservative`  naming an unnamed class expression with a new
                          class, tied to it both ways, changes no claim without it

`scripts/audit.sh` prints the axioms each one uses.
-/

namespace MetaOntology

/-! ## 1. Proof side -/

/-- If `judgeWith d` says `proved`, the claim holds in every model of the rules. -/
theorem proved_sound_with {d : Nat} {rules : List Rule} {c : Claim}
    (h : judgeWith d rules c = .proved) : Entails rules c := by
  unfold judgeWith at h
  split at h
  · rename_i hd; exact derivesWith_sound hd
  · split at h
    · simp [tryModel] at h; split at h <;> cases h
    · simp [tryModel] at h; split at h <;> cases h

/-- Boolean form of `proved_sound_with`, convenient for `decide +kernel`. -/
theorem proved_sound_with' {d : Nat} {rules : List Rule} {c : Claim}
    (h : (judgeWith d rules c).isProved = true) : Entails rules c := by
  apply proved_sound_with (d := d)
  cases hj : judgeWith d rules c <;> simp_all [Verdict.isProved]

/-- If the judge says `proved`, the claim holds in every model of the rules. -/
theorem proved_sound {rules : List Rule} {c : Claim} (h : judge rules c = .proved) :
    Entails rules c :=
  proved_sound_with (d := witnessDepth) h

/-- Boolean form, convenient for `decide +kernel`. -/
theorem proved_sound' {rules : List Rule} {c : Claim} (h : (judge rules c).isProved = true) :
    Entails rules c :=
  proved_sound_with' (d := witnessDepth) h

/-! ## 2. Refutation side -/

/-- If `judgeWith d` refutes with a model, that model meets every rule and breaks
the claim. -/
theorem refuted_sound_with {d : Nat} {rules : List Rule} {c : Claim} {m : FinModel}
    (h : judgeWith d rules c = .refuted m) : Sat m.toModel rules ∧ ¬ c.holds m.toModel := by
  unfold judgeWith at h
  split at h
  · cases h
  · split at h
    · exact tryModel_refuted h
    · exact tryModel_refuted h

/-- If the judge refutes with a model, that model meets every rule and breaks
the claim. -/
theorem refuted_sound {rules : List Rule} {c : Claim} {m : FinModel}
    (h : judge rules c = .refuted m) : Sat m.toModel rules ∧ ¬ c.holds m.toModel :=
  refuted_sound_with (d := witnessDepth) h

/-- Model-checking form of `refuted_sound`, convenient for `decide +kernel` when
the finite countermodel `m` is given explicitly. -/
theorem refuted_sound' {rules : List Rule} {c : Claim} {m : FinModel}
    (h : (m.checkAll rules && m.violates c) = true) :
    Sat m.toModel rules ∧ ¬ c.holds m.toModel := by
  simp only [Bool.and_eq_true] at h
  exact ⟨checkAll_sound h.1, violates_sound h.2⟩

/-! ## Rules about a property -/

/-- When the judge proves a property rule, it holds in every model of the rules;
written as a rule of an ontology (`PropRule.rule?`), the rules entail it. -/
theorem prop_proved_sound {d : Nat} {rules : List Rule} {r : PropRule}
    (h : judgeWith d rules (.prop r) = .proved) :
    (∀ M : Model, Sat M rules → r.holds M) ∧ ∀ q, r.rule? = some q → EntailsRule rules q :=
  have hr : ∀ M : Model, Sat M rules → r.holds M := proved_sound_with h
  ⟨hr, fun _ hq M hM => (PropRule.rule?_holds hq).mpr (hr M hM)⟩

/-- When the judge refutes a property rule with a finite model, that model meets
every rule and breaks the property rule, so the rules do not entail it. -/
theorem prop_refuted_sound {d : Nat} {rules : List Rule} {r : PropRule} {m : FinModel}
    (h : judgeWith d rules (.prop r) = .refuted m) :
    (Sat m.toModel rules ∧ ¬ r.holds m.toModel) ∧ ∀ q, r.rule? = some q → ¬ EntailsRule rules q :=
  have hr : Sat m.toModel rules ∧ ¬ r.holds m.toModel := refuted_sound_with h
  ⟨hr, fun _ hq he => hr.2 ((PropRule.rule?_holds hq).mp (he _ hr.1))⟩

/-! ## 3. Decidedness on core rules -/

theorem reach_nil (E : List (Nat × Nat)) : reach E [] = [] := by
  have hf : List.filter (fun e : Nat × Nat => decide (e.1 ∈ ([] : List Nat)) &&
      !decide (e.2 ∈ ([] : List Nat))) E = [] := by
    rw [List.filter_eq_nil_iff]; intro e _; simp
  have hs : step E [] = [] := by simp only [step, hf]; rfl
  simp [reach, dedup, reachF, hs]

theorem clashC_core_nil {rules : List Rule} (hcore : ∀ r ∈ rules, r.isCore = true) :
    clashC rules [] = false := by
  simp only [clashC, List.any_eq_false]
  intro r hr
  have := hcore r hr
  cases r <;> simp_all [Rule.isCore]

/-- On rules that use only subclass, disjointness, subproperty, domain and range,
every claim about classes is either proved or refuted; `unknown` never comes out. -/
theorem core_decided {rules : List Rule} (hcore : ∀ r ∈ rules, r.isCore = true) (c : Claim)
    (hcls : c.isClass = true) :
    (judge rules c).isProved = true ∨ (judge rules c).isRefuted = true := by
  unfold judge judgeWith
  split
  · left; rfl
  · rename_i hd
    have hall : rules.all Rule.isCore = true := List.all_eq_true.mpr hcore
    simp only [hall, hcls, Bool.and_self, ite_true]
    right
    simp only [Bool.not_eq_true] at hd
    simp only [derivesWith, Bool.or_eq_false_iff, closureWith_core hcore, clashWWith_core hcore] at hd
    obtain ⟨_, hd⟩ := hd
    have hclash : clashC rules (reach (ruleEdges rules) c.seeds) = false := by
      cases c with
      | sub a b =>
        simp only [Bool.or_eq_false_iff] at hd; exact hd.2
      | disj a b => exact hd
      | empty a => exact hd
      | incons => simp only [Claim.seeds, reach_nil]; exact clashC_core_nil hcore
      | prop r => cases hcls
    have hnot : ∀ a b, c = Claim.sub a b → 3 * b ∉ reach (ruleEdges rules) [3 * a] := by
      intro a b hc; subst hc
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hd; exact hd.1
    have hchk := coreModel_check hcore hclash
    have hvio := coreModel_violates hcls hnot
    simp [tryModel, hchk, hvio, Verdict.isRefuted]

/-! ## Renaming: how mappings move rules -/

/-- Send every class and property id through `f`; individuals stay. -/
def Rule.rename (f : Nat → Nat) : Rule → Rule
  | .sub a b => .sub (f a) (f b)
  | .disj a b => .disj (f a) (f b)
  | .subProp p q => .subProp (f p) (f q)
  | .dom p a => .dom (f p) (f a)
  | .rng p a => .rng (f p) (f a)
  | .domAny p as => .domAny (f p) (as.map f)
  | .rngAny p as => .rngAny (f p) (as.map f)
  | .minCard a p n => .minCard (f a) (f p) n
  | .maxCard a p n => .maxCard (f a) (f p) n
  | .enum p vals => .enum (f p) vals
  | .key a p => .key (f a) (f p)
  | .irrefl p => .irrefl (f p)
  | .defn a b p v => .defn (f a) (f b) (f p) v
  | .unit p u => .unit (f p) u
  | .sameUnit p q => .sameUnit (f p) (f q)
  | .overlap a b => .overlap (f a) (f b)
  | .isA i a => .isA i (f a)
  | .notA i a => .notA i (f a)
  | .edge p i j => .edge (f p) i j
  | .attr p i v => .attr (f p) i v
  | .someVal a p d => .someVal (f a) (f p) (f d)
  | .allVal a p d => .allVal (f a) (f p) (f d)
  | .inter a bs => .inter (f a) (bs.map f)
  | .hasVal a p i => .hasVal (f a) (f p) i
  | .hasLit a p v => .hasLit (f a) (f p) v
  | .union a bs => .union (f a) (bs.map f)
  | .comp a b => .comp (f a) (f b)
  | .inv p q => .inv (f p) (f q)
  | .trans p => .trans (f p)
  | .symm p => .symm (f p)
  | .someValRev a p d => .someValRev (f a) (f p) (f d)
  | .allValRev a p d => .allValRev (f a) (f p) (f d)
  | .hasValRev a p i => .hasValRev (f a) (f p) i
  | .hasLitRev a p v => .hasLitRev (f a) (f p) v
  | .minCardRev a p n => .minCardRev (f a) (f p) n
  | .func p => .func (f p)
  | .maxCardRev a p n => .maxCardRev (f a) (f p) n
  | .oneOf a is => .oneOf (f a) is
  | .diffInd i j => .diffInd i j
  | .chain p q r => .chain (f p) (f q) (f r)
  | .disjProp p q => .disjProp (f p) (f q)
  | .self a p => .self (f a) (f p)
  | .selfRev a p => .selfRev (f a) (f p)
  | .refl p => .refl (f p)

/-- Read a model through `f`: concept `a` means what `f a` means. -/
def Model.pull (M : Model) (f : Nat → Nat) : Model :=
  { M with cls := fun a => M.cls (f a), rel := fun p => M.rel (f p),
           unitOf := fun p => M.unitOf (f p) }

/-- Satisfaction does not depend on the names: the satisfaction condition. -/
theorem holds_rename (M : Model) (f : Nat → Nat) (r : Rule) :
    (r.rename f).holds M ↔ r.holds (M.pull f) := by
  cases r with
  | domAny p as =>
    simp only [Rule.rename, Rule.holds, Model.pull, List.mem_map]
    constructor
    · intro h x y hxy
      obtain ⟨_, ⟨a, ha, rfl⟩, hc⟩ := h x y hxy
      exact ⟨a, ha, hc⟩
    · intro h x y hxy
      obtain ⟨a, ha, hc⟩ := h x y hxy
      exact ⟨f a, ⟨a, ha, rfl⟩, hc⟩
  | rngAny p as =>
    simp only [Rule.rename, Rule.holds, Model.pull, List.mem_map]
    constructor
    · intro h x y hxy
      obtain ⟨_, ⟨a, ha, rfl⟩, hc⟩ := h x y hxy
      exact ⟨a, ha, hc⟩
    · intro h x y hxy
      obtain ⟨a, ha, hc⟩ := h x y hxy
      exact ⟨f a, ⟨a, ha, rfl⟩, hc⟩
  | inter a bs =>
    simp only [Rule.rename, Rule.holds, Model.pull, List.mem_map, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
  | union a bs =>
    simp only [Rule.rename, Rule.holds, Model.pull, List.mem_map]
    constructor
    · intro h x hx
      obtain ⟨_, ⟨b, hb, rfl⟩, hc⟩ := h x hx
      exact ⟨b, hb, hc⟩
    · intro h x hx
      obtain ⟨b, hb, hc⟩ := h x hx
      exact ⟨f b, ⟨b, hb, rfl⟩, hc⟩
  | _ => exact Iff.rfl

theorem rename_comp (σ τ : Nat → Nat) (r : Rule) :
    (r.rename σ).rename τ = r.rename (τ ∘ σ) := by
  cases r <;> simp [Rule.rename, List.map_map]

/-- `σ` sends every rule of `L` to a rule that follows from `O`: the rules of
the shared concepts, moved into `O`'s words, follow from `O`'s rules. -/
def Preserves (σ : Nat → Nat) (L O : List Rule) : Prop :=
  ∀ r ∈ L, EntailsRule O (r.rename σ)

/-! ## 4. Composition -/

/-- Rule preservation survives composing `same` mappings. -/
theorem preserve_comp {σ τ : Nat → Nat} {L M O : List Rule}
    (hσ : Preserves σ L M) (hτ : Preserves τ M O) : Preserves (τ ∘ σ) L O := by
  intro r hr I hI
  have hpull : Sat (I.pull τ) M := fun r' hr' => (holds_rename I τ r').mp (hτ r' hr' I hI)
  have h := hσ r hr (I.pull τ) hpull
  rw [← rename_comp]
  exact (holds_rename I τ _).mpr h

/-! ## 5. Symmetry -/

/-- `π` is a symmetry of `O`: renaming by `π` keeps every rule of `O`. -/
def IsSymmetry (π : Nat → Nat) (O : List Rule) : Prop := Preserves π O O

/-- A verified mapping followed by a symmetry of the target is still verified,
which is why symmetric candidates can only be told apart by evidence. -/
theorem verified_symmetry {σ π : Nat → Nat} {L O : List Rule}
    (hσ : Preserves σ L O) (hπ : IsSymmetry π O) : Preserves (π ∘ σ) L O :=
  preserve_comp hσ hπ

/-! ## 6. No way back -/

/-- Once a layer sends two different concepts to one, no mapping back tells
them apart, and every model reads them alike. -/
theorem no_way_back {f : Nat → Nat} {a b : Nat} (hab : a ≠ b) (h : f a = f b) :
    (¬ ∃ g : Nat → Nat, g (f a) = a ∧ g (f b) = b) ∧
      ∀ M : Model, (M.pull f).cls a = (M.pull f).cls b := by
  constructor
  · rintro ⟨g, ha, hb⟩
    exact hab (ha.symm.trans (h ▸ hb))
  · intro M; simp [Model.pull, h]

/-! ## 7. Moving questions -/

/-- The things that answer a question: a list of concepts, all required. -/
def answer (M : Model) (q : List Nat) (x : M.E) : Prop := ∀ a ∈ q, M.cls a x

/-- A question moved along `same` mappings has the same answer; moved along
`narrower` mappings its answer lies inside the original answer. -/
theorem question_transfer (rules : List Rule) (f : Nat → Nat) (q : List Nat) :
    ((∀ a ∈ q, Rule.sub a (f a) ∈ rules ∧ Rule.sub (f a) a ∈ rules) →
      ∀ M : Model, Sat M rules → ∀ x, answer M (q.map f) x ↔ answer M q x) ∧
    ((∀ a ∈ q, Rule.sub (f a) a ∈ rules) →
      ∀ M : Model, Sat M rules → ∀ x, answer M (q.map f) x → answer M q x) := by
  constructor
  · intro hq M hM x
    simp only [answer, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    constructor
    · intro h a ha; exact hM _ (hq a ha).2 x (h a ha)
    · intro h a ha; exact hM _ (hq a ha).1 x (h a ha)
  · intro hq M hM x
    simp only [answer, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    intro h a ha; exact hM _ (hq a ha) x (h a ha)

/-! ## 8. Consistency witness -/

/-- A finite set of cases that meets every rule shows the rules have a model, so
they do not prove a contradiction. -/
theorem witness_consistent {rules : List Rule} {m : FinModel} (h : m.checkAll rules = true) :
    Consistent rules ∧ ¬ Entails rules .incons :=
  ⟨⟨m.toModel, checkAll_sound h⟩, fun hc => hc m.toModel (checkAll_sound h)⟩

/-! ## 9. Property chains -/

/-- The property chain step of the judge (`revStepBase`, case `chain`) is sound:
when a thing in `c` must have a `p'` value in `d` (`someVal c p' d`), `p'` lies
below `p`, and every such value has a `q` value by the closure, the thing has an
`r` value for the chain `p ∘ q ⊑ r`. And every verdict `proved` of the judge on
rules with chains holds in every model of them. -/
theorem chain_sound {rules : List Rule} {p q r c p' d : Nat}
    (hch : Rule.chain p q r ∈ rules) (hsv : Rule.someVal c p' d ∈ rules)
    (hp : p ∈ propUp rules p')
    (hq : 3 * q + 1 ∈ closure rules (valSeeds rules [3 * c] p' [d])) :
    (∀ M : Model, Sat M rules → ∀ x, M.cls c x → ∃ z, M.rel r x z) ∧
    (∀ cl : Claim, judge rules cl = .proved → Entails rules cl) := by
  refine ⟨?_, fun cl h => proved_sound_with h⟩
  intro M hM x hx
  obtain ⟨y, hxy, hdy⟩ := hM _ hsv x hx
  have hT : ∀ s ∈ [3 * c], atomHolds M x s := by
    intro s hs; simp at hs; subst hs; exact atom_C.mpr hx
  have hseeds := valSeeds_holds hM x y [3 * c] hT p' [d] hxy (by simpa using hdy)
  obtain ⟨z, hyz⟩ := atom_H.mp (closure_holds hM y _ hseeds _ hq)
  exact ⟨z, hM _ hch x y z (propUp_sound hM p' p hp x y hxy) hyz⟩

/-! ## 10. New internal names are conservative -/

/-- Class and property ids a claim names. -/
def Claim.terms : Claim → List Nat
  | .sub a b | .disj a b => [a, b]
  | .empty a => [a]
  | .incons => []
  | .prop r => match r with
    | .dom p a | .rng p a => [p, a]
    | .subProp p q | .disjProp p q => [p, q]
    | .func p | .invFunc p | .symm p | .trans p | .irrefl p | .unusable p => [p]

/-- The model with class `a` read as the set `P`; everything else unchanged. -/
def Model.setCls (M : Model) (a : Nat) (P : M.E → Prop) : Model :=
  { M with cls := fun b x => if b = a then P x else M.cls b x }

private theorem setCls_ne {M : Model} {a b : Nat} {P : M.E → Prop} (h : b ≠ a) (x : M.E) :
    (M.setCls a P).cls b x ↔ M.cls b x := by
  simp [Model.setCls, h]

private theorem setCls_list {M : Model} {a : Nat} {P : M.E → Prop} {bs : List Nat}
    (h : a ∉ bs) (x : M.E) : ∀ b ∈ bs, ((M.setCls a P).cls b x ↔ M.cls b x) := by
  intro b hb
  exact setCls_ne (fun hba => by subst hba; exact h hb) x

/-- A rule that does not name `a` holds in the model with `a` read anew exactly
when it holds in the original model. -/
theorem holds_setCls {M : Model} {a : Nat} {P : M.E → Prop} {r : Rule} (ha : a ∉ r.terms) :
    r.holds (M.setCls a P) ↔ r.holds M := by
  have ne : ∀ {b}, b ∈ r.terms → b ≠ a := fun hb hba => by subst hba; exact ha hb
  cases r with
  | domAny p as =>
    have hl := setCls_list (P := P) (M := M) (fun h' => ha (List.mem_cons_of_mem _ h'))
    simp only [Rule.holds]
    constructor
    · intro h x y hxy
      obtain ⟨b, hb, hc⟩ := h x y hxy
      exact ⟨b, hb, (hl x b hb).mp hc⟩
    · intro h x y hxy
      obtain ⟨b, hb, hc⟩ := h x y hxy
      exact ⟨b, hb, (hl x b hb).mpr hc⟩
  | rngAny p as =>
    have hl := setCls_list (P := P) (M := M) (fun h' => ha (List.mem_cons_of_mem _ h'))
    simp only [Rule.holds]
    constructor
    · intro h x y hxy
      obtain ⟨b, hb, hc⟩ := h x y hxy
      exact ⟨b, hb, (hl y b hb).mp hc⟩
    · intro h x y hxy
      obtain ⟨b, hb, hc⟩ := h x y hxy
      exact ⟨b, hb, (hl y b hb).mpr hc⟩
  | union c bs =>
    have hc0 := setCls_ne (P := P) (M := M) (ne (b := c) (by simp [Rule.terms]))
    have hl := setCls_list (P := P) (M := M) (fun h' => ha (List.mem_cons_of_mem _ h'))
    simp only [Rule.holds]
    constructor
    · intro h x hx
      obtain ⟨b, hb, hb'⟩ := h x ((hc0 x).mpr hx)
      exact ⟨b, hb, (hl x b hb).mp hb'⟩
    · intro h x hx
      obtain ⟨b, hb, hb'⟩ := h x ((hc0 x).mp hx)
      exact ⟨b, hb, (hl x b hb).mpr hb'⟩
  | inter c bs =>
    have hc0 := setCls_ne (P := P) (M := M) (ne (b := c) (by simp [Rule.terms]))
    have hl := setCls_list (P := P) (M := M) (fun h' => ha (List.mem_cons_of_mem _ h'))
    simp only [Rule.holds]
    constructor
    · intro h x hall
      exact (hc0 x).mp (h x fun b hb => (hl x b hb).mpr (hall b hb))
    · intro h x hall
      exact (hc0 x).mpr (h x fun b hb => (hl x b hb).mp (hall b hb))
  | _ =>
    simp only [Rule.terms, List.mem_cons, List.not_mem_nil, or_false, not_or] at ha
    simp only [Rule.holds, Model.setCls]
    try simp_all [eq_comm]
    try exact Iff.rfl

/-- A claim that does not name `a` has the same truth in both models. -/
theorem claim_setCls {M : Model} {a : Nat} {P : M.E → Prop} {c : Claim} (ha : a ∉ c.terms) :
    c.holds (M.setCls a P) ↔ c.holds M := by
  cases c with
  | prop r => cases r <;> simp_all [Claim.terms, Claim.holds, PropRule.holds, Model.setCls, eq_comm]
  | _ => simp_all [Claim.terms, Claim.holds, Model.setCls, eq_comm]

/-- Naming an unnamed class expression with a class `a` that no rule names yet,
tied to it both ways by the rules `defs`, is conservative: when every model of
the rules, with `a` read as the expression's extension `ext M`, meets `defs`,
then a claim that does not name `a` follows from `defs ++ rules` exactly when it
follows from `rules`. -/
theorem fresh_class_conservative {rules defs : List Rule} {a : Nat} {c : Claim}
    (hfresh : ∀ r ∈ rules, a ∉ r.terms) (hc : a ∉ c.terms)
    (ext : (M : Model) → M.E → Prop)
    (hdefs : ∀ M : Model, Sat M rules → Sat (M.setCls a (ext M)) defs) :
    Entails (defs ++ rules) c ↔ Entails rules c := by
  constructor
  · intro h M hM
    have hM' : Sat (M.setCls a (ext M)) (defs ++ rules) := by
      intro r hr
      rcases List.mem_append.mp hr with hr | hr
      · exact hdefs M hM r hr
      · exact (holds_setCls (hfresh r hr)).mpr (hM r hr)
    exact (claim_setCls hc).mp (h _ hM')
  · intro h M hM
    exact h M (fun r hr => hM r (List.mem_append_right _ hr))

/-- The reader's `hasVal` + `hasValRev` pair meets the condition of
`fresh_class_conservative`: a new class `a` read as "has `i` as a `p` value". -/
theorem fresh_hasVal_conservative {rules : List Rule} {a p i : Nat} {c : Claim}
    (hfresh : ∀ r ∈ rules, a ∉ r.terms) (hc : a ∉ c.terms) :
    Entails ([.hasVal a p i, .hasValRev a p i] ++ rules) c ↔ Entails rules c :=
  fresh_class_conservative hfresh hc (fun M x => M.rel p x (M.ind i)) fun M _ r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> intro x <;> simp [Model.setCls]

/-- The same for `someVal` + `someValRev` with a filler class `d` other than `a`:
a new class `a` read as "has a `p` value in `d`". -/
theorem fresh_someVal_conservative {rules : List Rule} {a p d : Nat} {c : Claim} (hd : d ≠ a)
    (hfresh : ∀ r ∈ rules, a ∉ r.terms) (hc : a ∉ c.terms) :
    Entails ([.someVal a p d, .someValRev a p d] ++ rules) c ↔ Entails rules c :=
  fresh_class_conservative hfresh hc (fun M x => ∃ y, M.rel p x y ∧ M.cls d y) fun M _ r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> intro x <;> simp [Model.setCls, hd]

/-! ## Certificate entries -/

/-- How `cert-verify` accepts one proof entry.
A `Proof` tree is checked by `checkProof`. An entry the judge proved without a
tree is checked by `judgeWith` at the depth recorded when the entry was built. -/
def acceptCertEntry (rules : List Rule) (c : Claim) (pf? : Option Proof) (depth : Nat) : Bool :=
  match pf? with
  | some pf => checkProof rules c pf
  | none => (judgeWith depth rules c).isProved

/-- Adding rules cannot make a proved claim false. -/
theorem entails_of_rules_subset {rs qs : List Rule} {c : Claim}
    (hsub : ∀ r, r ∈ rs → r ∈ qs) (h : Entails rs c) : Entails qs c := by
  intro M hM
  exact h M (fun r hr => hM r (hsub r hr))

/-- A proof entry the checker accepts, whose rules all belong to the allowed
list (ontology, layer, decision, and mapping rules; an entry-local assumption
is not in that list), holds in every model of the allowed rules. -/
theorem cert_entry_sound {allowed rules : List Rule} {c : Claim} {pf? : Option Proof} {depth : Nat}
    (hsub : ∀ r, r ∈ rules → r ∈ allowed)
    (h : acceptCertEntry rules c pf? depth = true) : Entails allowed c := by
  apply entails_of_rules_subset hsub
  cases pf? with
  | some pf =>
    exact checkProof_sound (by simpa [acceptCertEntry] using h)
  | none =>
    exact proved_sound_with' (by simpa [acceptCertEntry] using h)

end MetaOntology
