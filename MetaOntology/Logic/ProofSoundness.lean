import MetaOntology.Logic.Proof

/-!
# Soundness of the proof certificate checker

Proves `checkProof_sound : checkProof rules c pf = true → Entails rules c`
using only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace MetaOntology

/-! ## Semantics of facts and boundedness -/

/-- Truth of a `Fact` in model `M` under node assignment `env`. -/
def Fact.holds (M : Model) (env : Nat → M.E) : Fact → Prop
  | .cls u a => M.cls a (env u)
  | .negCls u a => ¬ M.cls a (env u)
  | .rel p u v => M.rel p (env u) (env v)
  | .hasOut p u => ∃ y, M.rel p (env u) y
  | .hasIn p u => ∃ y, M.rel p y (env u)
  | .litRel p u s => M.rel p (env u) (M.lit s)
  | .eqInd u i => env u = M.ind i
  | .eq u v => env u = env v
  | .neq u v => env u ≠ env v
  | .negRel p u v => ¬ M.rel p (env u) (env v)

/-- All node ids referenced by a `Fact` are strictly below `n`. -/
def Fact.bounded (n : Nat) : Fact → Prop
  | .cls u _ | .negCls u _ | .hasOut _ u | .hasIn _ u | .litRel _ u _ | .eqInd u _ => u < n
  | .rel _ u v | .eq u v | .neq u v | .negRel _ u v => u < n ∧ v < n

/-- Updating `env` at a fresh node `n` preserves every `n`-bounded fact. -/
theorem Fact.holds_update_fresh {M : Model} {env : Nat → M.E} {n : Nat} {y : M.E} {f : Fact}
    (hb : f.bounded n) (hf : f.holds M env) :
    f.holds M (fun k => if k = n then y else env k) := by
  cases f with
  | cls u a | negCls u a | hasOut p u | hasIn p u | litRel p u s | eqInd u i =>
    have hne : u ≠ n := Nat.ne_of_lt hb
    simpa [Fact.holds, hne] using hf
  | rel p u v | eq u v | neq u v | negRel p u v =>
    have hu : u ≠ n := Nat.ne_of_lt hb.1
    have hv : v ≠ n := Nat.ne_of_lt hb.2
    simpa [Fact.holds, hu, hv] using hf

theorem Fact.bounded_mono {n m : Nat} {f : Fact} (h : n ≤ m) (hb : f.bounded n) : f.bounded m := by
  cases f <;> simp only [Fact.bounded] at hb ⊢
  all_goals first | exact Nat.lt_of_lt_of_le hb h | exact ⟨Nat.lt_of_lt_of_le hb.1 h, Nat.lt_of_lt_of_le hb.2 h⟩

/-! ## Helper lemmas for chains and lists -/

private theorem hasRule_sound {rules : List Rule} {r : Rule} (h : hasRule rules r = true) :
    r ∈ rules := by
  simpa [hasRule] using h

private theorem hasFact_sound {facts : List Fact} {f : Fact} (h : hasFact facts f = true) :
    f ∈ facts := by
  simpa [hasFact] using h

/-- Meaning of a directed property `(p, rev)` in `M`. -/
def relDir (M : Model) (p : Nat) (rev : Bool) (x y : M.E) : Prop :=
  if rev then M.rel p y x else M.rel p x y

theorem checkPropChain_sound {M : Model} {rules : List Rule} (hM : Sat M rules) :
    ∀ (p : Nat) (dir : Bool) (q : Nat) (endDir : Bool) (steps : List PropStep),
      checkPropChain rules p dir q endDir steps = true →
      ∀ x y, relDir M p dir x y → relDir M q endDir x y
  | p, dir, q, endDir, [], h => by
    simp only [checkPropChain, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨rfl, rfl⟩
    intro _ _ hxy; exact hxy
  | p, dir, q, endDir, st :: rest, h => by
    cases st with
    | subProp p' q' rev =>
      simp only [checkPropChain, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨⟨rfl, rfl⟩, hr⟩, hrest⟩
      have hrule := hM _ (hasRule_sound hr)
      intro x y hxy
      apply checkPropChain_sound hM q' dir q endDir rest hrest x y
      cases dir <;> simp only [relDir, Bool.false_eq_true, ↓reduceIte] at hxy ⊢
      · exact hrule x y hxy
      · exact hrule y x hxy
    | invL p' q' rev =>
      simp only [checkPropChain, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨⟨rfl, rfl⟩, hr⟩, hrest⟩
      have hrule := hM _ (hasRule_sound hr)
      intro x y hxy
      apply checkPropChain_sound hM q' (!dir) q endDir rest hrest x y
      cases dir <;> simp only [relDir, Bool.false_eq_true, Bool.not_false, Bool.not_true, ↓reduceIte] at hxy ⊢
      · exact (hrule x y).mp hxy
      · exact (hrule y x).mp hxy
    | invR p' q' rev =>
      simp only [checkPropChain, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨⟨rfl, rfl⟩, hr⟩, hrest⟩
      have hrule := hM _ (hasRule_sound hr)
      intro x y hxy
      apply checkPropChain_sound hM p' (!dir) q endDir rest hrest x y
      cases dir <;> simp only [relDir, Bool.false_eq_true, Bool.not_false, Bool.not_true, ↓reduceIte] at hxy ⊢
      · exact (hrule y x).mpr hxy
      · exact (hrule x y).mpr hxy
    | symm p' rev =>
      simp only [checkPropChain, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨⟨rfl, rfl⟩, hr⟩, hrest⟩
      have hrule := hM _ (hasRule_sound hr)
      intro x y hxy
      apply checkPropChain_sound hM p (!dir) q endDir rest hrest x y
      cases dir <;> simp only [relDir, Bool.false_eq_true, Bool.not_false, Bool.not_true, ↓reduceIte] at hxy ⊢
      · exact hrule x y hxy
      · exact hrule y x hxy

theorem checkPropUp_sound {M : Model} {rules : List Rule} (hM : Sat M rules)
    {p q : Nat} {steps : List PropStep} (h : checkPropUp rules p q steps = true) :
    ∀ x y, M.rel p x y → M.rel q x y := by
  intro x y hxy
  have := checkPropChain_sound hM p false q false steps h x y
  simpa [relDir] using this hxy

theorem checkUnitChain_sound {M : Model} {rules : List Rule} (hM : Sat M rules) :
    ∀ (p q : Nat) (steps : List UnitStep),
      checkUnitChain rules p q steps = true → M.unitOf p = M.unitOf q
  | p, q, [], h => by
    simp only [checkUnitChain, decide_eq_true_eq] at h; rw [h]
  | p, q, st :: rest, h => by
    simp only [checkUnitChain] at h
    split at h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨rfl, hr⟩, hrest⟩
      have hrule : M.unitOf st.p = M.unitOf st.q := hM _ (hasRule_sound hr)
      exact hrule.symm.trans (checkUnitChain_sound hM st.p q rest hrest)
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨rfl, hr⟩, hrest⟩
      have hrule : M.unitOf st.p = M.unitOf st.q := hM _ (hasRule_sound hr)
      exact hrule.trans (checkUnitChain_sound hM st.q q rest hrest)

theorem checkPairwiseNeq_nodup {M : Model} {env : Nat → M.E} {facts : List Fact}
    (hF : ∀ f ∈ facts, f.holds M env) :
    ∀ (vs : List Nat), checkPairwiseNeq facts vs = true → (vs.map env).Nodup
  | [], _ => by simp
  | v :: rest, h => by
    simp only [checkPairwiseNeq, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at h
    rw [List.map_cons, List.nodup_cons]
    constructor
    · intro hmem
      obtain ⟨w, hw, heq⟩ := List.mem_map.mp hmem
      rcases h.1 w hw with h1 | h2
      · exact (hF _ (hasFact_sound h1)) heq.symm
      · exact (hF _ (hasFact_sound h2)) heq
    · exact checkPairwiseNeq_nodup hF rest h.2

/-! ## Step soundness -/

/-- Every valid `Step` produces a `Fact` that both holds in `(M, env)` and is
`nextNode`-bounded. -/
theorem checkStep_sound {M : Model} {rules : List Rule} {env : Nat → M.E}
    {nextNode : Nat} {facts : List Fact}
    (hM : Sat M rules)
    (hB : ∀ f ∈ facts, f.bounded nextNode)
    (hF : ∀ f ∈ facts, f.holds M env)
    {st : Step} {out : Fact}
    (h : checkStep rules nextNode facts st = some out) :
    out.holds M env ∧ out.bounded nextNode := by
  cases st with
  | sub u a b =>
    simp only [checkStep, Bool.and_eq_true] at h
    split at h
    · rename_i hc; cases h; dsimp only [Fact.holds, Fact.bounded]
      have hf := hasFact_sound hc.2
      exact ⟨hM _ (hasRule_sound hc.1) (env u) (hF _ hf), hB _ hf⟩
    · cases h
  | subPropRel p q u v =>
    simp only [checkStep, Bool.and_eq_true] at h
    split at h
    · rename_i hc; cases h; dsimp only [Fact.holds, Fact.bounded]
      have hf := hasFact_sound hc.2
      exact ⟨hM _ (hasRule_sound hc.1) (env u) (env v) (hF _ hf), hB _ hf⟩
    · cases h
  | subPropOut p q u =>
    simp only [checkStep, Bool.and_eq_true] at h
    split at h
    · rename_i hc; cases h; dsimp only [Fact.holds, Fact.bounded]
      have hf := hasFact_sound hc.2
      obtain ⟨y, hy⟩ := hF _ hf
      exact ⟨⟨y, hM _ (hasRule_sound hc.1) (env u) y hy⟩, hB _ hf⟩
    · cases h
  | subPropIn p q u =>
    simp only [checkStep, Bool.and_eq_true] at h
    split at h
    · rename_i hc; cases h; dsimp only [Fact.holds, Fact.bounded]
      have hf := hasFact_sound hc.2
      obtain ⟨y, hy⟩ := hF _ hf
      exact ⟨⟨y, hM _ (hasRule_sound hc.1) y (env u) hy⟩, hB _ hf⟩
    · cases h
  | subPropLit p q u s =>
    simp only [checkStep, Bool.and_eq_true] at h
    split at h
    · rename_i hc; cases h; dsimp only [Fact.holds, Fact.bounded]
      have hf := hasFact_sound hc.2
      exact ⟨hM _ (hasRule_sound hc.1) (env u) (M.lit s) (hF _ hf), hB _ hf⟩
    · cases h
  | domRel p a u v =>
    simp only [checkStep, Bool.and_eq_true] at h
    split at h
    · rename_i hc; cases h; dsimp only [Fact.holds, Fact.bounded]
      have hf := hasFact_sound hc.2
      exact ⟨hM _ (hasRule_sound hc.1) (env u) (env v) (hF _ hf), (hB _ hf).1⟩
    · cases h
  | domOut p a u =>
    simp only [checkStep, Bool.and_eq_true] at h
    split at h
    · rename_i hc; cases h; dsimp only [Fact.holds, Fact.bounded]
      have hf := hasFact_sound hc.2
      obtain ⟨y, hy⟩ := hF _ hf
      exact ⟨hM _ (hasRule_sound hc.1) (env u) y hy, hB _ hf⟩
    · cases h
  | domLit p a u s =>
    simp only [checkStep, Bool.and_eq_true] at h
    split at h
    · rename_i hc; cases h; dsimp only [Fact.holds, Fact.bounded]
      have hf := hasFact_sound hc.2
      exact ⟨hM _ (hasRule_sound hc.1) (env u) (M.lit s) (hF _ hf), hB _ hf⟩
    · cases h
  | rngRel p a u v =>
    simp only [checkStep, Bool.and_eq_true] at h
    split at h
    · rename_i hc; cases h; dsimp only [Fact.holds, Fact.bounded]
      have hf := hasFact_sound hc.2
      exact ⟨hM _ (hasRule_sound hc.1) (env u) (env v) (hF _ hf), (hB _ hf).2⟩
    · cases h
  | rngIn p a v =>
    simp only [checkStep, Bool.and_eq_true] at h
    split at h
    · rename_i hc; cases h; dsimp only [Fact.holds, Fact.bounded]
      have hf := hasFact_sound hc.2
      obtain ⟨y, hy⟩ := hF _ hf
      exact ⟨hM _ (hasRule_sound hc.1) y (env v) hy, hB _ hf⟩
    · cases h
  | relOut p u v =>
    simp only [checkStep] at h
    split at h
    · rename_i hc; cases h; dsimp only [Fact.holds, Fact.bounded]
      have hf := hasFact_sound hc
      exact ⟨⟨env v, hF _ hf⟩, (hB _ hf).1⟩
    · cases h
  | relIn p u v =>
    simp only [checkStep] at h
    split at h
    · rename_i hc; cases h; dsimp only [Fact.holds, Fact.bounded]
      have hf := hasFact_sound hc
      exact ⟨⟨env u, hF _ hf⟩, (hB _ hf).2⟩
    · cases h
  | litOut p u s =>
    simp only [checkStep] at h
    split at h
    · rename_i hc; cases h; dsimp only [Fact.holds, Fact.bounded]
      have hf := hasFact_sound hc
      exact ⟨⟨M.lit s, hF _ hf⟩, hB _ hf⟩
    · cases h
  | inter u a bs =>
    simp only [checkStep, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    split at h
    · rename_i hc; cases h; dsimp only [Fact.holds, Fact.bounded]
      refine ⟨hM _ (hasRule_sound hc.1.2) (env u) fun b hb => hF _ (hasFact_sound (hc.2 b hb)), hc.1.1⟩
    · cases h
  | invRel p q u v rev =>
    simp only [checkStep] at h
    split at h
    · rename_i hr
      have hrule := hM _ (hasRule_sound hr)
      cases rev
      · simp only [Bool.not_false, ↓reduceIte] at h
        split at h
        · rename_i hf; cases h; dsimp only [Fact.holds, Fact.bounded]
          have hf' := hasFact_sound hf
          exact ⟨(hrule (env u) (env v)).mp (hF _ hf'), (hB _ hf').2, (hB _ hf').1⟩
        · cases h
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        split at h
        · rename_i hf; cases h; dsimp only [Fact.holds, Fact.bounded]
          have hf' := hasFact_sound hf
          exact ⟨(hrule (env v) (env u)).mpr (hF _ hf'), (hB _ hf').2, (hB _ hf').1⟩
        · cases h
    · cases h
  | invOutIn p q u rev =>
    simp only [checkStep] at h
    split at h
    · rename_i hr
      have hrule := hM _ (hasRule_sound hr)
      cases rev
      · simp only [Bool.not_false, ↓reduceIte] at h
        split at h
        · rename_i hf; cases h; dsimp only [Fact.holds, Fact.bounded]
          have hf' := hasFact_sound hf
          obtain ⟨y, hy⟩ := hF _ hf'
          exact ⟨⟨y, (hrule (env u) y).mp hy⟩, hB _ hf'⟩
        · cases h
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        split at h
        · rename_i hf; cases h; dsimp only [Fact.holds, Fact.bounded]
          have hf' := hasFact_sound hf
          obtain ⟨y, hy⟩ := hF _ hf'
          exact ⟨⟨y, (hrule y (env u)).mpr hy⟩, hB _ hf'⟩
        · cases h
    · cases h
  | invInOut p q u rev =>
    simp only [checkStep] at h
    split at h
    · rename_i hr
      have hrule := hM _ (hasRule_sound hr)
      cases rev
      · simp only [Bool.not_false, ↓reduceIte] at h
        split at h
        · rename_i hf; cases h; dsimp only [Fact.holds, Fact.bounded]
          have hf' := hasFact_sound hf
          obtain ⟨y, hy⟩ := hF _ hf'
          exact ⟨⟨y, (hrule y (env u)).mp hy⟩, hB _ hf'⟩
        · cases h
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        split at h
        · rename_i hf; cases h; dsimp only [Fact.holds, Fact.bounded]
          have hf' := hasFact_sound hf
          obtain ⟨y, hy⟩ := hF _ hf'
          exact ⟨⟨y, (hrule (env u) y).mpr hy⟩, hB _ hf'⟩
        · cases h
    · cases h
  | symmRel p u v =>
    simp only [checkStep, Bool.and_eq_true] at h
    split at h
    · rename_i hc; cases h; dsimp only [Fact.holds, Fact.bounded]
      have hf := hasFact_sound hc.2
      exact ⟨hM _ (hasRule_sound hc.1) (env u) (env v) (hF _ hf), (hB _ hf).2, (hB _ hf).1⟩
    · cases h
  | symmOutIn p u =>
    simp only [checkStep, Bool.and_eq_true] at h
    split at h
    · rename_i hc; cases h; dsimp only [Fact.holds, Fact.bounded]
      have hf := hasFact_sound hc.2
      obtain ⟨y, hy⟩ := hF _ hf
      exact ⟨⟨y, hM _ (hasRule_sound hc.1) (env u) y hy⟩, hB _ hf⟩
    · cases h
  | symmInOut p u =>
    simp only [checkStep, Bool.and_eq_true] at h
    split at h
    · rename_i hc; cases h; dsimp only [Fact.holds, Fact.bounded]
      have hf := hasFact_sound hc.2
      obtain ⟨y, hy⟩ := hF _ hf
      exact ⟨⟨y, hM _ (hasRule_sound hc.1) y (env u) hy⟩, hB _ hf⟩
    · cases h
  | trans p u v w =>
    simp only [checkStep, Bool.and_eq_true] at h
    split at h
    · rename_i hc; cases h; dsimp only [Fact.holds, Fact.bounded]
      have h1 := hasFact_sound hc.1.2
      have h2 := hasFact_sound hc.2
      exact ⟨hM _ (hasRule_sound hc.1.1) (env u) (env v) (env w) (hF _ h1) (hF _ h2),
        (hB _ h1).1, (hB _ h2).2⟩
    · cases h
  | allVal a p d u v =>
    simp only [checkStep, Bool.and_eq_true] at h
    split at h
    · rename_i hc; cases h; dsimp only [Fact.holds, Fact.bounded]
      have h1 := hasFact_sound hc.1.2
      have h2 := hasFact_sound hc.2
      exact ⟨hM _ (hasRule_sound hc.1.1) (env u) (env v) (hF _ h1) (hF _ h2), (hB _ h2).2⟩
    · cases h
  | hasLit a p u s =>
    simp only [checkStep, Bool.and_eq_true] at h
    split at h
    · rename_i hc; cases h; dsimp only [Fact.holds, Fact.bounded]
      have hf := hasFact_sound hc.2
      exact ⟨hM _ (hasRule_sound hc.1) (env u) (hF _ hf), hB _ hf⟩
    · cases h
  | defnCls a b p u s =>
    simp only [checkStep, Bool.and_eq_true] at h
    split at h
    · rename_i hc; cases h; dsimp only [Fact.holds, Fact.bounded]
      have hf := hasFact_sound hc.2
      exact ⟨((hM _ (hasRule_sound hc.1) (env u)).mp (hF _ hf)).1, hB _ hf⟩
    · cases h
  | defnLit a b p u s =>
    simp only [checkStep, Bool.and_eq_true] at h
    split at h
    · rename_i hc; cases h; dsimp only [Fact.holds, Fact.bounded]
      have hf := hasFact_sound hc.2
      exact ⟨((hM _ (hasRule_sound hc.1) (env u)).mp (hF _ hf)).2, hB _ hf⟩
    · cases h
  | defnRev a b p u s =>
    simp only [checkStep, Bool.and_eq_true] at h
    split at h
    · rename_i hc; cases h; dsimp only [Fact.holds, Fact.bounded]
      have h1 := hasFact_sound hc.1.2
      have h2 := hasFact_sound hc.2
      exact ⟨(hM _ (hasRule_sound hc.1.1) (env u)).mpr ⟨hF _ h1, hF _ h2⟩, hB _ h1⟩
    · cases h
  | someValOut a p d u =>
    simp only [checkStep, Bool.and_eq_true] at h
    split at h
    · rename_i hc; cases h; dsimp only [Fact.holds, Fact.bounded]
      have hf := hasFact_sound hc.2
      obtain ⟨y, hy, _⟩ := hM _ (hasRule_sound hc.1) (env u) (hF _ hf)
      exact ⟨⟨y, hy⟩, hB _ hf⟩
    · cases h
  | minCardOut a p n u =>
    simp only [checkStep, Bool.and_eq_true, decide_eq_true_eq] at h
    split at h
    · rename_i hc; cases h; dsimp only [Fact.holds, Fact.bounded]
      have hf := hasFact_sound hc.2
      obtain ⟨l, _, hlen, hall⟩ := hM _ (hasRule_sound hc.1.2) (env u) (hF _ hf)
      cases l with
      | nil => simp at hlen; omega
      | cons y _ => exact ⟨⟨y, hall y (by simp)⟩, hB _ hf⟩
    · cases h
  | someValRev a p d u v =>
    simp only [checkStep, Bool.and_eq_true] at h
    split at h
    · rename_i hc; cases h; dsimp only [Fact.holds, Fact.bounded]
      have h1 := hasFact_sound hc.1.2
      have h2 := hasFact_sound hc.2
      exact ⟨hM _ (hasRule_sound hc.1.1) (env u) ⟨env v, hF _ h1, hF _ h2⟩, (hB _ h1).1⟩
    · cases h
  | hasValRev a p i u v =>
    simp only [checkStep, Bool.and_eq_true] at h
    split at h
    · rename_i hc; cases h; dsimp only [Fact.holds, Fact.bounded]
      have h1 := hasFact_sound hc.1.2
      have h2 := hasFact_sound hc.2
      have heq : env v = M.ind i := hF _ h2
      have hrel : M.rel p (env u) (M.ind i) := heq ▸ hF _ h1
      exact ⟨hM _ (hasRule_sound hc.1.1) (env u) hrel, (hB _ h1).1⟩
    · cases h
  | hasLitRev a p u s =>
    simp only [checkStep, Bool.and_eq_true] at h
    split at h
    · rename_i hc; cases h; dsimp only [Fact.holds, Fact.bounded]
      have hf := hasFact_sound hc.2
      exact ⟨hM _ (hasRule_sound hc.1) (env u) (hF _ hf), hB _ hf⟩
    · cases h
  | minCardRevZero a p u =>
    simp only [checkStep, Bool.and_eq_true, decide_eq_true_eq] at h
    split at h
    · rename_i hc; cases h; dsimp only [Fact.holds, Fact.bounded]
      exact ⟨hM _ (hasRule_sound hc.2) (env u) ⟨[], by simp, by simp, fun _ h => by simp at h⟩, hc.1⟩
    · cases h
  | minCardRevOne a p u =>
    simp only [checkStep, Bool.and_eq_true] at h
    split at h
    · rename_i hc; cases h; dsimp only [Fact.holds, Fact.bounded]
      have hf := hasFact_sound hc.2
      obtain ⟨y, hy⟩ := hF _ hf
      exact ⟨hM _ (hasRule_sound hc.1) (env u) ⟨[y], by simp, by simp, fun z hz => by simp at hz; subst hz; exact hy⟩, hB _ hf⟩
    · cases h
  | minCardRevSub a p n c q m u pchain =>
    simp only [checkStep, Bool.and_eq_true, decide_eq_true_eq] at h
    split at h
    · rename_i hc; cases h; dsimp only [Fact.holds, Fact.bounded]
      rcases hc with ⟨⟨⟨⟨hle, hrev⟩, hmin⟩, hcls⟩, hch⟩
      have hf := hasFact_sound hcls
      obtain ⟨l, hnd, hlen, hall⟩ := hM _ (hasRule_sound hmin) (env u) (hF _ hf)
      have hup := checkPropUp_sound hM hch
      exact ⟨hM _ (hasRule_sound hrev) (env u)
        ⟨l, hnd, Nat.le_trans hle hlen, fun y hy => hup (env u) y (hall y hy)⟩, hB _ hf⟩
    · cases h
  | minCardRevWitnesses a p n u vs =>
    simp only [checkStep, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    split at h
    · rename_i hc; cases h; dsimp only [Fact.holds, Fact.bounded]
      rcases hc with ⟨⟨⟨⟨hu, hlen⟩, hrev⟩, hrels⟩, hneq⟩
      refine ⟨hM _ (hasRule_sound hrev) (env u) ⟨vs.map env, checkPairwiseNeq_nodup hF vs hneq, ?_, ?_⟩, hu⟩
      · simp [hlen]
      · intro y hy
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hy
        exact hF _ (hasFact_sound (hrels v hv))
    · cases h
  | maxCardRevSub a p n c q m u pchain =>
    simp only [checkStep, Bool.and_eq_true, decide_eq_true_eq] at h
    split at h
    · rename_i hc; cases h; dsimp only [Fact.holds, Fact.bounded]
      rcases hc with ⟨⟨⟨⟨hle, hrev⟩, hmax⟩, hcls⟩, hch⟩
      have hf := hasFact_sound hcls
      have hup := checkPropUp_sound hM hch
      refine ⟨hM _ (hasRule_sound hrev) (env u) fun l hnd hall => ?_, hB _ hf⟩
      exact Nat.le_trans (hM _ (hasRule_sound hmax) (env u) (hF _ hf) l hnd fun y hy => hup (env u) y (hall y hy)) hle
    · cases h
  | maxCardRevFunc a p n q u pchain =>
    simp only [checkStep, Bool.and_eq_true, decide_eq_true_eq] at h
    split at h
    · rename_i hc; cases h; dsimp only [Fact.holds, Fact.bounded]
      rcases hc with ⟨⟨⟨⟨hu, hle⟩, hrev⟩, hfunc⟩, hch⟩
      have hup := checkPropUp_sound hM hch
      have hfn := hM _ (hasRule_sound hfunc)
      refine ⟨hM _ (hasRule_sound hrev) (env u) fun l hnd hall => ?_, hu⟩
      cases l with
      | nil => simp
      | cons y1 rest =>
        cases rest with
        | nil => simpa using hle
        | cons y2 _ =>
          have h1 := hup (env u) y1 (hall y1 (by simp))
          have h2 := hup (env u) y2 (hall y2 (by simp))
          have heq := hfn (env u) y1 y2 h1 h2
          rw [List.nodup_cons] at hnd
          exact False.elim (hnd.1 (by simp [heq]))
    · cases h
  | funcEq p u v w =>
    simp only [checkStep, Bool.and_eq_true] at h
    split at h
    · rename_i hc; cases h; dsimp only [Fact.holds, Fact.bounded]
      have h1 := hasFact_sound hc.1.2
      have h2 := hasFact_sound hc.2
      exact ⟨hM _ (hasRule_sound hc.1.1) (env u) (env v) (env w) (hF _ h1) (hF _ h2),
        (hB _ h1).2, (hB _ h2).2⟩
    · cases h
  | maxCard1Eq a p m u v w =>
    simp only [checkStep, Bool.and_eq_true, decide_eq_true_eq] at h
    split at h
    · rename_i hc; cases h; dsimp only [Fact.holds, Fact.bounded]
      rcases hc with ⟨⟨⟨⟨hm, hmax⟩, hcls⟩, h1⟩, h2⟩
      have hf1 := hasFact_sound h1
      have hf2 := hasFact_sound h2
      have hrule := hM _ (hasRule_sound hmax) (env u) (hF _ (hasFact_sound hcls))
      refine ⟨?_, (hB _ hf1).2, (hB _ hf2).2⟩
      apply Classical.byContradiction
      intro hne
      have hnd : [env v, env w].Nodup := List.nodup_cons.mpr ⟨by simp [hne], by simp⟩
      have hall : ∀ y ∈ [env v, env w], M.rel p (env u) y := by
        intro y hy; simp at hy; rcases hy with rfl | rfl
        · exact hF _ hf1
        · exact hF _ hf2
      have hlen := hrule [env v, env w] hnd hall
      simp at hlen; omega
    · cases h
  | keyEq a p u v w =>
    simp only [checkStep, Bool.and_eq_true] at h
    split at h
    · rename_i hc; cases h; dsimp only [Fact.holds, Fact.bounded]
      rcases hc with ⟨⟨⟨⟨hk, hc1⟩, hc2⟩, hr1⟩, hr2⟩
      have hf1 := hasFact_sound hc1
      have hf2 := hasFact_sound hc2
      exact ⟨hM _ (hasRule_sound hk) (env u) (env v) (env w) (hF _ hf1) (hF _ hf2)
        (hF _ (hasFact_sound hr1)) (hF _ (hasFact_sound hr2)), hB _ hf1, hB _ hf2⟩
    · cases h
  | indEq u v i =>
    simp only [checkStep, Bool.and_eq_true] at h
    split at h
    · rename_i hc; cases h; dsimp only [Fact.holds, Fact.bounded]
      have h1 := hasFact_sound hc.1
      have h2 := hasFact_sound hc.2
      exact ⟨(hF _ h1).trans (hF _ h2).symm, hB _ h1, hB _ h2⟩
    · cases h
  | eqSymm u v =>
    simp only [checkStep] at h
    split at h
    · rename_i hc; cases h; dsimp only [Fact.holds, Fact.bounded]
      have hf := hasFact_sound hc
      exact ⟨(hF _ hf).symm, (hB _ hf).2, (hB _ hf).1⟩
    · cases h
  | eqSubstCls u v a =>
    simp only [checkStep, Bool.and_eq_true] at h
    split at h
    · rename_i hc; cases h; dsimp only [Fact.holds, Fact.bounded]
      have h1 := hasFact_sound hc.1
      have h2 := hasFact_sound hc.2
      have heq : env u = env v := hF _ h1
      exact ⟨heq ▸ hF _ h2, (hB _ h1).2⟩
    · cases h
  | eqSubstNegCls u v a =>
    simp only [checkStep, Bool.and_eq_true] at h
    split at h
    · rename_i hc; cases h; dsimp only [Fact.holds, Fact.bounded]
      have h1 := hasFact_sound hc.1
      have h2 := hasFact_sound hc.2
      have heq : env u = env v := hF _ h1
      exact ⟨heq ▸ hF _ h2, (hB _ h1).2⟩
    · cases h
  | eqSubstRelL p u v w =>
    simp only [checkStep, Bool.and_eq_true] at h
    split at h
    · rename_i hc; cases h; dsimp only [Fact.holds, Fact.bounded]
      have h1 := hasFact_sound hc.1
      have h2 := hasFact_sound hc.2
      have heq : env u = env v := hF _ h1
      exact ⟨heq ▸ hF _ h2, (hB _ h1).2, (hB _ h2).2⟩
    · cases h
  | eqSubstRelR p u v w =>
    simp only [checkStep, Bool.and_eq_true] at h
    split at h
    · rename_i hc; cases h; dsimp only [Fact.holds, Fact.bounded]
      have h1 := hasFact_sound hc.1
      have h2 := hasFact_sound hc.2
      have heq : env u = env v := hF _ h1
      exact ⟨heq ▸ hF _ h2, (hB _ h2).1, (hB _ h1).2⟩
    · cases h
  | eqSubstLit p u v s =>
    simp only [checkStep, Bool.and_eq_true] at h
    split at h
    · rename_i hc; cases h; dsimp only [Fact.holds, Fact.bounded]
      have h1 := hasFact_sound hc.1
      have h2 := hasFact_sound hc.2
      have heq : env u = env v := hF _ h1
      exact ⟨heq ▸ hF _ h2, (hB _ h1).2⟩
    · cases h
  | eqSubstInd u v i =>
    simp only [checkStep, Bool.and_eq_true] at h
    split at h
    · rename_i hc; cases h; dsimp only [Fact.holds, Fact.bounded]
      have h1 := hasFact_sound hc.1
      have h2 := hasFact_sound hc.2
      have heq : env u = env v := hF _ h1
      exact ⟨heq.symm.trans (hF _ h2), (hB _ h1).2⟩
    · cases h
  | isA u i a =>
    simp only [checkStep, Bool.and_eq_true] at h
    split at h
    · rename_i hc; cases h; dsimp only [Fact.holds, Fact.bounded]
      have hf := hasFact_sound hc.2
      have heq : env u = M.ind i := hF _ hf
      exact ⟨heq.symm ▸ hM _ (hasRule_sound hc.1), hB _ hf⟩
    · cases h
  | notA u i a =>
    simp only [checkStep, Bool.and_eq_true] at h
    split at h
    · rename_i hc; cases h; dsimp only [Fact.holds, Fact.bounded]
      have hf := hasFact_sound hc.2
      have heq : env u = M.ind i := hF _ hf
      exact ⟨heq.symm ▸ hM _ (hasRule_sound hc.1), hB _ hf⟩
    · cases h
  | edge p i j u v =>
    simp only [checkStep, Bool.and_eq_true] at h
    split at h
    · rename_i hc; cases h; dsimp only [Fact.holds, Fact.bounded]
      have h1 := hasFact_sound hc.1.2
      have h2 := hasFact_sound hc.2
      have hu : env u = M.ind i := hF _ h1
      have hv : env v = M.ind j := hF _ h2
      exact ⟨by rw [hu, hv]; exact hM _ (hasRule_sound hc.1.1), hB _ h1, hB _ h2⟩
    · cases h
  | attr p i u s =>
    simp only [checkStep, Bool.and_eq_true] at h
    split at h
    · rename_i hc; cases h; dsimp only [Fact.holds, Fact.bounded]
      have hf := hasFact_sound hc.2
      have hu : env u = M.ind i := hF _ hf
      exact ⟨by rw [hu]; exact hM _ (hasRule_sound hc.1), hB _ hf⟩
    · cases h
  | oneOfRev a u i is =>
    simp only [checkStep, Bool.and_eq_true, decide_eq_true_eq] at h
    split at h
    · rename_i hc; cases h; dsimp only [Fact.holds, Fact.bounded]
      have hf := hasFact_sound hc.2
      exact ⟨(hM _ (hasRule_sound hc.1.1) (env u)).mpr ⟨i, hc.1.2, hF _ hf⟩, hB _ hf⟩
    · cases h
  | compNeg a b u rev =>
    simp only [checkStep] at h
    split at h
    · rename_i hr
      have hrule := hM _ (hasRule_sound hr)
      cases rev
      · simp only [Bool.not_false, ↓reduceIte] at h
        split at h
        · rename_i hf; cases h; dsimp only [Fact.holds, Fact.bounded]
          have hf' := hasFact_sound hf
          exact ⟨(hrule (env u)).mp (hF _ hf'), hB _ hf'⟩
        · cases h
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        split at h
        · rename_i hf; cases h; dsimp only [Fact.holds, Fact.bounded]
          have hf' := hasFact_sound hf
          exact ⟨fun ha => (hrule (env u)).mp ha (hF _ hf'), hB _ hf'⟩
        · cases h
    · cases h
  | compPos a b u rev =>
    simp only [checkStep] at h
    split at h
    · rename_i hr
      have hrule := hM _ (hasRule_sound hr)
      cases rev
      · simp only [Bool.not_false, ↓reduceIte] at h
        split at h
        · rename_i hf; cases h; dsimp only [Fact.holds, Fact.bounded]
          have hf' := hasFact_sound hf
          exact ⟨(hrule (env u)).mpr (hF _ hf'), hB _ hf'⟩
        · cases h
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        split at h
        · rename_i hf; cases h; dsimp only [Fact.holds, Fact.bounded]
          have hf' := hasFact_sound hf
          exact ⟨Classical.byContradiction fun hnb => hF _ hf' ((hrule (env u)).mpr hnb), hB _ hf'⟩
        · cases h
    · cases h
  | diffInd i j u v =>
    simp only [checkStep, Bool.and_eq_true] at h
    split at h
    · rename_i hc; cases h; dsimp only [Fact.holds, Fact.bounded]
      have h1 := hasFact_sound hc.1.2
      have h2 := hasFact_sound hc.2
      have hu : env u = M.ind i := hF _ h1
      have hv : env v = M.ind j := hF _ h2
      have hne : M.ind i ≠ M.ind j := hM _ (hasRule_sound hc.1.1)
      exact ⟨by rw [hu, hv]; exact hne, hB _ h1, hB _ h2⟩
    · cases h
  | chain p q r u v w =>
    simp only [checkStep, Bool.and_eq_true] at h
    split at h
    · rename_i hc; cases h; dsimp only [Fact.holds, Fact.bounded]
      have h1 := hasFact_sound hc.1.2
      have h2 := hasFact_sound hc.2
      exact ⟨hM _ (hasRule_sound hc.1.1) (env u) (env v) (env w) (hF _ h1) (hF _ h2),
        (hB _ h1).1, (hB _ h2).2⟩
    · cases h

/-! ## Proof tree soundness -/

mutual

theorem checkProofState_sound {M : Model} {rules : List Rule} (hM : Sat M rules) :
    ∀ (pf : Proof) (nextNode : Nat) (facts : List Fact) (env : Nat → M.E),
      (∀ f ∈ facts, f.bounded nextNode) →
      (∀ f ∈ facts, f.holds M env) →
      checkProofState rules nextNode facts pf = true → False
  | .step st rest, nextNode, facts, env, hB, hF, hchk => by
    simp only [checkProofState] at hchk
    cases hst : checkStep rules nextNode facts st with
    | none => rw [hst] at hchk; simp at hchk
    | some f =>
      rw [hst] at hchk
      obtain ⟨hf, hbf⟩ := checkStep_sound hM hB hF hst
      apply checkProofState_sound hM rest nextNode (f :: facts) env
      · intro g hg; simp at hg; rcases hg with rfl | hg; exact hbf; exact hB g hg
      · intro g hg; simp at hg; rcases hg with rfl | hg; exact hf; exact hF g hg
      · exact hchk
  | .someValIntro a p d u rest, nextNode, facts, env, hB, hF, hchk => by
    simp only [checkProofState, Bool.and_eq_true] at hchk
    rcases hchk with ⟨⟨hr, hf⟩, hrest⟩
    have hf' := hasFact_sound hf
    have hu : u < nextNode := hB _ hf'
    obtain ⟨y, hrel, hcls⟩ := hM _ (hasRule_sound hr) (env u) (hF _ hf')
    let env' : Nat → M.E := fun k => if k = nextNode then y else env k
    apply checkProofState_sound hM rest (nextNode + 1)
      (.rel p u nextNode :: .cls nextNode d :: facts) env'
    · intro g hg; simp at hg
      rcases hg with rfl | rfl | hg
      · exact ⟨Nat.lt_succ_of_lt hu, Nat.lt_succ_self _⟩
      · exact Nat.lt_succ_self _
      · exact Fact.bounded_mono (Nat.le_succ _) (hB g hg)
    · intro g hg; simp at hg
      rcases hg with rfl | rfl | hg
      · have hne : u ≠ nextNode := Nat.ne_of_lt hu
        simpa [Fact.holds, env', hne] using hrel
      · simpa [Fact.holds, env'] using hcls
      · exact Fact.holds_update_fresh (hB g hg) (hF g hg)
    · exact hrest
  | .minCardIntro a p n u rest, nextNode, facts, env, hB, hF, hchk => by
    simp only [checkProofState, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨hpos, hr⟩, hf⟩, hrest⟩
    have hf' := hasFact_sound hf
    have hu : u < nextNode := hB _ hf'
    obtain ⟨l, _, hlen, hall⟩ := hM _ (hasRule_sound hr) (env u) (hF _ hf')
    cases l with
    | nil => simp at hlen; omega
    | cons y _ =>
      have hrel : M.rel p (env u) y := hall y (by simp)
      let env' : Nat → M.E := fun k => if k = nextNode then y else env k
      apply checkProofState_sound hM rest (nextNode + 1) (.rel p u nextNode :: facts) env'
      · intro g hg; simp at hg
        rcases hg with rfl | hg
        · exact ⟨Nat.lt_succ_of_lt hu, Nat.lt_succ_self _⟩
        · exact Fact.bounded_mono (Nat.le_succ _) (hB g hg)
      · intro g hg; simp at hg
        rcases hg with rfl | hg
        · have hne : u ≠ nextNode := Nat.ne_of_lt hu
          simpa [Fact.holds, env', hne] using hrel
        · exact Fact.holds_update_fresh (hB g hg) (hF g hg)
      · exact hrest
  | .hasValIntro a p i u rest, nextNode, facts, env, hB, hF, hchk => by
    simp only [checkProofState, Bool.and_eq_true] at hchk
    rcases hchk with ⟨⟨hr, hf⟩, hrest⟩
    have hf' := hasFact_sound hf
    have hu : u < nextNode := hB _ hf'
    have hrel : M.rel p (env u) (M.ind i) := hM _ (hasRule_sound hr) (env u) (hF _ hf')
    let env' : Nat → M.E := fun k => if k = nextNode then M.ind i else env k
    apply checkProofState_sound hM rest (nextNode + 1)
      (.rel p u nextNode :: .eqInd nextNode i :: facts) env'
    · intro g hg; simp at hg
      rcases hg with rfl | rfl | hg
      · exact ⟨Nat.lt_succ_of_lt hu, Nat.lt_succ_self _⟩
      · exact Nat.lt_succ_self _
      · exact Fact.bounded_mono (Nat.le_succ _) (hB g hg)
    · intro g hg; simp at hg
      rcases hg with rfl | rfl | hg
      · have hne : u ≠ nextNode := Nat.ne_of_lt hu
        simpa [Fact.holds, env', hne] using hrel
      · simp [Fact.holds, env']
      · exact Fact.holds_update_fresh (hB g hg) (hF g hg)
    · exact hrest
  | .indIntro i rest, nextNode, facts, env, hB, hF, hchk => by
    simp only [checkProofState] at hchk
    let env' : Nat → M.E := fun k => if k = nextNode then M.ind i else env k
    apply checkProofState_sound hM rest (nextNode + 1) (.eqInd nextNode i :: facts) env'
    · intro g hg; simp at hg
      rcases hg with rfl | hg
      · exact Nat.lt_succ_self _
      · exact Fact.bounded_mono (Nat.le_succ _) (hB g hg)
    · intro g hg; simp at hg
      rcases hg with rfl | hg
      · simp [Fact.holds, env']
      · exact Fact.holds_update_fresh (hB g hg) (hF g hg)
    · exact hchk
  | .overlapIntro a b rest, nextNode, facts, env, hB, hF, hchk => by
    simp only [checkProofState, Bool.and_eq_true] at hchk
    rcases hchk with ⟨hr, hrest⟩
    obtain ⟨y, ha, hb⟩ := hM _ (hasRule_sound hr)
    let env' : Nat → M.E := fun k => if k = nextNode then y else env k
    apply checkProofState_sound hM rest (nextNode + 1)
      (.cls nextNode a :: .cls nextNode b :: facts) env'
    · intro g hg; simp at hg
      rcases hg with rfl | rfl | hg
      · exact Nat.lt_succ_self _
      · exact Nat.lt_succ_self _
      · exact Fact.bounded_mono (Nat.le_succ _) (hB g hg)
    · intro g hg; simp at hg
      rcases hg with rfl | rfl | hg
      · simpa [Fact.holds, env'] using ha
      · simpa [Fact.holds, env'] using hb
      · exact Fact.holds_update_fresh (hB g hg) (hF g hg)
    · exact hrest
  | .allValRevIntro a p d u sub rest, nextNode, facts, env, hB, hF, hchk => by
    simp only [checkProofState, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨hu, hr⟩, hsub⟩, hrest⟩
    have hcls : M.cls a (env u) := by
      apply hM _ (hasRule_sound hr) (env u)
      intro y hrel
      apply Classical.byContradiction
      intro hnd
      let env' : Nat → M.E := fun k => if k = nextNode then y else env k
      apply checkProofState_sound hM sub (nextNode + 1)
        (.rel p u nextNode :: .negCls nextNode d :: facts) env'
      · intro g hg; simp at hg
        rcases hg with rfl | rfl | hg
        · exact ⟨Nat.lt_succ_of_lt hu, Nat.lt_succ_self _⟩
        · exact Nat.lt_succ_self _
        · exact Fact.bounded_mono (Nat.le_succ _) (hB g hg)
      · intro g hg; simp at hg
        rcases hg with rfl | rfl | hg
        · have hne : u ≠ nextNode := Nat.ne_of_lt hu
          simpa [Fact.holds, env', hne] using hrel
        · simpa [Fact.holds, env'] using hnd
        · exact Fact.holds_update_fresh (hB g hg) (hF g hg)
      · exact hsub
    apply checkProofState_sound hM rest nextNode (.cls u a :: facts) env
    · intro g hg; simp at hg; rcases hg with rfl | hg; exact hu; exact hB g hg
    · intro g hg; simp at hg; rcases hg with rfl | hg; exact hcls; exact hF g hg
    · exact hrest
  | .neqIntro u v sub rest, nextNode, facts, env, hB, hF, hchk => by
    simp only [checkProofState, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨hu, hv⟩, hsub⟩, hrest⟩
    have hne : env u ≠ env v := by
      intro heq
      apply checkProofState_sound hM sub nextNode (.eq u v :: facts) env
      · intro g hg; simp at hg; rcases hg with rfl | hg; exact ⟨hu, hv⟩; exact hB g hg
      · intro g hg; simp at hg; rcases hg with rfl | hg; exact heq; exact hF g hg
      · exact hsub
    apply checkProofState_sound hM rest nextNode (.neq u v :: facts) env
    · intro g hg; simp at hg; rcases hg with rfl | hg; exact ⟨hu, hv⟩; exact hB g hg
    · intro g hg; simp at hg; rcases hg with rfl | hg; exact hne; exact hF g hg
    · exact hrest
  | .unionBranch a u bs branches, nextNode, facts, env, hB, hF, hchk => by
    simp only [checkProofState, Bool.and_eq_true] at hchk
    rcases hchk with ⟨⟨hr, hf⟩, hbr⟩
    have hf' := hasFact_sound hf
    obtain ⟨b, hb, hcb⟩ := hM _ (hasRule_sound hr) (env u) (hF _ hf')
    exact checkBranchesCls_sound hM branches bs nextNode facts env u (hB _ hf') hB hF b hb hcb hbr
  | .oneOfBranch a u is branches, nextNode, facts, env, hB, hF, hchk => by
    simp only [checkProofState, Bool.and_eq_true] at hchk
    rcases hchk with ⟨⟨hr, hf⟩, hbr⟩
    have hf' := hasFact_sound hf
    obtain ⟨i, hi, heq⟩ := (hM _ (hasRule_sound hr) (env u)).mp (hF _ hf')
    exact checkBranchesInd_sound hM branches is nextNode facts env u (hB _ hf') hB hF i hi heq hbr
  | .domAnyBranch p u as branches, nextNode, facts, env, hB, hF, hchk => by
    simp only [checkProofState, Bool.and_eq_true] at hchk
    rcases hchk with ⟨⟨hr, hf⟩, hbr⟩
    have hf' := hasFact_sound hf
    obtain ⟨y, hy⟩ := hF _ hf'
    obtain ⟨a, ha, hca⟩ := hM _ (hasRule_sound hr) (env u) y hy
    exact checkBranchesCls_sound hM branches as nextNode facts env u (hB _ hf') hB hF a ha hca hbr
  | .rngAnyBranch p v as branches, nextNode, facts, env, hB, hF, hchk => by
    simp only [checkProofState, Bool.and_eq_true] at hchk
    rcases hchk with ⟨⟨hr, hf⟩, hbr⟩
    have hf' := hasFact_sound hf
    obtain ⟨y, hy⟩ := hF _ hf'
    obtain ⟨a, ha, hca⟩ := hM _ (hasRule_sound hr) y (env v) hy
    exact checkBranchesCls_sound hM branches as nextNode facts env v (hB _ hf') hB hF a ha hca hbr
  | .compBranch a b u pfA pfB, nextNode, facts, env, hB, hF, hchk => by
    simp only [checkProofState, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨hu, hr⟩, hA⟩, hBpf⟩
    have hrule := hM _ (hasRule_sound hr) (env u)
    rcases Classical.em (M.cls b (env u)) with hb | hnb
    · apply checkProofState_sound hM pfB nextNode (.cls u b :: facts) env
      · intro g hg; simp at hg; rcases hg with rfl | hg; exact hu; exact hB g hg
      · intro g hg; simp at hg; rcases hg with rfl | hg; exact hb; exact hF g hg
      · exact hBpf
    · apply checkProofState_sound hM pfA nextNode (.cls u a :: facts) env
      · intro g hg; simp at hg; rcases hg with rfl | hg; exact hu; exact hB g hg
      · intro g hg; simp at hg; rcases hg with rfl | hg; exact hrule.mpr hnb; exact hF g hg
      · exact hA
  | .clashNeg u a, _, facts, env, _, hF, hchk => by
    simp only [checkProofState, Bool.and_eq_true] at hchk
    exact (hF _ (hasFact_sound hchk.2)) (hF _ (hasFact_sound hchk.1))
  | .clashDisj a b u, _, facts, env, _, hF, hchk => by
    simp only [checkProofState, Bool.and_eq_true] at hchk
    exact hM _ (hasRule_sound hchk.1.1) (env u)
      (hF _ (hasFact_sound hchk.1.2)) (hF _ (hasFact_sound hchk.2))
  | .clashComp a b u, _, facts, env, _, hF, hchk => by
    simp only [checkProofState, Bool.and_eq_true] at hchk
    exact ((hM _ (hasRule_sound hchk.1.1) (env u)).mp (hF _ (hasFact_sound hchk.1.2)))
      (hF _ (hasFact_sound hchk.2))
  | .clashNeq u v, _, facts, env, _, hF, hchk => by
    simp only [checkProofState, Bool.and_eq_true] at hchk
    exact (hF _ (hasFact_sound hchk.2)) (hF _ (hasFact_sound hchk.1))
  | .clashNegRel p u v, _, facts, env, _, hF, hchk => by
    simp only [checkProofState, Bool.and_eq_true] at hchk
    exact (hF _ (hasFact_sound hchk.2)) (hF _ (hasFact_sound hchk.1))
  | .clashIrrefl p u, _, facts, env, _, hF, hchk => by
    simp only [checkProofState, Bool.and_eq_true] at hchk
    exact hM _ (hasRule_sound hchk.1) (env u) (hF _ (hasFact_sound hchk.2))
  | .clashDisjProp p q u v, _, facts, env, _, hF, hchk => by
    simp only [checkProofState, Bool.and_eq_true] at hchk
    exact hM _ (hasRule_sound hchk.1.1) (env u) (env v)
      (hF _ (hasFact_sound hchk.1.2)) (hF _ (hasFact_sound hchk.2))
  | .clashMaxCardZero a p u, _, facts, env, _, hF, hchk => by
    simp only [checkProofState, Bool.and_eq_true] at hchk
    obtain ⟨y, hy⟩ := hF _ (hasFact_sound hchk.2)
    have hlen := hM _ (hasRule_sound hchk.1.1) (env u) (hF _ (hasFact_sound hchk.1.2))
      [y] (by simp) (fun z hz => by simp at hz; subst hz; exact hy)
    simp at hlen
  | .clashCard a p n b q m u pchain, _, facts, env, _, hF, hchk => by
    simp only [checkProofState, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨hlt, hmin⟩, hmax⟩, ha⟩, hb⟩, hch⟩
    obtain ⟨l, hnd, hlen, hall⟩ := hM _ (hasRule_sound hmin) (env u) (hF _ (hasFact_sound ha))
    have hup := checkPropUp_sound hM hch
    have hle := hM _ (hasRule_sound hmax) (env u) (hF _ (hasFact_sound hb))
      l hnd fun y hy => hup (env u) y (hall y hy)
    omega
  | .clashCardFunc a p n q u pchain, _, facts, env, _, hF, hchk => by
    simp only [checkProofState, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨hlt, hmin⟩, hfunc⟩, ha⟩, hch⟩
    obtain ⟨l, hnd, hlen, hall⟩ := hM _ (hasRule_sound hmin) (env u) (hF _ (hasFact_sound ha))
    have hup := checkPropUp_sound hM hch
    have hfn := hM _ (hasRule_sound hfunc)
    cases l with
    | nil => simp at hlen; omega
    | cons y1 rest =>
      cases rest with
      | nil => simp at hlen; omega
      | cons y2 _ =>
        have h1 := hup (env u) y1 (hall y1 (by simp))
        have h2 := hup (env u) y2 (hall y2 (by simp))
        have heq := hfn (env u) y1 y2 h1 h2
        rw [List.nodup_cons] at hnd
        exact hnd.1 (by simp [heq])
  | .clashEnum p u s vals, _, facts, env, _, hF, hchk => by
    simp only [checkProofState, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hchk
    obtain ⟨v, hv, heq⟩ := hM _ (hasRule_sound hchk.1.1) (env u) (M.lit s) (hF _ (hasFact_sound hchk.1.2))
    have hst : s = v := M.lit_inj s v heq
    exact hchk.2 (hst ▸ hv)
  | .clashUnit p q u1 u2 chain, _, _, _, _, _, hchk => by
    simp only [checkProofState, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hchk
    rcases hchk with ⟨⟨⟨hne, hp⟩, hq⟩, hch⟩
    have h1 : M.unitOf p = u1 := hM _ (hasRule_sound hp)
    have h2 : M.unitOf q = u2 := hM _ (hasRule_sound hq)
    have h3 : M.unitOf p = M.unitOf q := checkUnitChain_sound hM p q chain hch
    exact hne (h1.symm.trans (h3.trans h2))
  | .clashFuncLit p1 p2 q u s1 s2 ch1 ch2, _, facts, env, _, hF, hchk => by
    simp only [checkProofState, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨hne, hfunc⟩, hl1⟩, hl2⟩, hc1⟩, hc2⟩
    have h1 := checkPropUp_sound hM hc1 (env u) (M.lit s1) (hF _ (hasFact_sound hl1))
    have h2 := checkPropUp_sound hM hc2 (env u) (M.lit s2) (hF _ (hasFact_sound hl2))
    have heq := hM _ (hasRule_sound hfunc) (env u) (M.lit s1) (M.lit s2) h1 h2
    exact hne (M.lit_inj s1 s2 heq)
  | .clashMaxCardLit a p1 p2 q m u s1 s2 ch1 ch2, _, facts, env, _, hF, hchk => by
    simp only [checkProofState, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨⟨⟨hm, hne⟩, hmax⟩, hcls⟩, hl1⟩, hl2⟩, hc1⟩, hc2⟩
    have h1 := checkPropUp_sound hM hc1 (env u) (M.lit s1) (hF _ (hasFact_sound hl1))
    have h2 := checkPropUp_sound hM hc2 (env u) (M.lit s2) (hF _ (hasFact_sound hl2))
    have hneLit : M.lit s1 ≠ M.lit s2 := fun heq => hne (M.lit_inj s1 s2 heq)
    have hnd : ([M.lit s1, M.lit s2] : List M.E).Nodup := List.nodup_cons.mpr ⟨by simp [hneLit], by simp⟩
    have hall : ∀ y ∈ ([M.lit s1, M.lit s2] : List M.E), M.rel q (env u) y := by
      intro y hy; simp at hy; rcases hy with rfl | rfl
      · exact h1
      · exact h2
    have hlen := hM _ (hasRule_sound hmax) (env u) (hF _ (hasFact_sound hcls)) [M.lit s1, M.lit s2] hnd hall
    simp at hlen; omega

theorem checkBranchesCls_sound {M : Model} {rules : List Rule} (hM : Sat M rules) :
    ∀ (branches : List Proof) (bs : List Nat) (nextNode : Nat) (facts : List Fact)
      (env : Nat → M.E) (u : Nat),
      u < nextNode →
      (∀ f ∈ facts, f.bounded nextNode) →
      (∀ f ∈ facts, f.holds M env) →
      ∀ b ∈ bs, M.cls b (env u) →
      checkBranchesCls rules nextNode facts u bs branches = true → False
  | [], [], _, _, _, _, _, _, _, _, hb, _, _ => by simp at hb
  | [], _ :: _, _, _, _, _, _, _, _, _, _, _, h => by simp [checkBranchesCls] at h
  | _ :: _, [], _, _, _, _, _, _, _, _, hb, _, _ => by simp at hb
  | pf :: pfs, b' :: bs, nextNode, facts, env, u, hu, hB, hF, b, hb, hcb, hchk => by
    simp only [checkBranchesCls, Bool.and_eq_true] at hchk
    rcases List.mem_cons.mp hb with rfl | hb'
    · apply checkProofState_sound hM pf nextNode (.cls u b :: facts) env
      · intro g hg; simp at hg; rcases hg with rfl | hg; exact hu; exact hB g hg
      · intro g hg; simp at hg; rcases hg with rfl | hg; exact hcb; exact hF g hg
      · exact hchk.1
    · exact checkBranchesCls_sound hM pfs bs nextNode facts env u hu hB hF b hb' hcb hchk.2

theorem checkBranchesInd_sound {M : Model} {rules : List Rule} (hM : Sat M rules) :
    ∀ (branches : List Proof) (is : List Nat) (nextNode : Nat) (facts : List Fact)
      (env : Nat → M.E) (u : Nat),
      u < nextNode →
      (∀ f ∈ facts, f.bounded nextNode) →
      (∀ f ∈ facts, f.holds M env) →
      ∀ i ∈ is, env u = M.ind i →
      checkBranchesInd rules nextNode facts u is branches = true → False
  | [], [], _, _, _, _, _, _, _, _, hi, _, _ => by simp at hi
  | [], _ :: _, _, _, _, _, _, _, _, _, _, _, h => by simp [checkBranchesInd] at h
  | _ :: _, [], _, _, _, _, _, _, _, _, hi, _, _ => by simp at hi
  | pf :: pfs, i' :: is, nextNode, facts, env, u, hu, hB, hF, i, hi, heq, hchk => by
    simp only [checkBranchesInd, Bool.and_eq_true] at hchk
    rcases List.mem_cons.mp hi with rfl | hi'
    · apply checkProofState_sound hM pf nextNode (.eqInd u i :: facts) env
      · intro g hg; simp at hg; rcases hg with rfl | hg; exact hu; exact hB g hg
      · intro g hg; simp at hg; rcases hg with rfl | hg; exact heq; exact hF g hg
      · exact hchk.1
    · exact checkBranchesInd_sound hM pfs is nextNode facts env u hu hB hF i hi' heq hchk.2

end

/-! ## Top-level soundness theorem -/

/-- A certificate that starts from the pairs breaking a property rule shows there
are no such pairs. -/
theorem checkProp_sound {M : Model} {rules : List Rule} (hM : Sat M rules) {r : PropRule}
    {pf : Proof} (h : checkProofState rules (initPropState r).1 (initPropState r).2 pf = true) :
    r.holds M := by
  -- the nodes 0, 1, 2 of the initial state, read as three things of the model
  have key : ∀ x y z : M.E, (∀ f ∈ (initPropState r).2,
      f.holds M (fun k => if k = 0 then x else if k = 1 then y else z)) → False := by
    intro x y z hF
    refine checkProofState_sound hM pf _ _ _ ?_ hF h
    cases r <;> simp [initPropState, Fact.bounded]
  cases r with
  | dom p a =>
    intro x y hxy
    refine Classical.byContradiction fun hn => key x y y ?_
    simpa [initPropState, Fact.holds] using And.intro hxy hn
  | rng p a =>
    intro x y hxy
    refine Classical.byContradiction fun hn => key x y y ?_
    simpa [initPropState, Fact.holds] using And.intro hxy hn
  | subProp p q =>
    intro x y hxy
    refine Classical.byContradiction fun hn => key x y y ?_
    simpa [initPropState, Fact.holds] using And.intro hxy hn
  | func p =>
    intro x y z hxy hxz
    refine Classical.byContradiction fun hn => key x y z ?_
    simpa [initPropState, Fact.holds] using And.intro hxy (And.intro hxz hn)
  | invFunc p =>
    intro x y z hxz hyz
    refine Classical.byContradiction fun hn => key x y z ?_
    simpa [initPropState, Fact.holds] using And.intro hxz (And.intro hyz hn)
  | symm p =>
    intro x y hxy
    refine Classical.byContradiction fun hn => key x y y ?_
    simpa [initPropState, Fact.holds] using And.intro hxy hn
  | trans p =>
    intro x y z hxy hyz
    refine Classical.byContradiction fun hn => key x y z ?_
    simpa [initPropState, Fact.holds] using And.intro hxy (And.intro hyz hn)
  | irrefl p =>
    intro x hxx
    refine key x x x ?_
    simpa [initPropState, Fact.holds] using hxx
  | disjProp p q =>
    intro x y hxy hq
    refine key x y y ?_
    simpa [initPropState, Fact.holds] using And.intro hxy hq
  | unusable p =>
    intro x y hxy
    refine key x y y ?_
    simpa [initPropState, Fact.holds] using hxy

/-- If `checkProof rules c pf = true`, then `c` holds in every model of `rules`.
Uses only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). -/
theorem checkProof_sound {rules : List Rule} {c : Claim} {pf : Proof}
    (h : checkProof rules c pf = true) : Entails rules c := by
  intro M hM
  cases c with
  | sub a b =>
    intro x ha
    apply Classical.byContradiction
    intro hnb
    apply checkProofState_sound hM pf 1 [.cls 0 a, .negCls 0 b] (fun _ => x)
    · intro g hg; simp at hg; rcases hg with rfl | rfl <;> simp [Fact.bounded]
    · intro g hg; simp at hg; rcases hg with rfl | rfl
      · exact ha
      · exact hnb
    · simpa [checkProof, initClaimState] using h
  | disj a b =>
    intro x ha hb
    apply checkProofState_sound hM pf 1 [.cls 0 a, .cls 0 b] (fun _ => x)
    · intro g hg; simp at hg; rcases hg with rfl | rfl <;> simp [Fact.bounded]
    · intro g hg; simp at hg; rcases hg with rfl | rfl
      · exact ha
      · exact hb
    · simpa [checkProof, initClaimState] using h
  | empty a =>
    intro x ha
    apply checkProofState_sound hM pf 1 [.cls 0 a] (fun _ => x)
    · intro g hg; simp at hg; rcases hg with rfl; simp [Fact.bounded]
    · intro g hg; simp at hg; rcases hg with rfl; exact ha
    · simpa [checkProof, initClaimState] using h
  | prop r => exact checkProp_sound hM (by simpa [checkProof, initClaimState] using h)
  | incons =>
    apply checkProofState_sound hM pf 0 [] (fun _ => M.lit "")
    · intro g hg; simp at hg
    · intro g hg; simp at hg
    · simpa [checkProof, initClaimState] using h

end MetaOntology
