import MetaOntology.Logic.Judge

/-!
# Lemmas behind the judge

Soundness of derivation (every derived atom holds in every model), soundness of
the finite model checker, and the fixpoint property of `reach` used to show that
core claims are always decided.
-/

namespace MetaOntology

/-! ## `dedup` -/

theorem mem_dedup {α} [DecidableEq α] {x : α} : ∀ {l : List α}, x ∈ dedup l ↔ x ∈ l
  | [] => by simp [dedup]
  | a :: l => by
    have ih := @mem_dedup α _ x l
    by_cases h : a ∈ dedup l
    · simp only [dedup, h, ite_true, ih, List.mem_cons]
      constructor
      · intro hx; exact Or.inr hx
      · intro hx; rcases hx with rfl | hx
        · exact ih.mp h
        · exact hx
    · simp only [dedup, h, ite_false, List.mem_cons, ih]

theorem nodup_dedup {α} [DecidableEq α] : ∀ (l : List α), (dedup l).Nodup
  | [] => by simp [dedup]
  | a :: l => by
    by_cases h : a ∈ dedup l
    · simp only [dedup, h, ite_true]; exact nodup_dedup l
    · simp only [dedup, h, ite_false]
      exact List.nodup_cons.mpr ⟨h, nodup_dedup l⟩

/-! ## Reachability -/

theorem mem_step {E : List (Nat × Nat)} {S : List Nat} {s : Nat} :
    s ∈ step E S ↔ ∃ e ∈ E, e.1 ∈ S ∧ e.2 ∉ S ∧ e.2 = s := by
  simp only [step, mem_dedup, List.mem_map, List.mem_filter, Bool.and_eq_true,
    decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · rintro ⟨e, ⟨he, h1, h2⟩, rfl⟩; exact ⟨e, he, h1, h2, rfl⟩
  · rintro ⟨e, he, h1, h2, rfl⟩; exact ⟨e, ⟨he, h1, h2⟩, rfl⟩

/-- Everything reached satisfies any predicate that the seeds satisfy and that
every step preserves. -/
theorem reachF_sound (P : Nat → Prop) (E : List (Nat × Nat))
    (hE : ∀ e ∈ E, P e.1 → P e.2) :
    ∀ (k : Nat) (S : List Nat), (∀ s ∈ S, P s) → ∀ s ∈ reachF E k S, P s
  | 0, S, hS => by simpa [reachF] using hS
  | k + 1, S, hS => by
    simp only [reachF]
    split
    · exact hS
    · apply reachF_sound P E hE k
      intro s hs
      rcases List.mem_append.mp hs with hs | hs
      · exact hS s hs
      · obtain ⟨e, he, h1, _, rfl⟩ := mem_step.mp hs
        exact hE e he (hS _ h1)

theorem reach_sound (P : Nat → Prop) (E : List (Nat × Nat)) (S : List Nat)
    (hE : ∀ e ∈ E, P e.1 → P e.2) (hS : ∀ s ∈ S, P s) : ∀ s ∈ reach E S, P s := by
  apply reachF_sound P E hE
  intro s hs; exact hS s (mem_dedup.mp hs)

theorem subset_reachF (E : List (Nat × Nat)) :
    ∀ (k : Nat) (S : List Nat), ∀ s ∈ S, s ∈ reachF E k S
  | 0, S, s, hs => by simpa [reachF] using hs
  | k + 1, S, s, hs => by
    simp only [reachF]
    split
    · exact hs
    · exact subset_reachF E k _ s (List.mem_append_left _ hs)

theorem mem_reach_of_mem {E : List (Nat × Nat)} {S : List Nat} {s : Nat} (h : s ∈ S) :
    s ∈ reach E S := subset_reachF E _ _ s (mem_dedup.mpr h)

/-- With enough fuel, `reachF` stops at a set closed under every step. -/
theorem reachF_closed (E : List (Nat × Nat)) (U : List Nat) (hU : ∀ e ∈ E, e.2 ∈ U) :
    ∀ (k : Nat) (S : List Nat), S.Nodup → (∀ s ∈ S, s ∈ U) → U.length < k + S.length →
      ∀ e ∈ E, e.1 ∈ reachF E k S → e.2 ∈ reachF E k S
  | 0, S, hnd, hsub, hlen => by
    have := List.Nodup.length_le_of_subset hnd (fun s hs => hsub s hs)
    omega
  | k + 1, S, hnd, hsub, hlen => by
    simp only [reachF]
    split
    · rename_i hnil
      intro e he h1
      by_cases h2 : e.2 ∈ S
      · exact h2
      · have : e.2 ∈ step E S := mem_step.mpr ⟨e, he, h1, h2, rfl⟩
        rw [hnil] at this; simp at this
    · rename_i hne
      apply reachF_closed E U hU k
      · rw [List.nodup_append]
        refine ⟨hnd, nodup_dedup _, ?_⟩
        intro a ha b hb hab
        subst hab
        obtain ⟨e, _, _, h2, rfl⟩ := mem_step.mp hb
        exact h2 ha
      · intro s hs
        rcases List.mem_append.mp hs with hs | hs
        · exact hsub s hs
        · obtain ⟨e, he, _, _, rfl⟩ := mem_step.mp hs
          exact hU e he
      · have : 0 < (step E S).length := by
          cases h : step E S with
          | nil => exact absurd h hne
          | cons _ _ => simp
        simp only [List.length_append]
        omega

theorem reach_closed (E : List (Nat × Nat)) (S : List Nat) :
    ∀ e ∈ E, e.1 ∈ reach E S → e.2 ∈ reach E S := by
  apply reachF_closed E (dedup S ++ E.map Prod.snd)
  · intro e he; exact List.mem_append_right _ (List.mem_map.mpr ⟨e, he, rfl⟩)
  · exact nodup_dedup S
  · intro s hs; exact List.mem_append_left _ hs
  · simp only [List.length_append, List.length_map]; omega

/-! ## Atoms -/

/-- The meaning of an atom for one thing `x`. -/
def atomHolds (M : Model) (x : M.E) (k : Nat) : Prop :=
  if k % 3 = 0 then M.cls (k / 3) x
  else if k % 3 = 1 then ∃ y, M.rel (k / 3) x y
  else ∃ y, M.rel (k / 3) y x

theorem atom_C {M : Model} {x : M.E} {a : Nat} : atomHolds M x (3 * a) ↔ M.cls a x := by
  have h1 : (3 * a) % 3 = 0 := by omega
  have h2 : (3 * a) / 3 = a := by omega
  simp [atomHolds, h1, h2]

theorem atom_H {M : Model} {x : M.E} {p : Nat} :
    atomHolds M x (3 * p + 1) ↔ ∃ y, M.rel p x y := by
  have h1 : (3 * p + 1) % 3 = 1 := by omega
  have h2 : (3 * p + 1) / 3 = p := by omega
  simp [atomHolds, h1, h2]

theorem atom_I {M : Model} {x : M.E} {p : Nat} :
    atomHolds M x (3 * p + 2) ↔ ∃ y, M.rel p y x := by
  have h1 : (3 * p + 2) % 3 = 2 := by omega
  have h2 : (3 * p + 2) / 3 = p := by omega
  simp [atomHolds, h1, h2]

theorem edgesOf_sound {M : Model} {x : M.E} {r : Rule} (hr : r.holds M) :
    ∀ e ∈ edgesOf r, atomHolds M x e.1 → atomHolds M x e.2 := by
  intro e he h
  cases r with
  | sub a b =>
    simp [edgesOf] at he; subst he
    exact atom_C.mpr (hr x (atom_C.mp h))
  | defn a b p v =>
    simp [edgesOf] at he
    rcases he with rfl | rfl
    · exact atom_C.mpr ((hr x).mp (atom_C.mp h)).1
    · exact atom_H.mpr ⟨_, ((hr x).mp (atom_C.mp h)).2⟩
  | minCard a p n =>
    simp only [edgesOf] at he
    split at he
    · simp at he; subst he
      obtain ⟨l, _, hlen, hall⟩ := hr x (atom_C.mp h)
      cases l with
      | nil => simp at hlen; omega
      | cons y _ => exact atom_H.mpr ⟨y, hall y (by simp)⟩
    · simp at he
  | subProp p q =>
    simp [edgesOf] at he
    rcases he with rfl | rfl
    · obtain ⟨y, hy⟩ := atom_H.mp h; exact atom_H.mpr ⟨y, hr x y hy⟩
    · obtain ⟨y, hy⟩ := atom_I.mp h; exact atom_I.mpr ⟨y, hr y x hy⟩
  | dom p a =>
    simp [edgesOf] at he; subst he
    obtain ⟨y, hy⟩ := atom_H.mp h; exact atom_C.mpr (hr x y hy)
  | rng p a =>
    simp [edgesOf] at he; subst he
    obtain ⟨y, hy⟩ := atom_I.mp h; exact atom_C.mpr (hr y x hy)
  | domAny p as =>
    match as, he, hr with
    | [a], he, hr =>
      simp [edgesOf] at he; subst he
      obtain ⟨y, hy⟩ := atom_H.mp h
      obtain ⟨a', ha', hc⟩ := hr x y hy
      simp at ha'; subst ha'; exact atom_C.mpr hc
    | [], he, _ => simp [edgesOf] at he
    | _ :: _ :: _, he, _ => simp [edgesOf] at he
  | rngAny p as =>
    match as, he, hr with
    | [a], he, hr =>
      simp [edgesOf] at he; subst he
      obtain ⟨y, hy⟩ := atom_I.mp h
      obtain ⟨a', ha', hc⟩ := hr y x hy
      simp at ha'; subst ha'; exact atom_C.mpr hc
    | [], he, _ => simp [edgesOf] at he
    | _ :: _ :: _, he, _ => simp [edgesOf] at he
  | someVal a p d =>
    simp [edgesOf] at he; subst he
    obtain ⟨y, hy, _⟩ := hr x (atom_C.mp h)
    exact atom_H.mpr ⟨y, hy⟩
  | disj | maxCard | enum | key | irrefl | unit | sameUnit | overlap | isA | notA | edge | attr
  | allVal | inter =>
    simp [edgesOf] at he

theorem ruleEdges_sound {M : Model} {rules : List Rule} (hM : Sat M rules) (x : M.E) :
    ∀ e ∈ ruleEdges rules, atomHolds M x e.1 → atomHolds M x e.2 := by
  intro e he
  obtain ⟨r, hr, he⟩ := List.mem_flatMap.mp he
  exact edgesOf_sound (hM r hr) e he

/-- Every atom reached from atoms that hold also holds. -/
theorem reach_holds {M : Model} {rules : List Rule} (hM : Sat M rules) (x : M.E)
    (S : List Nat) (hS : ∀ s ∈ S, atomHolds M x s) :
    ∀ s ∈ reach (ruleEdges rules) S, atomHolds M x s :=
  reach_sound (atomHolds M x) _ S (ruleEdges_sound hM x) hS

/-! ## Several-premise steps -/

theorem mem_hornStep {H : List (List Nat × Nat)} {S : List Nat} {s : Nat}
    (hs : s ∈ hornStep H S) : ∃ h ∈ H, (∀ b ∈ h.1, b ∈ S) ∧ h.2 = s := by
  simp only [hornStep, mem_dedup, List.mem_map, List.mem_filter, Bool.and_eq_true,
    List.all_eq_true, decide_eq_true_eq] at hs
  obtain ⟨h, ⟨hH, hall, _⟩, rfl⟩ := hs
  exact ⟨h, hH, hall, rfl⟩

theorem hornStep_holds {M : Model} {rules : List Rule} (hM : Sat M rules) (x : M.E)
    (S : List Nat) (hS : ∀ s ∈ S, atomHolds M x s) :
    ∀ s ∈ hornStep (ruleHorn rules) S, atomHolds M x s := by
  intro s hs
  obtain ⟨h, hH, hall, rfl⟩ := mem_hornStep hs
  obtain ⟨r, hr, hh⟩ := List.mem_flatMap.mp hH
  cases r with
  | inter a bs =>
    simp only [hornOf, List.mem_singleton] at hh
    subst hh
    apply atom_C.mpr
    apply hM _ hr x
    intro b hb
    exact atom_C.mp (hS _ (hall _ (List.mem_map.mpr ⟨b, hb, rfl⟩)))
  | _ => simp [hornOf] at hh

theorem closeF_holds {M : Model} {rules : List Rule} (hM : Sat M rules) (x : M.E) :
    ∀ (k : Nat) (S : List Nat), (∀ s ∈ S, atomHolds M x s) →
      ∀ s ∈ closeF (ruleEdges rules) (ruleHorn rules) k S, atomHolds M x s
  | 0, S, hS => by simp only [closeF]; exact reach_holds hM x S hS
  | k + 1, S, hS => by
    have hT := reach_holds hM x S hS
    simp only [closeF]
    split
    · exact hT
    · apply closeF_holds hM x k
      intro s hs
      rcases List.mem_append.mp hs with hs | hs
      · exact hT s hs
      · exact hornStep_holds hM x _ hT s hs

/-- Every atom of the closure of atoms that hold also holds. -/
theorem closure_holds {M : Model} {rules : List Rule} (hM : Sat M rules) (x : M.E)
    (S : List Nat) (hS : ∀ s ∈ S, atomHolds M x s) :
    ∀ s ∈ closure rules S, atomHolds M x s :=
  closeF_holds hM x _ S hS

theorem ruleHorn_core {rules : List Rule} (hcore : ∀ r ∈ rules, r.isCore = true) :
    ruleHorn rules = [] := by
  simp only [ruleHorn, List.flatMap_eq_nil_iff]
  intro r hr
  have := hcore r hr
  cases r <;> simp_all [Rule.isCore, hornOf]

/-- On core rules the closure is plain reachability. -/
theorem closure_core {rules : List Rule} (hcore : ∀ r ∈ rules, r.isCore = true) (S : List Nat) :
    closure rules S = reach (ruleEdges rules) S := by
  simp [closure, ruleHorn_core hcore, closeF]

/-! ## Required values -/

theorem propUp_sound {M : Model} {rules : List Rule} (hM : Sat M rules) (p : Nat) :
    ∀ q ∈ propUp rules p, ∀ x y, M.rel p x y → M.rel q x y := by
  apply reach_sound (fun q => ∀ x y, M.rel p x y → M.rel q x y)
  · intro e he h1 x y hxy
    obtain ⟨r, hr, he⟩ := List.mem_flatMap.mp he
    cases r with
    | subProp a b =>
      simp only [List.mem_singleton] at he
      subst he
      exact hM _ hr x y (h1 x y hxy)
    | _ => simp at he
  · intro s hs
    simp only [List.mem_singleton] at hs
    subst hs
    exact fun x y h => h

theorem needs_sound {M : Model} {rules : List Rule} (hM : Sat M rules) (x : M.E)
    (T : List Nat) (hT : ∀ s ∈ T, atomHolds M x s) :
    ∀ n ∈ needs rules T, ∃ y, M.rel n.1 x y ∧ ∀ d ∈ n.2, M.cls d y := by
  intro n hn
  obtain ⟨r, hr, hn⟩ := List.mem_flatMap.mp hn
  cases r with
  | someVal a p d =>
    simp only at hn
    split at hn
    · rename_i ha
      simp only [List.mem_singleton] at hn
      subst hn
      obtain ⟨y, hy, hd⟩ := hM _ hr x (atom_C.mp (hT _ ha))
      exact ⟨y, hy, by simpa using hd⟩
    · simp at hn
  | minCard a p k =>
    simp only at hn
    split at hn
    · rename_i ha
      simp only [List.mem_singleton] at hn
      subst hn
      obtain ⟨l, _, hlen, hall⟩ := hM _ hr x (atom_C.mp (hT _ ha.1))
      cases l with
      | nil => simp at hlen; omega
      | cons y _ => exact ⟨y, hall y (by simp), by simp⟩
    · simp at hn
  | _ => simp at hn

theorem valSeeds_holds {M : Model} {rules : List Rule} (hM : Sat M rules) (x y : M.E)
    (T : List Nat) (hT : ∀ s ∈ T, atomHolds M x s) (p : Nat) (ds : List Nat)
    (hxy : M.rel p x y) (hds : ∀ d ∈ ds, M.cls d y) :
    ∀ s ∈ valSeeds rules T p ds, atomHolds M y s := by
  intro s hs
  simp only [valSeeds, List.mem_cons, List.mem_append, List.mem_map, List.mem_flatMap] at hs
  rcases hs with rfl | ⟨d, hd, rfl⟩ | ⟨r, hr, hs⟩
  · exact atom_I.mpr ⟨x, hxy⟩
  · exact atom_C.mpr (hds d hd)
  · cases r with
    | allVal b q e =>
      simp only at hs
      split at hs
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        simp only [List.mem_singleton] at hs
        subst hs
        exact atom_C.mpr (hM _ hr x y (atom_C.mp (hT _ hc.1)) (propUp_sound hM p q hc.2 x y hxy))
      · simp at hs
    | _ => simp at hs

theorem needs_core {rules : List Rule} (hcore : ∀ r ∈ rules, r.isCore = true) (T : List Nat) :
    needs rules T = [] := by
  simp only [needs, List.flatMap_eq_nil_iff]
  intro r hr
  have := hcore r hr
  cases r <;> simp_all [Rule.isCore]

/-! ## Contradictions -/

theorem clashC_sound {M : Model} {rules : List Rule} (hM : Sat M rules) (x : M.E)
    (S : List Nat) (hS : ∀ s ∈ S, atomHolds M x s) (h : clashC rules S = true) : False := by
  simp only [clashC, List.any_eq_true] at h
  obtain ⟨r, hr, h⟩ := h
  cases r with
  | disj a b =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact hM _ hr x (atom_C.mp (hS _ h.1)) (atom_C.mp (hS _ h.2))
  | minCard a p n =>
    simp only [List.any_eq_true] at h
    obtain ⟨r', hr', h⟩ := h
    cases r' with
    | maxCard b q m =>
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at h
      obtain ⟨⟨⟨hmn, ha⟩, hb⟩, hpq⟩ := h
      obtain ⟨l, hnd, hlen, hall⟩ := hM _ hr x (atom_C.mp (hS _ ha))
      have hq : ∀ y ∈ l, M.rel q x y := by
        rcases hpq with rfl | ⟨r'', hr'', h''⟩
        · exact hall
        · cases r'' with
          | subProp p' q' =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h''
            obtain ⟨rfl, rfl⟩ := h''
            intro y hy; exact hM _ hr'' x y (hall y hy)
          | _ => simp at h''
      have := hM _ hr' x (atom_C.mp (hS _ hb)) l hnd hq
      omega
    | _ => simp at h
  | _ => simp at h

/-- A contradiction in a thing or in a value it must have means the thing
does not exist. -/
theorem clashX_sound {M : Model} {rules : List Rule} (hM : Sat M rules) :
    ∀ (k : Nat) (x : M.E) (T : List Nat), (∀ s ∈ T, atomHolds M x s) →
      clashX rules k T = true → False
  | 0, x, T, hT, h => clashC_sound hM x T hT h
  | k + 1, x, T, hT, h => by
    simp only [clashX, Bool.or_eq_true, List.any_eq_true] at h
    rcases h with h | ⟨n, hn, h⟩
    · exact clashC_sound hM x T hT h
    · obtain ⟨y, hxy, hds⟩ := needs_sound hM x T hT n hn
      exact clashX_sound hM k y _
        (closure_holds hM y _ (valSeeds_holds hM x y T hT n.1 n.2 hxy hds)) h

theorem clashW_sound {M : Model} {rules : List Rule} (hM : Sat M rules) (x : M.E)
    (T : List Nat) (hT : ∀ s ∈ T, atomHolds M x s) (h : clashW rules T = true) : False :=
  clashX_sound hM _ x T hT h

theorem clashX_core {rules : List Rule} (hcore : ∀ r ∈ rules, r.isCore = true) :
    ∀ (k : Nat) (T : List Nat), clashX rules k T = clashC rules T
  | 0, _ => rfl
  | _ + 1, T => by simp [clashX, needs_core hcore]

theorem clashW_core {rules : List Rule} (hcore : ∀ r ∈ rules, r.isCore = true) (T : List Nat) :
    clashW rules T = clashC rules T := clashX_core hcore _ T

/-- Atoms the facts give an individual hold for it. -/
theorem seedsInd_holds {M : Model} {rules : List Rule} (hM : Sat M rules) (i : Nat) :
    ∀ s ∈ seedsInd rules i, atomHolds M (M.ind i) s := by
  intro s hs
  obtain ⟨r, hr, hs⟩ := List.mem_flatMap.mp hs
  cases r with
  | isA j a =>
    by_cases hji : j = i
    · subst hji; simp at hs; subst hs; exact atom_C.mpr (hM _ hr)
    · simp [hji] at hs
  | edge p j k =>
    simp only [List.mem_append] at hs
    rcases hs with hs | hs
    · by_cases hji : j = i
      · subst hji; simp at hs; subst hs; exact atom_H.mpr ⟨_, hM _ hr⟩
      · simp [hji] at hs
    · by_cases hki : k = i
      · subst hki; simp at hs; subst hs; exact atom_I.mpr ⟨_, hM _ hr⟩
      · simp [hki] at hs
  | attr p j v =>
    by_cases hji : j = i
    · subst hji; simp at hs; subst hs; exact atom_H.mpr ⟨_, hM _ hr⟩
    · simp [hji] at hs
  | _ => simp at hs

theorem clashFact_sound {M : Model} {rules : List Rule} (hM : Sat M rules) (i : Nat)
    (S : List Nat) (hS : ∀ s ∈ S, atomHolds M (M.ind i) s) (h : clashFact rules i S = true) :
    False := by
  simp only [clashFact, List.any_eq_true] at h
  obtain ⟨r, hr, h⟩ := h
  cases r with
  | notA j a =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, ha⟩ := h
    exact hM _ hr (atom_C.mp (hS _ ha))
  | attr p j v =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
    obtain ⟨rfl, r', hr', h'⟩ := h
    cases r' with
    | enum q vals =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
        decide_eq_false_iff_not] at h'
      obtain ⟨rfl, hv⟩ := h'
      obtain ⟨v', hv', heq⟩ := hM _ hr' _ _ (hM _ hr)
      have := M.lit_inj _ _ heq
      subst this; exact hv hv'
    | _ => simp at h'
  | edge p j k =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
    obtain ⟨⟨rfl, rfl⟩, r', hr', h'⟩ := h
    cases r' with
    | irrefl q =>
      simp only [decide_eq_true_eq] at h'; subst h'
      exact hM _ hr' _ (hM _ hr)
    | _ => simp at h'
  | _ => simp at h

theorem unitClash_sound {M : Model} {rules : List Rule} (hM : Sat M rules)
    (h : unitClash rules = true) : False := by
  simp only [unitClash, List.any_eq_true] at h
  obtain ⟨r, hr, h⟩ := h
  cases r with
  | unit p u =>
    simp only [List.any_eq_true] at h
    obtain ⟨r', hr', h'⟩ := h
    cases r' with
    | unit q v =>
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        decide_eq_true_eq] at h'
      obtain ⟨huv, hq⟩ := h'
      have hsame : ∀ s ∈ reach (unitEdges rules) [p], M.unitOf s = M.unitOf p := by
        apply reach_sound
        · intro e he h1
          obtain ⟨r'', hr'', he⟩ := List.mem_flatMap.mp he
          cases r'' with
          | sameUnit a b =>
            have hab : M.unitOf a = M.unitOf b := hM _ hr''
            simp at he
            rcases he with rfl | rfl
            · simp only at h1 ⊢; rw [← hab]; exact h1
            · simp only at h1 ⊢; rw [hab]; exact h1
          | _ => simp at he
        · intro s hs; simp at hs; subst hs; rfl
      have h1 : M.unitOf p = u := hM _ hr
      have h2 : M.unitOf q = v := hM _ hr'
      have := hsame q hq
      exact huv (h1 ▸ h2 ▸ this.symm)
    | _ => simp at h'
  | _ => simp at h

theorem individuals_ok : True := trivial

/-- A contradiction found by derivation means there is no model. -/
theorem inconsB_sound {M : Model} {rules : List Rule} (hM : Sat M rules)
    (h : inconsB rules = true) : False := by
  simp only [inconsB, Bool.or_eq_true, List.any_eq_true] at h
  rcases h with (h | ⟨i, _, h⟩) | ⟨r, hr, h⟩
  · exact unitClash_sound hM h
  · have hS := closure_holds hM (M.ind i) _ (seedsInd_holds hM i)
    rcases h with h | h
    · exact clashW_sound hM _ _ hS h
    · exact clashFact_sound hM i _ hS h
  · cases r with
    | overlap a b =>
      obtain ⟨x, ha, hb⟩ := hM _ hr
      have hS := closure_holds hM x [3 * a, 3 * b] (by
        intro s hs; simp at hs
        rcases hs with rfl | rfl
        · exact atom_C.mpr ha
        · exact atom_C.mpr hb)
      exact clashW_sound hM x _ hS h
    | _ => simp at h

/-- Derivation is sound: a derived claim holds in every model. -/
theorem derives_sound {rules : List Rule} {c : Claim} (h : derives rules c = true) :
    Entails rules c := by
  intro M hM
  simp only [derives, Bool.or_eq_true] at h
  rcases h with h | h
  · exact (inconsB_sound hM h).elim
  cases c with
  | sub a b =>
    intro x hx
    have hS := closure_holds hM x [3 * a] (by intro s hs; simp at hs; subst hs; exact atom_C.mpr hx)
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · exact atom_C.mp (hS _ h)
    · exact (clashW_sound hM x _ hS h).elim
  | disj a b =>
    intro x ha hb
    have hS := closure_holds hM x [3 * a, 3 * b] (by
      intro s hs; simp at hs
      rcases hs with rfl | rfl
      · exact atom_C.mpr ha
      · exact atom_C.mpr hb)
    exact clashW_sound hM x _ hS h
  | empty a =>
    intro x ha
    have hS := closure_holds hM x [3 * a] (by intro s hs; simp at hs; subst hs; exact atom_C.mpr ha)
    exact clashW_sound hM x _ hS h
  | incons => simp at h

/-! ## The finite model checker -/

theorem mem_succ {m : FinModel} {p : Nat} {x y : Elt} :
    y ∈ m.succ p x ↔ (p, x, y) ∈ m.rel := by
  simp only [FinModel.succ, mem_dedup, List.mem_filterMap]
  constructor
  · rintro ⟨e, he, h⟩
    split at h
    · rename_i hc; obtain ⟨rfl, rfl⟩ := hc; cases h; exact he
    · simp at h
  · intro h; exact ⟨(p, x, y), h, by simp⟩

theorem nodup_succ {m : FinModel} {p : Nat} {x : Elt} : (m.succ p x).Nodup := nodup_dedup _

@[simp] theorem toModel_cls {m : FinModel} {a : Nat} {x : Elt} :
    m.toModel.cls a x ↔ (a, x) ∈ m.cls := Iff.rfl
@[simp] theorem toModel_rel {m : FinModel} {p : Nat} {x y : Elt} :
    m.toModel.rel p x y ↔ (p, x, y) ∈ m.rel := Iff.rfl
@[simp] theorem toModel_ind {m : FinModel} {i : Nat} : m.toModel.ind i = m.ind i := rfl
@[simp] theorem toModel_lit {m : FinModel} {v : String} : m.toModel.lit v = Elt.val v := rfl
@[simp] theorem toModel_unitOf {m : FinModel} {p : Nat} : m.toModel.unitOf p = m.unitOf p := rfl

theorem checkRule_sound {m : FinModel} {r : Rule} (h : m.checkRule r = true) :
    r.holds m.toModel := by
  cases r with
  | sub a b =>
    intro x hx
    simp only [FinModel.checkRule, List.all_eq_true] at h
    have := h _ hx; simp at this; exact this
  | disj a b =>
    intro x ha hb
    simp only [FinModel.checkRule, List.all_eq_true] at h
    have := h _ ha; simp at this; exact this hb
  | subProp p q =>
    intro x y hxy
    simp only [FinModel.checkRule, List.all_eq_true] at h
    have := h _ hxy; simp at this; exact this
  | dom p a =>
    intro x y hxy
    simp only [FinModel.checkRule, List.all_eq_true] at h
    have := h _ hxy; simp at this; exact this
  | rng p a =>
    intro x y hxy
    simp only [FinModel.checkRule, List.all_eq_true] at h
    have := h _ hxy; simp at this; exact this
  | domAny p as =>
    intro x y hxy
    simp only [FinModel.checkRule, List.all_eq_true] at h
    have := h _ hxy; simp at this
    obtain ⟨a, ha, hc⟩ := this; exact ⟨a, ha, hc⟩
  | rngAny p as =>
    intro x y hxy
    simp only [FinModel.checkRule, List.all_eq_true] at h
    have := h _ hxy; simp at this
    obtain ⟨a, ha, hc⟩ := this; exact ⟨a, ha, hc⟩
  | minCard a p n =>
    intro x hx
    simp only [FinModel.checkRule, List.all_eq_true] at h
    have := h _ hx; simp at this
    exact ⟨m.succ p x, nodup_succ, this, fun y hy => mem_succ.mp hy⟩
  | maxCard a p n =>
    intro x hx l hnd hall
    simp only [FinModel.checkRule, List.all_eq_true] at h
    have h1 := h _ hx; simp at h1
    have hsub : ∀ y ∈ l, y ∈ m.succ p x := fun y hy => mem_succ.mpr (hall y hy)
    have h2 := @List.Nodup.length_le_of_subset Elt l (m.succ p x) hnd hsub
    exact Nat.le_trans h2 h1
  | enum p vals =>
    intro x y hxy
    simp only [FinModel.checkRule, List.all_eq_true] at h
    have := h _ hxy; simp at this
    obtain ⟨v, hv, rfl⟩ := this; exact ⟨v, hv, rfl⟩
  | key a p =>
    intro x x' y hx hx' hxy hx'y
    simp only [FinModel.checkRule, List.all_eq_true] at h
    have h1 := h _ hxy
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
      not_true, false_or, List.all_eq_true] at h1
    rcases h1 with h1 | h1
    · exact absurd hx h1
    · have h2 := h1 _ hx'y
      simp at h2
      rcases h2 with (h2 | h2) | h2
      · exact absurd rfl h2
      · exact absurd hx' h2
      · exact h2.symm
  | irrefl p =>
    intro x hxx
    simp only [FinModel.checkRule, List.all_eq_true] at h
    have := h _ hxx; simp at this
    exact this rfl
  | defn a b p v =>
    intro x
    simp only [FinModel.checkRule, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    constructor
    · intro hx; have := h1 _ hx; simp at this; exact this
    · rintro ⟨hb, hv⟩; have := h2 _ hb; simp at this
      rcases this with h | h
      · exact absurd hv h
      · exact h
  | unit p u =>
    simp [FinModel.checkRule] at h; exact h
  | sameUnit p q =>
    simp [FinModel.checkRule] at h; exact h
  | overlap a b =>
    simp only [FinModel.checkRule, List.any_eq_true] at h
    obtain ⟨e, he, h⟩ := h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, hb⟩ := h
    exact ⟨e.2, he, hb⟩
  | isA i a =>
    simp [FinModel.checkRule] at h; exact h
  | notA i a =>
    simp [FinModel.checkRule] at h; exact h
  | edge p i j =>
    simp [FinModel.checkRule] at h; exact h
  | attr p i v =>
    simp [FinModel.checkRule] at h; exact h
  | someVal a p d =>
    intro x hx
    simp only [FinModel.checkRule, List.all_eq_true] at h
    have h1 := h _ hx
    simp at h1
    obtain ⟨_, _, y, hr, ⟨rfl, rfl⟩, hd⟩ := h1
    exact ⟨y, hr, hd⟩
  | allVal a p d =>
    intro x y hx hxy
    simp only [FinModel.checkRule, List.all_eq_true] at h
    have h1 := h _ hx
    simp only [decide_true, Bool.not_true, Bool.false_or, List.all_eq_true] at h1
    have h2 := h1 _ hxy
    simp at h2
    rcases h2 with h2 | h2
    · exact absurd rfl h2
    · exact h2
  | inter a bs =>
    intro x hx
    cases bs with
    | nil => simp [FinModel.checkRule] at h
    | cons b rest =>
      simp only [FinModel.checkRule, List.all_eq_true] at h
      have h1 := h _ (hx b (by simp))
      simp at h1
      rcases h1 with ⟨c, hc, hn⟩ | h1
      · exact absurd (hx c (List.mem_cons_of_mem _ hc)) hn
      · exact h1

theorem checkAll_sound {m : FinModel} {rules : List Rule} (h : m.checkAll rules = true) :
    Sat m.toModel rules := by
  intro r hr
  simp only [FinModel.checkAll, List.all_eq_true] at h
  exact checkRule_sound (h r hr)

theorem violates_sound {m : FinModel} {c : Claim} (h : m.violates c = true) :
    ¬ c.holds m.toModel := by
  cases c with
  | sub a b =>
    simp only [FinModel.violates, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true', decide_eq_false_iff_not] at h
    obtain ⟨e, he, rfl, hb⟩ := h
    intro hc; exact hb (hc e.2 he)
  | disj a b =>
    simp only [FinModel.violates, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨e, he, rfl, hb⟩ := h
    intro hc; exact hc e.2 he hb
  | empty a =>
    simp only [FinModel.violates, List.any_eq_true, decide_eq_true_eq] at h
    obtain ⟨e, he, rfl⟩ := h
    intro hc; exact hc e.2 he
  | incons => intro hc; exact hc

theorem tryModel_refuted {rules : List Rule} {c : Claim} {m m' : FinModel}
    (h : tryModel rules c m = .refuted m') :
    Sat m'.toModel rules ∧ ¬ c.holds m'.toModel := by
  simp only [tryModel] at h
  split at h
  · rename_i hc
    cases h
    simp only [Bool.and_eq_true] at hc
    exact ⟨checkAll_sound hc.1, violates_sound hc.2⟩
  · cases h

/-! ## Core rules: the one-thing countermodel works -/

theorem mem_classesOf {S : List Nat} {a : Nat} : a ∈ classesOf S ↔ 3 * a ∈ S := by
  simp only [classesOf, List.mem_filterMap]
  constructor
  · rintro ⟨k, hk, h⟩
    split at h
    · rename_i hk3; cases h
      have : 3 * (k / 3) = k := by omega
      rw [this]; exact hk
    · cases h
  · intro h
    refine ⟨3 * a, h, ?_⟩
    have h1 : (3 * a) % 3 = 0 := by omega
    have h2 : (3 * a) / 3 = a := by omega
    simp [h1, h2]

theorem coreModel_cls {rules : List Rule} {c : Claim} {a : Nat} {x : Elt} :
    (a, x) ∈ (coreModel rules c).cls ↔
      x = .node 0 ∧ 3 * a ∈ reach (ruleEdges rules) c.seeds := by
  simp only [coreModel, List.mem_map, Prod.mk.injEq, mem_classesOf]
  constructor
  · rintro ⟨a', ha', rfl, rfl⟩; exact ⟨rfl, ha'⟩
  · rintro ⟨rfl, ha⟩; exact ⟨a, ha, rfl, rfl⟩

theorem coreModel_check {rules : List Rule} {c : Claim}
    (hcore : ∀ r ∈ rules, r.isCore = true)
    (hclash : clashC rules (reach (ruleEdges rules) c.seeds) = false) :
    (coreModel rules c).checkAll rules = true := by
  simp only [FinModel.checkAll, List.all_eq_true]
  intro r hr
  have hc := hcore r hr
  cases r with
  | sub a b =>
    simp only [FinModel.checkRule, List.all_eq_true]
    intro e he
    obtain ⟨hx, ha⟩ := coreModel_cls.mp he
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
    by_cases hea : e.1 = a
    · right
      apply coreModel_cls.mpr
      refine ⟨hx, ?_⟩
      apply reach_closed _ _ (3 * a, 3 * b)
      · exact List.mem_flatMap.mpr ⟨_, hr, by simp [edgesOf]⟩
      · rw [← hea]; exact ha
    · left; exact hea
  | disj a b =>
    simp only [FinModel.checkRule, List.all_eq_true]
    intro e he
    obtain ⟨hx, ha⟩ := coreModel_cls.mp he
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    by_cases hea : e.1 = a
    · right
      intro hb
      obtain ⟨_, hb⟩ := coreModel_cls.mp hb
      have : clashC rules (reach (ruleEdges rules) c.seeds) = true := by
        simp only [clashC, List.any_eq_true]
        refine ⟨.disj a b, hr, ?_⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hea ▸ ha, hb⟩
      rw [hclash] at this; cases this
    · left; exact hea
  | subProp p q => simp [FinModel.checkRule, coreModel]
  | dom p a => simp [FinModel.checkRule, coreModel]
  | rng p a => simp [FinModel.checkRule, coreModel]
  | _ => simp [Rule.isCore] at hc

theorem coreModel_violates {rules : List Rule} {c : Claim}
    (hnot : ∀ a b, c = Claim.sub a b → 3 * b ∉ reach (ruleEdges rules) [3 * a]) :
    (coreModel rules c).violates c = true := by
  cases c with
  | sub a b =>
    simp only [FinModel.violates, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true', decide_eq_false_iff_not]
    refine ⟨(a, .node 0), coreModel_cls.mpr ⟨rfl, mem_reach_of_mem (by simp [Claim.seeds])⟩,
      rfl, ?_⟩
    intro hb
    obtain ⟨_, hb⟩ := coreModel_cls.mp hb
    exact hnot a b rfl (by simpa [Claim.seeds] using hb)
  | disj a b =>
    simp only [FinModel.violates, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨(a, .node 0), coreModel_cls.mpr ⟨rfl, mem_reach_of_mem (by simp [Claim.seeds])⟩,
      rfl, coreModel_cls.mpr ⟨rfl, mem_reach_of_mem (by simp [Claim.seeds])⟩⟩
  | empty a =>
    simp only [FinModel.violates, List.any_eq_true, decide_eq_true_eq]
    exact ⟨(a, .node 0), coreModel_cls.mpr ⟨rfl, mem_reach_of_mem (by simp [Claim.seeds])⟩, rfl⟩
  | incons => rfl

end MetaOntology
