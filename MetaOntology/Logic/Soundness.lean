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
  | hasVal a p i =>
    simp [edgesOf] at he; subst he
    exact atom_H.mpr ⟨M.ind i, hr x (atom_C.mp h)⟩
  | hasLit a p v =>
    simp [edgesOf] at he; subst he
    exact atom_H.mpr ⟨M.lit v, hr x (atom_C.mp h)⟩
  | union a bs =>
    match bs, he, hr with
    | [b], he, hr =>
      simp [edgesOf] at he; subst he
      obtain ⟨b', hb', hc⟩ := hr x (atom_C.mp h)
      simp at hb'; subst hb'; exact atom_C.mpr hc
    | [], he, _ => simp [edgesOf] at he
    | _ :: _ :: _, he, _ => simp [edgesOf] at he
  | inv p q =>
    simp [edgesOf] at he
    rcases he with rfl | rfl | rfl | rfl
    · obtain ⟨y, hy⟩ := atom_H.mp h; exact atom_I.mpr ⟨y, (hr x y).mp hy⟩
    · obtain ⟨y, hy⟩ := atom_I.mp h; exact atom_H.mpr ⟨y, (hr y x).mp hy⟩
    · obtain ⟨y, hy⟩ := atom_H.mp h; exact atom_I.mpr ⟨y, (hr y x).mpr hy⟩
    · obtain ⟨y, hy⟩ := atom_I.mp h; exact atom_H.mpr ⟨y, (hr x y).mpr hy⟩
  | symm p =>
    simp [edgesOf] at he
    rcases he with rfl | rfl
    · obtain ⟨y, hy⟩ := atom_H.mp h; exact atom_I.mpr ⟨y, hr x y hy⟩
    · obtain ⟨y, hy⟩ := atom_I.mp h; exact atom_H.mpr ⟨y, hr y x hy⟩
  | minCardRev a p n =>
    simp only [edgesOf] at he
    split at he
    · rename_i hn; subst hn
      simp at he; subst he
      obtain ⟨y, hy⟩ := atom_H.mp h
      exact atom_C.mpr (hr x ⟨[y], by simp, by simp, fun z hz => by simp at hz; subst hz; exact hy⟩)
    · simp at he
  | self a p =>
    simp [edgesOf] at he
    rcases he with rfl | rfl
    · exact atom_H.mpr ⟨x, hr x (atom_C.mp h)⟩
    · exact atom_I.mpr ⟨x, hr x (atom_C.mp h)⟩
  | disj | maxCard | enum | key | irrefl | unit | sameUnit | overlap | isA | notA | edge | attr
  | allVal | inter | comp | trans | someValRev | allValRev | hasValRev | hasLitRev
  | func | maxCardRev | oneOf | diffInd | chain | disjProp | selfRev | refl =>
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

/-- Every atom of `close0` of atoms that hold also holds. -/
theorem close0_holds {M : Model} {rules : List Rule} (hM : Sat M rules) (x : M.E)
    (S : List Nat) (hS : ∀ s ∈ S, atomHolds M x s) :
    ∀ s ∈ close0 rules S, atomHolds M x s :=
  closeF_holds hM x _ S hS

theorem ruleHorn_core {rules : List Rule} (hcore : ∀ r ∈ rules, r.isCore = true) :
    ruleHorn rules = [] := by
  simp only [ruleHorn, List.flatMap_eq_nil_iff]
  intro r hr
  have := hcore r hr
  cases r <;> simp_all [Rule.isCore, hornOf]

/-- On core rules `close0` is plain reachability. -/
theorem close0_core {rules : List Rule} (hcore : ∀ r ∈ rules, r.isCore = true) (S : List Nat) :
    close0 rules S = reach (ruleEdges rules) S := by
  simp [close0, ruleHorn_core hcore, closeF]

/-! ## Property direction, transitivity, and required values -/

def propDirHolds (M : Model) (x y : M.E) (k : Nat) : Prop :=
  if k % 2 = 0 then M.rel (k / 2) x y else M.rel (k / 2) y x

theorem propDir_fwd {M : Model} {x y : M.E} {p : Nat} :
    propDirHolds M x y (2 * p) ↔ M.rel p x y := by
  have h1 : (2 * p) % 2 = 0 := by omega
  have h2 : (2 * p) / 2 = p := by omega
  simp [propDirHolds, h1, h2]

theorem propDir_bwd {M : Model} {x y : M.E} {p : Nat} :
    propDirHolds M x y (2 * p + 1) ↔ M.rel p y x := by
  have h1 : (2 * p + 1) % 2 = 1 := by omega
  have h2 : (2 * p + 1) / 2 = p := by omega
  simp [propDirHolds, h1, h2]

theorem propDir_sound {M : Model} {rules : List Rule} (hM : Sat M rules) (p : Nat) (x y : M.E)
    (hxy : M.rel p x y) :
    ∀ k ∈ reach (propDirEdges rules) [2 * p], propDirHolds M x y k := by
  apply reach_sound (propDirHolds M x y)
  · intro e he h1
    obtain ⟨r, hr, he⟩ := List.mem_flatMap.mp he
    cases r with
    | subProp a b =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact propDir_fwd.mpr (hM _ hr x y (propDir_fwd.mp h1))
      · exact propDir_bwd.mpr (hM _ hr y x (propDir_bwd.mp h1))
    | inv a b =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl
      · exact propDir_bwd.mpr ((hM _ hr x y).mp (propDir_fwd.mp h1))
      · exact propDir_fwd.mpr ((hM _ hr y x).mp (propDir_bwd.mp h1))
      · exact propDir_bwd.mpr ((hM _ hr y x).mpr (propDir_fwd.mp h1))
      · exact propDir_fwd.mpr ((hM _ hr x y).mpr (propDir_bwd.mp h1))
    | symm a =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact propDir_bwd.mpr (hM _ hr x y (propDir_fwd.mp h1))
      · exact propDir_fwd.mpr (hM _ hr y x (propDir_bwd.mp h1))
    | _ => simp at he
  · intro s hs
    simp only [List.mem_singleton] at hs
    subst hs
    exact propDir_fwd.mpr hxy

theorem propUp_sound {M : Model} {rules : List Rule} (hM : Sat M rules) (p : Nat) :
    ∀ q ∈ propUp rules p, ∀ x y, M.rel p x y → M.rel q x y := by
  intro q hq x y hxy
  simp only [propUp, List.mem_filterMap] at hq
  obtain ⟨k, hk, h⟩ := hq
  split at h
  · rename_i hm
    cases h
    have hd := propDir_sound hM p x y hxy k hk
    simpa [propDirHolds, hm] using hd
  · cases h

theorem propInv_sound {M : Model} {rules : List Rule} (hM : Sat M rules) (p : Nat) :
    ∀ q ∈ propInv rules p, ∀ x y, M.rel p x y → M.rel q y x := by
  intro q hq x y hxy
  simp only [propInv, List.mem_filterMap] at hq
  obtain ⟨k, hk, h⟩ := hq
  split at h
  · rename_i hm
    cases h
    have hd := propDir_sound hM p x y hxy k hk
    have h0 : k % 2 ≠ 0 := by omega
    simpa [propDirHolds, h0] using hd
  · cases h

theorem indTrans_sound {M : Model} {rules : List Rule} (hM : Sat M rules) (q i : Nat) (x : M.E)
    (hxi : M.rel q x (M.ind i)) :
    ∀ j ∈ indTrans rules q i, M.rel q x (M.ind j) := by
  intro j hj
  simp only [indTrans] at hj
  split at hj
  · rename_i htr
    have htrans := hM _ htr
    apply reach_sound (fun u => M.rel q x (M.ind u)) (indEdges rules q) [i] _ _ j hj
    · intro e he h1
      obtain ⟨r, hr, he⟩ := List.mem_flatMap.mp he
      cases r with
      | edge r' u v =>
        simp only [List.mem_append] at he
        rcases he with he | he
        · split at he
          · rename_i hup; simp at he; subst he
            exact htrans x (M.ind u) (M.ind v) h1 (propUp_sound hM r' q hup _ _ (hM _ hr))
          · simp at he
        · split at he
          · rename_i hinv; simp at he; subst he
            exact htrans x (M.ind v) (M.ind u) h1 (propInv_sound hM r' q hinv _ _ (hM _ hr))
          · simp at he
      | _ => simp at he
    · intro s hs; simp at hs; subst hs; exact hxi
  · simp at hj; subst hj; exact hxi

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
  | oneOf a is =>
    simp only at hs
    split at hs
    · rename_i hi; simp at hs; subst hs
      exact atom_C.mpr ((hM _ hr (M.ind i)).mpr ⟨i, hi, rfl⟩)
    · simp at hs
  | _ => simp at hs

theorem funcUp_sound {M : Model} {rules : List Rule} (hM : Sat M rules) {q : Nat}
    (h : funcUp rules q = true) (y x z : M.E) (hx : M.rel q y x) (hz : M.rel q y z) : x = z := by
  simp only [funcUp, List.any_eq_true] at h
  obtain ⟨r, hr, h⟩ := h
  cases r with
  | func f =>
    simp only [decide_eq_true_eq] at h
    exact hM _ hr y x z (propUp_sound hM q f h y x hx) (propUp_sound hM q f h y z hz)
  | _ => simp at h

/-- `transAllVal`: every `q'` value of a `p` value `y` of the thing is in `e`. -/
theorem transAllVal_sound {M : Model} {rules : List Rule} (hM : Sat M rules) (x y : M.E)
    (T : List Nat) (hT : ∀ s ∈ T, atomHolds M x s) {p q' e : Nat} (hxy : M.rel p x y)
    (h : transAllVal rules T p q' e = true) : ∀ w, M.rel q' y w → M.cls e w := by
  simp only [transAllVal, List.any_eq_true] at h
  obtain ⟨r, hr, h⟩ := h
  cases r with
  | allVal b q e' =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hb, rfl⟩, htr⟩, hp⟩, hq'⟩ := h
    intro w hyw
    have hxq : M.rel q x y := propUp_sound hM p q hp x y hxy
    have hyq : M.rel q y w := propUp_sound hM q' q hq' y w hyw
    exact hM _ hr x w (atom_C.mp (hT _ hb)) (hM _ htr x y w hxq hyq)
  | _ => simp at h

theorem outsideOf_sound {M : Model} {rules : List Rule} (hM : Sat M rules) (x : M.E)
    (T : List Nat) (hT : ∀ s ∈ T, atomHolds M x s) {a : Nat}
    (h : outsideOf rules T a = true) : ¬ M.cls a x := by
  simp only [outsideOf, List.any_eq_true] at h
  obtain ⟨r, hr, h⟩ := h
  cases r with
  | comp b c =>
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    have hcomp := hM _ hr
    intro hax
    rcases h with ⟨hb, hac⟩ | ⟨hc, hab⟩
    · have hnc := (hcomp x).mp (atom_C.mp (hT _ hb))
      rcases hac with rfl | hsub
      · exact hnc hax
      · exact hnc (hM _ hsub x hax)
    · have hnb : ¬ M.cls b x := fun hbx => (hcomp x).mp hbx (atom_C.mp (hT _ hc))
      rcases hab with rfl | hsub
      · exact hnb hax
      · exact hnb (hM _ hsub x hax)
  | _ => simp at h

theorem compsOf_sound {M : Model} {rules : List Rule} (hM : Sat M rules) {d e : Nat}
    (he : e ∈ compsOf rules d) (y : M.E) (hny : ¬ M.cls d y) : M.cls e y := by
  obtain ⟨r, hr, he⟩ := List.mem_filterMap.mp he
  cases r with
  | comp a b =>
    simp only at he
    split at he
    · rename_i had
      cases he
      subst had
      exact Classical.byContradiction fun hne => hny ((hM _ hr y).mpr hne)
    · split at he
      · rename_i _ hbd
        cases he
        subst hbd
        exact Classical.byContradiction fun hne => hne ((hM _ hr y).mpr hny)
      · cases he
  | _ => simp at he

theorem compVals_holds {M : Model} {rules : List Rule} (hM : Sat M rules) (x y : M.E)
    (T : List Nat) (hT : ∀ s ∈ T, atomHolds M x s) (p : Nat) (hxy : M.rel p x y) :
    ∀ s ∈ compVals rules T p, atomHolds M y s := by
  intro s hs
  obtain ⟨r, hr, hs⟩ := List.mem_flatMap.mp hs
  cases r with
  | someValRev a q d =>
    simp only at hs
    split at hs
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hs
      have hna := outsideOf_sound hM x T hT hc.2
      have hnd : ¬ M.cls d y := fun hdy =>
        hna (hM _ hr x ⟨y, propUp_sound hM p q hc.1 x y hxy, hdy⟩)
      exact atom_C.mpr (compsOf_sound hM he y hnd)
    · simp at hs
  | _ => simp at hs

theorem valSeeds_holds {M : Model} {rules : List Rule} (hM : Sat M rules) (x y : M.E)
    (T : List Nat) (hT : ∀ s ∈ T, atomHolds M x s) (p : Nat) (ds : List Nat)
    (hxy : M.rel p x y) (hds : ∀ d ∈ ds, M.cls d y) :
    ∀ s ∈ valSeeds rules T p ds, atomHolds M y s := by
  intro s hs
  simp only [valSeeds, List.mem_cons, List.mem_append, List.mem_map, List.mem_flatMap] at hs
  rcases hs with rfl | ((⟨d, hd, rfl⟩ | ⟨q, hq, rfl⟩) | hcv) | ⟨r, hr, hs⟩
  · exact atom_I.mpr ⟨x, hxy⟩
  · exact atom_C.mpr (hds d hd)
  · exact atom_H.mpr ⟨x, propInv_sound hM p q hq x y hxy⟩
  · exact compVals_holds hM x y T hT p hxy s hcv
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
    | someValRev a q e =>
      simp only at hs
      split at hs
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        simp only [List.mem_singleton] at hs
        subst hs
        exact atom_C.mpr (hM _ hr y ⟨x, propInv_sound hM p q hc.2 x y hxy, atom_C.mp (hT _ hc.1)⟩)
      · simp at hs
    | allValRev a q e =>
      simp only at hs
      split at hs
      · rename_i hc
        simp only [List.mem_singleton] at hs
        subst hs
        apply atom_C.mpr
        apply hM _ hr y
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
        rcases hc with ⟨⟨he, hq⟩, hf⟩ | ht
        · have hyx := propInv_sound hM p q hq x y hxy
          intro z hz
          have hxz := funcUp_sound hM hf y x z hyx hz
          exact hxz ▸ atom_C.mp (hT _ he)
        · exact transAllVal_sound hM x y T hT hxy ht
      · simp at hs
    | _ => simp at hs

/-- A thing not in `e` has every atom of `notInSeeds e`. -/
theorem notInSeeds_holds {M : Model} {rules : List Rule} (hM : Sat M rules) {e : Nat}
    (y : M.E) (hny : ¬ M.cls e y) : ∀ s ∈ notInSeeds rules e, atomHolds M y s := by
  intro s hs
  simp only [notInSeeds, List.mem_map, List.mem_append, List.mem_flatMap] at hs
  obtain ⟨c, hc, rfl⟩ := hs
  apply atom_C.mpr
  rcases hc with hc | ⟨r, hr, hc⟩
  · exact compsOf_sound hM hc y hny
  · cases r with
    | sub b e' =>
      simp only at hc
      split at hc
      · rename_i hbe
        subst hbe
        exact compsOf_sound hM hc y (fun hb => hny (hM _ hr y hb))
      · simp at hc
    | _ => simp at hc

/-- A thing outside `a` with `allValRev a q e` has a `q` value with the atoms of
`outsideVals`. -/
theorem outsideVals_sound {M : Model} {rules : List Rule} (hM : Sat M rules) (x : M.E)
    (T : List Nat) (hT : ∀ s ∈ T, atomHolds M x s) :
    ∀ pr ∈ outsideVals rules T, ∃ y, M.rel pr.1 x y ∧ ∀ s ∈ pr.2, atomHolds M y s := by
  intro pr hpr
  obtain ⟨r, hr, hpr⟩ := List.mem_flatMap.mp hpr
  cases r with
  | allValRev a q e =>
    simp only at hpr
    split at hpr
    · rename_i ho
      simp only [List.mem_singleton] at hpr
      subst hpr
      have hna := outsideOf_sound hM x T hT ho
      have hex : ∃ y, M.rel q x y ∧ ¬ M.cls e y := by
        apply Classical.byContradiction
        intro hne
        apply hna
        apply hM _ hr x
        intro y hxy
        exact Classical.byContradiction fun hey => hne ⟨y, hxy, hey⟩
      obtain ⟨y, hxy, hey⟩ := hex
      refine ⟨y, hxy, fun s hs => ?_⟩
      rcases List.mem_append.mp hs with hs | hs
      · exact valSeeds_holds hM x y T hT q [] hxy (by simp) s hs
      · exact notInSeeds_holds hM y hey s hs
    · simp at hpr
  | _ => simp at hpr

/-! ## Contradictions and layered engine -/

theorem isAtMostOne_sound {M : Model} {rules : List Rule} (hM : Sat M rules)
    (x y z : M.E) (T : List Nat) (hT : ∀ s ∈ T, atomHolds M x s)
    {q p : Nat} (h : isAtMostOne rules T q p = true)
    (hxy : M.rel q x y) (hxz : M.rel p x z) : y = z := by
  simp only [isAtMostOne, List.any_eq_true] at h
  obtain ⟨r, hr, h⟩ := h
  cases r with
  | func f =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact hM _ hr x y z (propUp_sound hM q f h.1 x y hxy) (propUp_sound hM p f h.2 x z hxz)
  | maxCard b f m =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hm, hb⟩, hfq⟩, hfp⟩ := h
    have hy := propUp_sound hM q f hfq x y hxy
    have hz := propUp_sound hM p f hfp x z hxz
    apply Classical.byContradiction
    intro hne
    have hnd : ([y, z] : List M.E).Nodup := by simp [hne]
    have hall : ∀ w ∈ ([y, z] : List M.E), M.rel f x w := by
      intro w hw; simp at hw; rcases hw with rfl | rfl <;> assumption
    have hle := hM _ hr x (atom_C.mp (hT _ hb)) [y, z] hnd hall
    simp at hle; omega
  | _ => simp at h

theorem witnessSeedsFor_sound {M : Model} {rules : List Rule} (hM : Sat M rules)
    (x : M.E) (T : List Nat) (hT : ∀ s ∈ T, atomHolds M x s) (q : Nat) :
    ∀ seeds ∈ witnessSeedsFor rules T q, ∃ y : M.E, M.rel q x y ∧ ∀ s ∈ seeds, atomHolds M y s := by
  intro seeds hseeds
  obtain ⟨r, hr, hseeds⟩ := List.mem_flatMap.mp hseeds
  cases r with
  | someVal c p d =>
    simp only at hseeds
    split at hseeds
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      simp only [List.mem_singleton] at hseeds; subst hseeds
      obtain ⟨y, hxy, hd⟩ := hM _ hr x (atom_C.mp (hT _ hc.1))
      exact ⟨y, propUp_sound hM p q hc.2 x y hxy,
        valSeeds_holds hM x y T hT p [d] hxy (by simpa using hd)⟩
    · simp at hseeds
  | hasVal c p i =>
    simp only at hseeds
    split at hseeds
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      simp only [List.mem_singleton] at hseeds; subst hseeds
      have hxy := hM _ hr x (atom_C.mp (hT _ hc.1))
      refine ⟨M.ind i, propUp_sound hM p q hc.2 x _ hxy, fun s hs => ?_⟩
      rcases List.mem_append.mp hs with hs | hs
      · exact seedsInd_holds hM i s hs
      · exact valSeeds_holds hM x (M.ind i) T hT p [] hxy (by simp) s hs
    · simp at hseeds
  | _ => simp at hseeds

theorem disjointWitnesses_sound {M : Model} {subClose : List Nat → List Nat} {subClash : List Nat → Bool}
    (hSubC : ∀ x S, (∀ s ∈ S, atomHolds M x s) → ∀ s ∈ subClose S, atomHolds M x s)
    (hSubK : ∀ x T, (∀ s ∈ T, atomHolds M x s) → subClash T = true → False)
    (x : M.E) (q : Nat) :
    ∀ (ws acc : List (List Nat)),
      (∀ s ∈ ws, ∃ y : M.E, M.rel q x y ∧ ∀ u ∈ s, atomHolds M y u) →
      (∃ pairs : List (M.E × List Nat),
        (pairs.map Prod.fst).Nodup ∧ pairs.map Prod.snd = acc ∧
        ∀ p ∈ pairs, M.rel q x p.1 ∧ ∀ u ∈ p.2, atomHolds M p.1 u) →
      ∃ l : List M.E, l.Nodup ∧ l.length = (disjointWitnesses subClose subClash acc ws).length ∧
        ∀ y ∈ l, M.rel q x y
  | [], acc, _, ⟨pairs, hnd, hmap, hp⟩ => by
    refine ⟨pairs.map Prod.fst, hnd, ?_, ?_⟩
    · simp [disjointWitnesses, ← hmap]
    · intro y hy
      obtain ⟨p, hpm, rfl⟩ := List.mem_map.mp hy
      exact (hp p hpm).1
  | s :: rest, acc, hws, ⟨pairs, hnd, hmap, hp⟩ => by
    simp only [disjointWitnesses]
    split
    · rename_i hclash
      apply disjointWitnesses_sound hSubC hSubK x q rest (s :: acc)
        (fun t ht => hws t (List.mem_cons_of_mem s ht))
      obtain ⟨y, hyq, hys⟩ := hws s (by simp)
      have hynot : y ∉ pairs.map Prod.fst := by
        intro hmem
        obtain ⟨p, hpm, hpy⟩ := List.mem_map.mp hmem
        have hp2 : p.2 ∈ acc := hmap ▸ List.mem_map.mpr ⟨p, hpm, rfl⟩
        have hk := List.all_eq_true.mp hclash p.2 hp2
        have hboth : ∀ u ∈ s ++ p.2, atomHolds M y u := by
          intro u hu
          rcases List.mem_append.mp hu with hu | hu
          · exact hys u hu
          · exact hpy ▸ (hp p hpm).2 u hu
        exact hSubK y _ (hSubC y _ hboth) hk
      refine ⟨(y, s) :: pairs, List.nodup_cons.mpr ⟨hynot, hnd⟩, by simp [hmap], ?_⟩
      intro p hpm
      rcases List.mem_cons.mp hpm with rfl | hpm
      · exact ⟨hyq, hys⟩
      · exact hp p hpm
    · exact disjointWitnesses_sound hSubC hSubK x q rest acc
        (fun t ht => hws t (List.mem_cons_of_mem s ht)) ⟨pairs, hnd, hmap, hp⟩

theorem clashC_sound {M : Model} {rules : List Rule} (hM : Sat M rules) (x : M.E)
    (S : List Nat) (hS : ∀ s ∈ S, atomHolds M x s) (h : clashC rules S = true) : False := by
  simp only [clashC, List.any_eq_true] at h
  obtain ⟨r, hr, h⟩ := h
  cases r with
  | disj a b =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact hM _ hr x (atom_C.mp (hS _ h.1)) (atom_C.mp (hS _ h.2))
  | comp a b =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ((hM _ hr x).mp (atom_C.mp (hS _ h.1))) (atom_C.mp (hS _ h.2))
  | union a bs =>
    simp only [Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at h
    obtain ⟨rfl, ha⟩ := h
    obtain ⟨b, hb, _⟩ := hM _ hr x (atom_C.mp (hS _ ha))
    simp at hb
  | oneOf a is =>
    simp only [Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at h
    obtain ⟨rfl, ha⟩ := h
    obtain ⟨i, hi, _⟩ := (hM _ hr x).mp (atom_C.mp (hS _ ha))
    simp at hi
  | hasLit a p v =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
    obtain ⟨ha, r', hr', h'⟩ := h
    cases r' with
    | enum q vals =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
        decide_eq_false_iff_not] at h'
      obtain ⟨hq, hv⟩ := h'
      have hrel := propUp_sound hM p q hq x (M.lit v) (hM _ hr x (atom_C.mp (hS _ ha)))
      obtain ⟨v', hv', heq⟩ := hM _ hr' x (M.lit v) hrel
      have := M.lit_inj _ _ heq
      subst this; exact hv hv'
    | hasLit a2 p2 v2 =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
        decide_eq_false_iff_not] at h'
      obtain ⟨⟨ha2, hne⟩, hamo⟩ := h'
      have h1 := hM _ hr x (atom_C.mp (hS _ ha))
      have h2 := hM _ hr' x (atom_C.mp (hS _ ha2))
      have heq := isAtMostOne_sound hM x (M.lit v) (M.lit v2) S hS hamo h1 h2
      exact hne (M.lit_inj v v2 heq)
    | _ => simp at h'
  | minCard a p n =>
    simp only [List.any_eq_true] at h
    obtain ⟨r', hr', h⟩ := h
    cases r' with
    | maxCard b q m =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨hmn, ha⟩, hb⟩, hpq⟩ := h
      obtain ⟨l, hnd, hlen, hall⟩ := hM _ hr x (atom_C.mp (hS _ ha))
      have hq : ∀ y ∈ l, M.rel q x y := fun y hy => propUp_sound hM p q hpq x y (hall y hy)
      have := hM _ hr' x (atom_C.mp (hS _ hb)) l hnd hq
      omega
    | func q =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨h1n, ha⟩, hpq⟩ := h
      obtain ⟨l, hnd, hlen, hall⟩ := hM _ hr x (atom_C.mp (hS _ ha))
      cases l with
      | nil => simp at hlen; omega
      | cons y1 rest =>
        cases rest with
        | nil => simp at hlen; omega
        | cons y2 _ =>
          have hne : y1 ≠ y2 := fun heq => (List.nodup_cons.mp hnd).1 (by simp [heq])
          have hq1 := propUp_sound hM p q hpq x y1 (hall y1 (by simp))
          have hq2 := propUp_sound hM p q hpq x y2 (hall y2 (by simp))
          exact hne (hM _ hr' x y1 y2 hq1 hq2)
    | _ => simp at h
  | maxCard b q m =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, hb⟩, hq⟩ := h
    obtain ⟨y, hy⟩ := atom_H.mp (hS _ hq)
    have hle := hM _ hr x (atom_C.mp (hS _ hb)) [y] (by simp) (by simpa using hy)
    simp at hle
  | disjProp p q =>
    simp only [List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq] at h
    obtain ⟨k, hk, ⟨hk0, hp⟩, hq⟩ := h
    have hx := hS _ hk
    unfold atomHolds at hx
    simp only [hk0, ↓reduceIte] at hx
    split at hx
    · obtain ⟨y, hy⟩ := hx
      exact hM _ hr x y (propUp_sound hM _ p hp x y hy) (propUp_sound hM _ q hq x y hy)
    · obtain ⟨y, hy⟩ := hx
      exact hM _ hr y x (propUp_sound hM _ p hp y x hy) (propUp_sound hM _ q hq y x hy)
  | _ => simp at h

private theorem not_cls_of_complement {M : Model} {rules : List Rule} (hM : Sat M rules)
    {a : Nat} {x : M.E} {T : List Nat} (hT : ∀ s ∈ T, atomHolds M x s)
    (h : complementIn rules a T = true) : ¬ M.cls a x := by
  rw [complementIn, List.any_eq_true] at h
  obtain ⟨r, hr, h⟩ := h
  cases r with
  | comp b c =>
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨rfl, hin⟩ | ⟨rfl, hin⟩
    · intro ha
      exact ((hM _ hr x).mp ha) (atom_C.mp (hT _ hin))
    · intro ha
      exact ((hM _ hr x).mp (atom_C.mp (hT _ hin))) ha
  | _ => simp at h

private theorem belowCls_cls {M : Model} {rules : List Rule} (hM : Sat M rules)
    {a b : Nat} {x : M.E} (h : belowCls rules a b = true) (ha : M.cls a x) : M.cls b x := by
  rw [belowCls, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  rcases h with rfl | hmem
  · exact ha
  · exact atom_C.mp (close0_holds hM x [3 * a]
      (fun s hs => by simp only [List.mem_singleton] at hs; subst hs; exact atom_C.mpr ha) (3 * b) hmem)

private theorem mem_compSides {T : List Nat} {c1 c2 mem out : Nat}
    (h : (mem, out) ∈ compSides T c1 c2) :
    3 * mem ∈ T ∧ 3 * out ∉ T ∧ ((mem = c1 ∧ out = c2) ∨ (mem = c2 ∧ out = c1)) := by
  simp only [compSides, List.mem_append] at h
  rcases h with h | h
  · by_cases hc : (decide (3 * c1 ∈ T) && !decide (3 * c2 ∈ T)) = true
    · simp only [hc, ite_true, List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] at hc
      exact ⟨hc.1, hc.2, Or.inl ⟨rfl, rfl⟩⟩
    · simp [hc] at h
  · by_cases hc : (decide (3 * c2 ∈ T) && !decide (3 * c1 ∈ T)) = true
    · simp only [hc, ite_true, List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] at hc
      exact ⟨hc.1, hc.2, Or.inr ⟨rfl, rfl⟩⟩
    · simp [hc] at h

private theorem comp_side_iff {M : Model} {rules : List Rule} (hM : Sat M rules)
    {c1 c2 mem out : Nat} (hr : Rule.comp c1 c2 ∈ rules)
    (hwhich : (mem = c1 ∧ out = c2) ∨ (mem = c2 ∧ out = c1)) (y : M.E) :
    M.cls mem y ↔ ¬ M.cls out y := by
  have hiff := hM _ hr
  rcases hwhich with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hiff y
  · constructor
    · intro hm ho
      exact (hiff y).mp ho hm
    · intro hno
      exact Classical.byContradiction fun hnm => hno ((hiff y).mpr hnm)

private theorem comp_witness {M : Model} {rules : List Rule} (hM : Sat M rules)
    {u p f : Nat} {x : M.E} (hru : Rule.allValRev u p f ∈ rules) (hnotu : ¬ M.cls u x) :
    ∃ y, M.rel p x y ∧ ¬ M.cls f y :=
  Classical.byContradiction fun h =>
    hnotu ((hM _ hru) x (fun y hy => Classical.byContradiction fun hnf => h ⟨y, hy, hnf⟩))

private theorem compBackStep_core {rules : List Rule} (hcore : ∀ r ∈ rules, r.isCore = true)
    (T : List Nat) : compBackStep rules T = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro s hs
  rw [compBackStep, mem_dedup] at hs
  obtain ⟨r, hr, hs⟩ := List.mem_flatMap.mp hs
  have h := hcore r hr
  cases r with
  | comp => simp [Rule.isCore] at h
  | _ => simp at hs

theorem compBackStep_holds {M : Model} {rules : List Rule} (hM : Sat M rules)
    (x : M.E) (T : List Nat) (hT : ∀ s ∈ T, atomHolds M x s) :
    ∀ s ∈ compBackStep rules T, atomHolds M x s := by
  intro s hs
  rw [compBackStep, mem_dedup] at hs
  obtain ⟨r, hr, hs⟩ := List.mem_flatMap.mp hs
  cases r with
  | comp c1 c2 =>
    simp only at hs
    obtain ⟨side, hside, hs⟩ := List.mem_flatMap.mp hs
    rcases side with ⟨mem, out⟩
    obtain ⟨hmemT, _, hwhich⟩ := mem_compSides hside
    have hmemx : M.cls mem x := atom_C.mp (hT _ hmemT)
    have hiff : ∀ y, M.cls mem y ↔ ¬ M.cls out y := fun y => comp_side_iff hM hr hwhich y
    have hnotout : ¬ M.cls out x := (hiff x).mp hmemx
    obtain ⟨ru, hru, hs⟩ := List.mem_flatMap.mp hs
    cases ru with
    | allValRev u p f =>
      simp only at hs
      split at hs
      · rename_i hbelow
        have hnotu : ¬ M.cls u x := fun hu => hnotout (belowCls_cls hM hbelow hu)
        obtain ⟨y, hxy, hnf⟩ := comp_witness hM hru hnotu
        simp only [List.mem_append] at hs
        rcases hs with hs | hs
        · split at hs
          · rename_i hsym
            obtain ⟨rc, hrc, hs⟩ := List.mem_filterMap.mp hs
            cases rc with
            | allVal c q d =>
              simp only at hs
              split at hs
              · rename_i hcond
                simp only [Option.some.injEq] at hs
                subst hs
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hsym
                obtain ⟨houtf, hinv⟩ := hsym
                simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
                  decide_eq_false_iff_not] at hcond
                obtain ⟨⟨hmemc, hup⟩, _⟩ := hcond
                have hnotouty : ¬ M.cls out y := fun ho => hnf (belowCls_cls hM houtf ho)
                have hmemy : M.cls mem y := (hiff y).mpr hnotouty
                have hcy : M.cls c y := belowCls_cls hM hmemc hmemy
                have hyx : M.rel p y x := propInv_sound hM p p hinv x y hxy
                have hq : M.rel q y x := propUp_sound hM p q hup y x hyx
                exact atom_C.mpr ((hM _ hrc) y x hcy hq)
              · simp at hs
            | _ => simp at hs
          · simp at hs
        · split at hs
          · rename_i hfun
            obtain ⟨rv, hrv, hs⟩ := List.mem_filterMap.mp hs
            cases rv with
            | allValRev v q g =>
              simp only at hs
              split at hs
              · rename_i hcond
                simp only [Option.some.injEq] at hs
                subst hs
                simp only [Bool.and_eq_true, equivCls] at hfun
                obtain ⟨⟨hfmem, hmef⟩, hfunc⟩ := hfun
                simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
                  decide_eq_false_iff_not] at hcond
                obtain ⟨⟨hq, houtg⟩, _⟩ := hcond
                subst hq
                have hnotmemy : ¬ M.cls mem y := fun hm => hnf (belowCls_cls hM hmef hm)
                have houty : M.cls out y :=
                  Classical.byContradiction fun hno => hnotmemy ((hiff y).mpr hno)
                have hgy : M.cls g y := belowCls_cls hM houtg houty
                have hall : ∀ z, M.rel q x z → M.cls g z := by
                  intro z hz
                  have hz_eq : z = y := funcUp_sound hM hfunc x z y hz hxy
                  subst hz_eq
                  exact hgy
                exact atom_C.mpr ((hM _ hrv) x hall)
              · simp at hs
            | _ => simp at hs
          · simp at hs
      · simp at hs
    | _ => simp at hs
  | _ => simp at hs

theorem patternStep_holds {M : Model} {rules : List Rule} (hM : Sat M rules)
    (x : M.E) (T : List Nat) (hT : ∀ s ∈ T, atomHolds M x s) :
    ∀ s ∈ patternStep rules T, atomHolds M x s := by
  intro s hs
  rw [patternStep, mem_dedup] at hs
  simp only [List.mem_append] at hs
  rcases hs with hs | hs
  · obtain ⟨r, hr, hs⟩ := List.mem_flatMap.mp hs
    cases r with
    | maxCardRev a q n =>
      simp only at hs
      split at hs
      · rename_i hcond
        simp only [List.mem_singleton] at hs
        subst hs
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at hcond
        obtain ⟨⟨rfl, hcomp⟩, _⟩ := hcond
        have hnot := not_cls_of_complement hM hT hcomp
        apply atom_H.mpr
        refine Classical.byContradiction ?_
        intro hno
        have hnone : ∀ y, ¬ M.rel q x y := fun y hy => hno ⟨y, hy⟩
        have hle : ∀ l : List M.E, l.Nodup → (∀ y ∈ l, M.rel q x y) → l.length ≤ 0 := by
          intro l _ hall
          cases l with
          | nil => simp
          | cons y _ => exact (hnone y (hall y (by simp))).elim
        exact hnot (hM _ hr x hle)
      · cases hs
    | allValRev a q d =>
      simp only at hs
      split at hs
      · rename_i hcond
        simp only [List.mem_singleton] at hs
        subst hs
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hcond
        obtain ⟨hcomp, _⟩ := hcond
        have hnot := not_cls_of_complement hM hT hcomp
        apply atom_H.mpr
        refine Classical.byContradiction ?_
        intro hno
        exact hnot (hM _ hr x (fun y hy => (hno ⟨y, hy⟩).elim))
      · cases hs
    | someVal a p b =>
      simp only at hs
      split at hs
      · simp at hs
      · rename_i hcond
        simp only [Bool.not_eq_true, Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq] at hcond
        obtain ⟨ha, hsymm⟩ := hcond
        obtain ⟨r', hr', hs⟩ := List.mem_filterMap.mp hs
        cases r' with
        | allVal b' q d =>
          simp only at hs
          split at hs
          · rename_i heq
            simp only [Option.some.injEq] at hs
            subst hs
            simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at heq
            obtain ⟨⟨rfl, rfl⟩, _⟩ := heq
            obtain ⟨y, hxy, hby⟩ := hM _ hr x (atom_C.mp (hT _ ha))
            exact atom_C.mpr (hM _ hr' y x hby (hM _ hsymm x y hxy))
          · simp at hs
        | _ => simp at hs
    | _ => simp at hs
  · exact compBackStep_holds hM x T hT s hs

theorem revStepBase_holds {M : Model} {rules : List Rule} (hM : Sat M rules)
    {subClose : List Nat → List Nat} {subClash : List Nat → Bool}
    (hSubC : ∀ x S, (∀ s ∈ S, atomHolds M x s) → ∀ s ∈ subClose S, atomHolds M x s)
    (hSubK : ∀ x T, (∀ s ∈ T, atomHolds M x s) → subClash T = true → False)
    (x : M.E) (T : List Nat) (hT : ∀ s ∈ T, atomHolds M x s) :
    ∀ s ∈ revStepBase rules subClose subClash T, atomHolds M x s := by
  intro s hs
  rw [revStepBase, mem_dedup] at hs
  obtain ⟨r, hr, hs⟩ := List.mem_flatMap.mp hs
  cases r with
  | hasValRev a q j =>
    simp only at hs
    split at hs
    · simp at hs
    · split at hs
      · rename_i hcond
        simp only [List.mem_singleton] at hs; subst hs
        simp only [List.any_eq_true] at hcond
        obtain ⟨r', hr', h'⟩ := hcond
        cases r' with
        | hasVal c p i =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
          obtain ⟨⟨hc, hq⟩, hj⟩ := h'
          have h1 := propUp_sound hM p q hq x (M.ind i) (hM _ hr' x (atom_C.mp (hT _ hc)))
          exact atom_C.mpr (hM _ hr x (indTrans_sound hM q i x h1 j hj))
        | _ => simp at h'
      · simp at hs
  | hasLitRev a q v =>
    simp only at hs
    split at hs
    · simp at hs
    · split at hs
      · rename_i hcond
        simp only [List.mem_singleton] at hs; subst hs
        simp only [List.any_eq_true] at hcond
        obtain ⟨r', hr', h'⟩ := hcond
        cases r' with
        | hasLit c p v' =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
          obtain ⟨⟨hc, rfl⟩, hq⟩ := h'
          exact atom_C.mpr (hM _ hr x (propUp_sound hM p q hq x _ (hM _ hr' x (atom_C.mp (hT _ hc)))))
        | defn c _ p v' =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
          obtain ⟨⟨hc, rfl⟩, hq⟩ := h'
          exact atom_C.mpr (hM _ hr x (propUp_sound hM p q hq x _ ((hM _ hr' x).mp (atom_C.mp (hT _ hc))).2))
        | _ => simp at h'
      · simp at hs
  | defn a b q v =>
    simp only at hs
    split at hs
    · simp at hs
    · rename_i hnot
      have hb : 3 * b ∈ T := by
        by_cases hb : 3 * b ∈ T
        · exact hb
        · exfalso; apply hnot; simp [hb]
      split at hs
      · rename_i hcond
        simp only [List.mem_singleton] at hs; subst hs
        simp only [List.any_eq_true] at hcond
        obtain ⟨r', hr', h'⟩ := hcond
        cases r' with
        | hasLit c p v' =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
          obtain ⟨⟨hc, rfl⟩, hq⟩ := h'
          exact atom_C.mpr ((hM _ hr x).mpr ⟨atom_C.mp (hT _ hb),
            propUp_sound hM p q hq x _ (hM _ hr' x (atom_C.mp (hT _ hc)))⟩)
        | defn c _ p v' =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
          obtain ⟨⟨hc, rfl⟩, hq⟩ := h'
          exact atom_C.mpr ((hM _ hr x).mpr ⟨atom_C.mp (hT _ hb),
            propUp_sound hM p q hq x _ ((hM _ hr' x).mp (atom_C.mp (hT _ hc))).2⟩)
        | _ => simp at h'
      · simp at hs
  | minCardRev a q n =>
    simp only at hs
    split at hs
    · simp at hs
    · split at hs
      · rename_i hcond
        simp only [List.mem_singleton] at hs; subst hs
        simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at hcond
        rcases hcond with (rfl | ⟨r', hr', h'⟩) | hdisj
        · exact atom_C.mpr (hM _ hr x ⟨[], by simp, by simp, by simp⟩)
        · cases r' with
          | minCard c p m =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
            obtain ⟨⟨hc, hnm⟩, hq⟩ := h'
            obtain ⟨l, hnd, hlen, hall⟩ := hM _ hr' x (atom_C.mp (hT _ hc))
            exact atom_C.mpr (hM _ hr x ⟨l, hnd, Nat.le_trans hnm hlen,
              fun y hy => propUp_sound hM p q hq x y (hall y hy)⟩)
          | _ => simp at h'
        · obtain ⟨l, hnd, hlen, hall⟩ := disjointWitnesses_sound hSubC hSubK x q
            (witnessSeedsFor rules T q) [] (witnessSeedsFor_sound hM x T hT q)
            ⟨[], by simp, by simp, by simp⟩
          exact atom_C.mpr (hM _ hr x ⟨l, hnd, hlen ▸ hdisj, hall⟩)
      · simp at hs
  | maxCardRev a q n =>
    simp only at hs
    split at hs
    · simp at hs
    · split at hs
      · rename_i hcond
        simp only [List.mem_singleton] at hs; subst hs
        simp only [List.any_eq_true] at hcond
        obtain ⟨r', hr', h'⟩ := hcond
        apply atom_C.mpr
        apply hM _ hr x
        intro l hnd hall
        cases r' with
        | maxCard c p m =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
          obtain ⟨⟨hc, hmn⟩, hp⟩ := h'
          have hpall : ∀ y ∈ l, M.rel p x y := fun y hy => propUp_sound hM q p hp x y (hall y hy)
          exact Nat.le_trans (hM _ hr' x (atom_C.mp (hT _ hc)) l hnd hpall) hmn
        | func p =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
          obtain ⟨h1n, hp⟩ := h'
          cases l with
          | nil => simp
          | cons y1 rest =>
            cases rest with
            | nil => simpa using h1n
            | cons y2 _ =>
              have hne : y1 ≠ y2 := fun heq => (List.nodup_cons.mp hnd).1 (by simp [heq])
              have hp1 := propUp_sound hM q p hp x y1 (hall y1 (by simp))
              have hp2 := propUp_sound hM q p hp x y2 (hall y2 (by simp))
              exact (hne (hM _ hr' x y1 y2 hp1 hp2)).elim
        | _ => simp at h'
      · simp at hs
  | someValRev a q e =>
    simp only at hs
    split at hs
    · simp at hs
    · split at hs
      · rename_i hcond
        simp only [List.mem_singleton] at hs; subst hs
        simp only [List.any_eq_true] at hcond
        obtain ⟨r', hr', h'⟩ := hcond
        cases r' with
        | someVal c p d =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
          obtain ⟨⟨hc, hq⟩, he⟩ := h'
          obtain ⟨y, hxy, hd⟩ := hM _ hr' x (atom_C.mp (hT _ hc))
          have hy := hSubC y _ (valSeeds_holds hM x y T hT p [d] hxy (by simpa using hd)) _ he
          exact atom_C.mpr (hM _ hr x ⟨y, propUp_sound hM p q hq x y hxy, atom_C.mp hy⟩)
        | minCard c p m =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
          obtain ⟨⟨⟨hc, hm⟩, hq⟩, he⟩ := h'
          obtain ⟨l, _, hlen, hall⟩ := hM _ hr' x (atom_C.mp (hT _ hc))
          cases l with
          | nil => simp at hlen; omega
          | cons y _ =>
            have hxy := hall y (by simp)
            have hy := hSubC y _ (valSeeds_holds hM x y T hT p [] hxy (by simp)) _ he
            exact atom_C.mpr (hM _ hr x ⟨y, propUp_sound hM p q hq x y hxy, atom_C.mp hy⟩)
        | hasVal c p i =>
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h'
          obtain ⟨⟨hc, hq⟩, j, hj, he⟩ := h'
          have h1 := propUp_sound hM p q hq x (M.ind i) (hM _ hr' x (atom_C.mp (hT _ hc)))
          have hqj := indTrans_sound hM q i x h1 j hj
          have hseeds : ∀ u ∈ seedsInd rules j ++ valSeeds rules T q [], atomHolds M (M.ind j) u := by
            intro u hu
            rcases List.mem_append.mp hu with hu | hu
            · exact seedsInd_holds hM j u hu
            · exact valSeeds_holds hM x (M.ind j) T hT q [] hqj (by simp) u hu
          have hy := hSubC (M.ind j) _ hseeds _ he
          exact atom_C.mpr (hM _ hr x ⟨M.ind j, hqj, atom_C.mp hy⟩)
        | _ => simp at h'
      · simp at hs
  | chain p q r =>
    simp only at hs
    split at hs
    · simp at hs
    · split at hs
      · rename_i hcond
        simp only [List.mem_singleton] at hs; subst hs
        simp only [List.any_eq_true] at hcond
        obtain ⟨r', hr', h'⟩ := hcond
        cases r' with
        | someVal c p' d =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
          obtain ⟨⟨hc, hp⟩, hq⟩ := h'
          obtain ⟨y, hxy, hd⟩ := hM _ hr' x (atom_C.mp (hT _ hc))
          have hy := hSubC y _ (valSeeds_holds hM x y T hT p' [d] hxy (by simpa using hd)) _ hq
          obtain ⟨z, hyz⟩ := atom_H.mp hy
          exact atom_H.mpr ⟨z, hM _ hr x y z (propUp_sound hM p' p hp x y hxy) hyz⟩
        | minCard c p' m =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
          obtain ⟨⟨⟨hc, hm⟩, hp⟩, hq⟩ := h'
          obtain ⟨l, _, hlen, hall⟩ := hM _ hr' x (atom_C.mp (hT _ hc))
          cases l with
          | nil => simp at hlen; omega
          | cons y _ =>
            have hxy := hall y (by simp)
            have hy := hSubC y _ (valSeeds_holds hM x y T hT p' [] hxy (by simp)) _ hq
            obtain ⟨z, hyz⟩ := atom_H.mp hy
            exact atom_H.mpr ⟨z, hM _ hr x y z (propUp_sound hM p' p hp x y hxy) hyz⟩
        | hasVal c p' i =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
          obtain ⟨⟨hc, hp⟩, hq⟩ := h'
          have hxy := hM _ hr' x (atom_C.mp (hT _ hc))
          have hseeds : ∀ u ∈ seedsInd rules i ++ valSeeds rules T p' [], atomHolds M (M.ind i) u := by
            intro u hu
            rcases List.mem_append.mp hu with hu | hu
            · exact seedsInd_holds hM i u hu
            · exact valSeeds_holds hM x (M.ind i) T hT p' [] hxy (by simp) u hu
          have hy := hSubC (M.ind i) _ hseeds _ hq
          obtain ⟨z, hyz⟩ := atom_H.mp hy
          exact atom_H.mpr ⟨z, hM _ hr x (M.ind i) z (propUp_sound hM p' p hp x _ hxy) hyz⟩
        | _ => simp at h'
      · simp at hs
  | allValRev a q e =>
    simp only at hs
    split at hs
    · simp at hs
    · split at hs
      · rename_i hcond
        simp only [List.mem_singleton] at hs; subst hs
        simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at hcond
        apply atom_C.mpr
        apply hM _ hr x
        intro y hxy
        have hvq : ∀ u ∈ valSeeds rules T q [], atomHolds M y u :=
          valSeeds_holds hM x y T hT q [] hxy (by simp)
        rcases hcond with (he | hclash) | ⟨r', hr', h'⟩
        · exact atom_C.mp (hSubC y _ hvq _ he)
        · exact (hSubK y _ (hSubC y _ hvq) hclash).elim
        · cases r' with
          | maxCard c p m =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
            obtain ⟨⟨hc, rfl⟩, hp⟩ := h'
            have hrel := propUp_sound hM q p hp x y hxy
            have hle := hM _ hr' x (atom_C.mp (hT _ hc)) [y] (by simp) (by simpa using hrel)
            simp at hle
          | hasVal c p i =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
            obtain ⟨⟨hc, hamo⟩, he⟩ := h'
            have hxz := hM _ hr' x (atom_C.mp (hT _ hc))
            have heq : y = M.ind i := isAtMostOne_sound hM x y (M.ind i) T hT hamo hxy hxz
            have hseeds : ∀ u ∈ seedsInd rules i ++ valSeeds rules T q [], atomHolds M y u := by
              intro u hu
              rcases List.mem_append.mp hu with hu | hu
              · exact heq ▸ seedsInd_holds hM i u hu
              · exact hvq u hu
            exact atom_C.mp (hSubC y _ hseeds _ he)
          | someVal c p d =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
            obtain ⟨⟨hc, hamo⟩, he⟩ := h'
            obtain ⟨z, hxz, hdz⟩ := hM _ hr' x (atom_C.mp (hT _ hc))
            have heq : y = z := isAtMostOne_sound hM x y z T hT hamo hxy hxz
            have hdy : M.cls d y := heq ▸ hdz
            exact atom_C.mp (hSubC y _ (valSeeds_holds hM x y T hT q [d] hxy (by simpa using hdy)) _ he)
          | _ => simp at h'
      · simp at hs
  | union c bs =>
    simp only at hs
    split at hs
    · rename_i hc
      obtain ⟨b, hb, hbx⟩ := hM _ hr x (atom_C.mp (hT _ hc))
      have hCb : ∀ u ∈ subClose (3 * b :: T), atomHolds M x u := by
        apply hSubC x
        intro u hu; rcases List.mem_cons.mp hu with rfl | hu
        · exact atom_C.mpr hbx
        · exact hT u hu
      have hnotk : subClash (subClose (3 * b :: T)) = false := by
        cases h : subClash (subClose (3 * b :: T)) with
        | false => rfl
        | true => exact (hSubK x _ hCb h).elim
      have hmem : subClose (3 * b :: T) ∈
          (bs.map fun b => subClose (3 * b :: T)).filter (fun C => !subClash C) := by
        rw [List.mem_filter]
        exact ⟨List.mem_map.mpr ⟨b, hb, rfl⟩, by simp [hnotk]⟩
      generalize hlive : (bs.map fun b => subClose (3 * b :: T)).filter (fun C => !subClash C) = live at hs hmem
      cases live with
      | nil => simp at hs
      | cons C0 rest =>
        simp only [List.mem_filter, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hs
        rcases List.mem_cons.mp hmem with hEq | hRest
        · rw [← hEq] at hs; exact hCb s hs.1
        · exact hCb s (hs.2.2 _ hRest)
    · simp at hs
  | oneOf c is =>
    simp only at hs
    split at hs
    · rename_i hc
      obtain ⟨i, hi, hxi⟩ := (hM _ hr x).mp (atom_C.mp (hT _ hc))
      have hCi : ∀ u ∈ subClose (seedsInd rules i ++ T), atomHolds M x u := by
        apply hSubC x
        intro u hu; rcases List.mem_append.mp hu with hu | hu
        · exact hxi ▸ seedsInd_holds hM i u hu
        · exact hT u hu
      have hnotk : subClash (subClose (seedsInd rules i ++ T)) = false := by
        cases h : subClash (subClose (seedsInd rules i ++ T)) with
        | false => rfl
        | true => exact (hSubK x _ hCi h).elim
      have hmem : subClose (seedsInd rules i ++ T) ∈
          (is.map fun i => subClose (seedsInd rules i ++ T)).filter (fun C => !subClash C) := by
        rw [List.mem_filter]
        exact ⟨List.mem_map.mpr ⟨i, hi, rfl⟩, by simp [hnotk]⟩
      generalize hlive : (is.map fun i => subClose (seedsInd rules i ++ T)).filter (fun C => !subClash C) = live at hs hmem
      cases live with
      | nil => simp at hs
      | cons C0 rest =>
        simp only [List.mem_filter, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hs
        rcases List.mem_cons.mp hmem with hEq | hRest
        · rw [← hEq] at hs; exact hCi s hs.1
        · exact hCi s (hs.2.2 _ hRest)
    · simp at hs
  | _ => simp at hs

/-- Every value `allVals` lists exists. -/
theorem freeVals_sound {M : Model} {rules : List Rule} (hM : Sat M rules) (x : M.E)
    (T : List Nat) (hT : ∀ s ∈ T, atomHolds M x s) :
    ∀ pr ∈ freeVals rules T, ∃ y, M.rel pr.1 x y ∧ ∀ s ∈ pr.2, atomHolds M y s := by
  intro pr hpr
  simp only [freeVals, List.mem_map] at hpr
  obtain ⟨p, hp, rfl⟩ := hpr
  rw [mem_dedup, List.mem_filterMap] at hp
  obtain ⟨k, hk, hk'⟩ := hp
  split at hk'
  · rename_i hc
    cases hk'
    have hx := hT _ hk
    unfold atomHolds at hx
    have h0 : k % 3 ≠ 0 := by omega
    simp only [h0, hc.1, ↓reduceIte] at hx
    obtain ⟨y, hy⟩ := hx
    exact ⟨y, hy, valSeeds_holds hM x y T hT _ [] hy (by simp)⟩
  · cases hk'

theorem allVals_sound {M : Model} {rules : List Rule} (hM : Sat M rules) (x : M.E)
    (T : List Nat) (hT : ∀ s ∈ T, atomHolds M x s) :
    ∀ pr ∈ allVals rules T, ∃ y, M.rel pr.1 x y ∧ ∀ s ∈ pr.2, atomHolds M y s := by
  intro pr hpr
  rw [allVals, List.mem_append, List.mem_append] at hpr
  rcases hpr with (hpr | hpr) | hpr
  · obtain ⟨r, hr, hpr⟩ := List.mem_flatMap.mp hpr
    cases r with
    | someVal a p d =>
      simp only at hpr
      split at hpr
      · rename_i ha; simp only [List.mem_singleton] at hpr; subst hpr
        obtain ⟨y, hxy, hd⟩ := hM _ hr x (atom_C.mp (hT _ ha))
        exact ⟨y, hxy, valSeeds_holds hM x y T hT p [d] hxy (by simpa using hd)⟩
      · simp at hpr
    | minCard a p n =>
      simp only at hpr
      split at hpr
      · rename_i ha; simp only [List.mem_singleton] at hpr; subst hpr
        obtain ⟨l, _, hlen, hall⟩ := hM _ hr x (atom_C.mp (hT _ ha.1))
        cases l with
        | nil => simp at hlen; omega
        | cons y _ =>
          have hxy := hall y (by simp)
          exact ⟨y, hxy, valSeeds_holds hM x y T hT p [] hxy (by simp)⟩
      · simp at hpr
    | hasVal a p i =>
      simp only at hpr
      split at hpr
      · rename_i ha; simp only [List.mem_singleton] at hpr; subst hpr
        have hxy := hM _ hr x (atom_C.mp (hT _ ha))
        refine ⟨M.ind i, hxy, fun s hs => ?_⟩
        rcases List.mem_append.mp hs with hs | hs
        · exact seedsInd_holds hM i s hs
        · exact valSeeds_holds hM x (M.ind i) T hT p [] hxy (by simp) s hs
      · simp at hpr
    | _ => simp at hpr
  · exact freeVals_sound hM x T hT pr hpr
  · exact outsideVals_sound hM x T hT pr hpr

theorem transIn_sound {M : Model} {rules : List Rule} (hM : Sat M rules) (y : M.E)
    (C : List Nat) (hC : ∀ s ∈ C, atomHolds M y s) {q e : Nat}
    (h : transIn rules C q e = true) : ∃ z, M.rel q y z ∧ M.cls e z := by
  simp only [transIn, List.any_eq_true] at h
  obtain ⟨r, hr, h⟩ := h
  cases r with
  | someVal a q' e' =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, hq⟩, ha⟩ := h
    obtain ⟨z, hyz, hez⟩ := hM _ hr y (atom_C.mp (hC _ ha))
    exact ⟨z, propUp_sound hM q' q hq y z hyz, hez⟩
  | _ => simp at h

theorem backAtoms_holds {M : Model} {rules : List Rule} (hM : Sat M rules)
    {subClose : List Nat → List Nat}
    (hSubC : ∀ x S, (∀ s ∈ S, atomHolds M x s) → ∀ s ∈ subClose S, atomHolds M x s)
    (x : M.E) (T : List Nat) (hT : ∀ s ∈ T, atomHolds M x s) :
    ∀ s ∈ backAtoms rules subClose T, atomHolds M x s := by
  intro s hs
  rw [backAtoms, mem_dedup] at hs
  obtain ⟨pr, hpr, hs⟩ := List.mem_flatMap.mp hs
  obtain ⟨y, hxy, hy⟩ := allVals_sound hM x T hT pr hpr
  have hC := hSubC y _ hy
  split at hs
  · obtain ⟨r, hr, hs⟩ := List.mem_filterMap.mp hs
    cases r with
    | allVal b q e =>
      simp only at hs
      split at hs
      · rename_i hc
        cases hs
        exact atom_C.mpr (hM _ hr y x (atom_C.mp (hC _ hc.1)) (propInv_sound hM _ q hc.2.1 x y hxy))
      · cases hs
    | someVal b q d =>
      simp only at hs
      split at hs
      · rename_i hc
        cases hs
        obtain ⟨hb, hq, hf, _⟩ := hc
        obtain ⟨z, hyz, hdz⟩ := hM _ hr y (atom_C.mp (hC _ hb))
        have hyx := propInv_sound hM _ q hq x y hxy
        have hxz := funcUp_sound hM hf y x z hyx hyz
        exact atom_C.mpr (hxz ▸ hdz)
      · cases hs
    | someValRev a q e =>
      simp only at hs
      split at hs
      · rename_i hc
        cases hs
        obtain ⟨hin, hq, _⟩ := hc
        have hxq := propUp_sound hM _ q hq x y hxy
        rcases hin with he | ⟨htr, hti⟩
        · exact atom_C.mpr (hM _ hr x ⟨y, hxq, atom_C.mp (hC _ he)⟩)
        · obtain ⟨z, hyz, hez⟩ := transIn_sound hM y _ hC hti
          exact atom_C.mpr (hM _ hr x ⟨z, hM _ htr x y z hxq hyz, hez⟩)
      · cases hs
    | _ => simp at hs
  · simp at hs

theorem valClash_sound {M : Model} {rules : List Rule} (hM : Sat M rules)
    {subClose : List Nat → List Nat} {subClash : List Nat → Bool}
    (hSubC : ∀ x S, (∀ s ∈ S, atomHolds M x s) → ∀ s ∈ subClose S, atomHolds M x s)
    (hSubK : ∀ x T, (∀ s ∈ T, atomHolds M x s) → subClash T = true → False)
    (x : M.E) (T : List Nat) (hT : ∀ s ∈ T, atomHolds M x s)
    (h : valClash rules subClose subClash T = true) : False := by
  rw [valClash, Bool.and_eq_true, List.any_eq_true] at h
  obtain ⟨pr, hpr, hk⟩ := h.2
  obtain ⟨y, _, hy⟩ := freeVals_sound hM x T hT pr hpr
  exact hSubK y _ (hSubC y _ hy) hk

theorem loopProps_sound {M : Model} {rules : List Rule} (hM : Sat M rules) (x : M.E)
    (T : List Nat) (hT : ∀ s ∈ T, atomHolds M x s) :
    ∀ q ∈ loopProps rules T, M.rel q x x := by
  intro q hq
  rw [loopProps, mem_dedup] at hq
  obtain ⟨k, hk, hq⟩ := List.mem_flatMap.mp hq
  split at hq
  · rename_i hc
    obtain ⟨h0, htr, hinv⟩ := hc
    have htrans := hM _ htr
    have hx := hT _ hk
    unfold atomHolds at hx
    simp only [h0, ↓reduceIte] at hx
    have hloop : M.rel (k / 3) x x := by
      split at hx
      · obtain ⟨y, hy⟩ := hx
        exact htrans x y x hy (propInv_sound hM _ _ hinv x y hy)
      · obtain ⟨y, hy⟩ := hx
        exact htrans x y x (propInv_sound hM _ _ hinv y x hy) hy
    exact propUp_sound hM _ q hq x x hloop
  · simp at hq

theorem loopAtoms_holds {M : Model} {rules : List Rule} (hM : Sat M rules)
    (x : M.E) (T : List Nat) (hT : ∀ s ∈ T, atomHolds M x s) :
    ∀ s ∈ loopAtoms rules T, atomHolds M x s := by
  intro s hs
  have hL := loopProps_sound hM x T hT
  unfold loopAtoms at hs
  generalize loopProps rules T = L at hs hL
  cases L with
  | nil => simp at hs
  | cons q0 L' =>
    simp only [mem_dedup] at hs
    obtain ⟨r, hr, hs⟩ := List.mem_filterMap.mp hs
    cases r with
    | allVal b q e =>
      simp only at hs
      split at hs
      · rename_i hc
        cases hs
        exact atom_C.mpr (hM _ hr x x (atom_C.mp (hT _ hc.1)) (hL q hc.2.1))
      · cases hs
    | someValRev a q e =>
      simp only at hs
      split at hs
      · rename_i hc
        cases hs
        exact atom_C.mpr (hM _ hr x ⟨x, hL q hc.2.1, atom_C.mp (hT _ hc.1)⟩)
      · cases hs
    | someVal b q d =>
      simp only at hs
      split at hs
      · rename_i hc
        cases hs
        obtain ⟨hb, hq, hf, _⟩ := hc
        obtain ⟨z, hxz, hdz⟩ := hM _ hr x (atom_C.mp (hT _ hb))
        have heq := funcUp_sound hM hf x x z (hL q hq) hxz
        exact atom_C.mpr (heq ▸ hdz)
      · cases hs
    | _ => simp at hs

theorem loopClash_sound {M : Model} {rules : List Rule} (hM : Sat M rules)
    (x : M.E) (T : List Nat) (hT : ∀ s ∈ T, atomHolds M x s)
    (h : loopClash rules T = true) : False := by
  rw [loopClash, List.any_eq_true] at h
  obtain ⟨q, hq, hi⟩ := h
  simp only [decide_eq_true_eq] at hi
  exact hM _ hi x (loopProps_sound hM x T hT q hq)

theorem selfClash_sound {M : Model} {rules : List Rule} (hM : Sat M rules)
    (x : M.E) (T : List Nat) (hT : ∀ s ∈ T, atomHolds M x s)
    (h : selfClash rules T = true) : False := by
  rw [selfClash, List.any_eq_true] at h
  obtain ⟨r, hr, h⟩ := h
  cases r with
  | self a p =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
    obtain ⟨ha, r', hr', hq⟩ := h
    cases r' with
    | irrefl q =>
      simp only [decide_eq_true_eq] at hq
      exact hM _ hr' x (propUp_sound hM p q hq x x (hM _ hr x (atom_C.mp (hT _ ha))))
    | _ => simp at hq
  | refl p =>
    simp only [List.any_eq_true] at h
    obtain ⟨r', hr', hq⟩ := h
    cases r' with
    | irrefl q =>
      simp only [decide_eq_true_eq] at hq
      exact hM _ hr' x (propUp_sound hM p q hq x x (hM _ hr x))
    | _ => simp at hq
  | _ => simp at h

theorem selfClash_core {rules : List Rule} (hcore : ∀ r ∈ rules, r.isCore = true) (T : List Nat) :
    selfClash rules T = false := by
  rw [selfClash, List.any_eq_false]
  intro r hr
  have h := hcore r hr
  cases r <;> simp_all [Rule.isCore]

/-- In each disjunction of `splitsOf`, some branch holds. -/
theorem splitsOf_sound {M : Model} {rules : List Rule} (hM : Sat M rules)
    (x : M.E) (T : List Nat) (hT : ∀ s ∈ T, atomHolds M x s) :
    ∀ sp ∈ splitsOf rules T, ∃ B ∈ sp, ∀ s ∈ B, atomHolds M x s := by
  intro sp hsp
  obtain ⟨r, hr, hsp⟩ := List.mem_filterMap.mp hsp
  cases r with
  | comp a b =>
    simp only at hsp
    split at hsp
    · cases hsp
    · cases hsp
      by_cases hb : M.cls b x
      · exact ⟨[3 * b], by simp, by simpa using atom_C.mpr hb⟩
      · exact ⟨[3 * a], by simp, by simpa using atom_C.mpr ((hM _ hr x).mpr hb)⟩
  | maxCardRev a q n =>
    cases n with
    | succ n => simp at hsp
    | zero =>
      simp only at hsp
      split at hsp
      · cases hsp
      · cases hsp
        by_cases hq : ∃ y, M.rel q x y
        · exact ⟨[3 * q + 1], by simp, by simpa using atom_H.mpr hq⟩
        · refine ⟨[3 * a], by simp, ?_⟩
          simp only [List.mem_singleton, forall_eq]
          apply atom_C.mpr
          apply hM _ hr x
          intro l _ hall
          cases l with
          | nil => simp
          | cons y _ => exact (hq ⟨y, hall y (by simp)⟩).elim
  | allValRev a q e =>
    simp only at hsp
    split at hsp
    · cases hsp
    · cases hsp
      by_cases hq : ∃ y, M.rel q x y
      · exact ⟨[3 * q + 1], by simp, by simpa using atom_H.mpr hq⟩
      · refine ⟨[3 * a], by simp, ?_⟩
        simp only [List.mem_singleton, forall_eq]
        exact atom_C.mpr (hM _ hr x fun y hy => (hq ⟨y, hy⟩).elim)
  | domAny p as =>
    simp only at hsp
    split at hsp
    · rename_i hc
      cases hsp
      obtain ⟨y, hy⟩ := atom_H.mp (hT _ hc.1)
      obtain ⟨a, ha, hax⟩ := hM _ hr x y hy
      exact ⟨[3 * a], List.mem_map.mpr ⟨a, ha, rfl⟩, by simpa using atom_C.mpr hax⟩
    · cases hsp
  | rngAny p as =>
    simp only at hsp
    split at hsp
    · rename_i hc
      cases hsp
      obtain ⟨y, hy⟩ := atom_I.mp (hT _ hc.1)
      obtain ⟨a, ha, hax⟩ := hM _ hr y x hy
      exact ⟨[3 * a], List.mem_map.mpr ⟨a, ha, rfl⟩, by simpa using atom_C.mpr hax⟩
    · cases hsp
  | _ => simp at hsp

/-- When one branch of a disjunction holds, so does every atom all its live
branches derive. -/
theorem commonAtoms_holds {M : Model}
    {subClose : List Nat → List Nat} {subClash : List Nat → Bool}
    (hSubC : ∀ x S, (∀ s ∈ S, atomHolds M x s) → ∀ s ∈ subClose S, atomHolds M x s)
    (hSubK : ∀ x T, (∀ s ∈ T, atomHolds M x s) → subClash T = true → False)
    (x : M.E) (T : List Nat) (hT : ∀ s ∈ T, atomHolds M x s) (sp : List (List Nat))
    (hsp : ∃ B ∈ sp, ∀ s ∈ B, atomHolds M x s) :
    ∀ s ∈ commonAtoms subClose subClash T sp, atomHolds M x s := by
  intro s hs
  obtain ⟨B, hB, hBx⟩ := hsp
  have hCB : ∀ u ∈ subClose (B ++ T), atomHolds M x u := by
    apply hSubC x
    intro u hu; rcases List.mem_append.mp hu with hu | hu
    · exact hBx u hu
    · exact hT u hu
  have hnotk : subClash (subClose (B ++ T)) = false := by
    cases h : subClash (subClose (B ++ T)) with
    | false => rfl
    | true => exact (hSubK x _ hCB h).elim
  have hmem : subClose (B ++ T) ∈ liveBranches subClose subClash T sp := by
    rw [liveBranches, List.mem_filter]
    exact ⟨List.mem_map.mpr ⟨B, hB, rfl⟩, by simp [hnotk]⟩
  unfold commonAtoms at hs
  generalize liveBranches subClose subClash T sp = live at hs hmem
  cases live with
  | nil => simp at hs
  | cons C0 rest =>
    simp only [List.mem_filter, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hs
    rcases List.mem_cons.mp hmem with hEq | hRest
    · rw [← hEq] at hs; exact hCB s hs.1
    · exact hCB s (hs.2.2 _ hRest)

theorem splitStep_holds {M : Model} {rules : List Rule} (hM : Sat M rules)
    {subClose : List Nat → List Nat} {subClash : List Nat → Bool}
    (hSubC : ∀ x S, (∀ s ∈ S, atomHolds M x s) → ∀ s ∈ subClose S, atomHolds M x s)
    (hSubK : ∀ x T, (∀ s ∈ T, atomHolds M x s) → subClash T = true → False)
    (x : M.E) (T : List Nat) (hT : ∀ s ∈ T, atomHolds M x s) :
    ∀ s ∈ splitStep rules subClose subClash T, atomHolds M x s := by
  intro s hs
  rw [splitStep, mem_dedup] at hs
  obtain ⟨sp, hsp, hs⟩ := List.mem_flatMap.mp hs
  exact commonAtoms_holds hSubC hSubK x T hT sp (splitsOf_sound hM x T hT sp hsp) s hs

theorem splitClash_sound {M : Model} {rules : List Rule} (hM : Sat M rules)
    {subClose : List Nat → List Nat} {subClash : List Nat → Bool}
    (hSubC : ∀ x S, (∀ s ∈ S, atomHolds M x s) → ∀ s ∈ subClose S, atomHolds M x s)
    (hSubK : ∀ x T, (∀ s ∈ T, atomHolds M x s) → subClash T = true → False)
    (x : M.E) (T : List Nat) (hT : ∀ s ∈ T, atomHolds M x s)
    (h : splitClash rules subClose subClash T = true) : False := by
  rw [splitClash, List.any_eq_true] at h
  obtain ⟨sp, hsp, hall⟩ := h
  obtain ⟨B, hB, hBx⟩ := splitsOf_sound hM x T hT sp hsp
  rw [List.all_eq_true] at hall
  apply hSubK x _ _ (hall B hB)
  apply hSubC x
  intro u hu; rcases List.mem_append.mp hu with hu | hu
  · exact hBx u hu
  · exact hT u hu

theorem revStep_holds {M : Model} {rules : List Rule} (hM : Sat M rules)
    {subClose : List Nat → List Nat} {subClash : List Nat → Bool}
    (hSubC : ∀ x S, (∀ s ∈ S, atomHolds M x s) → ∀ s ∈ subClose S, atomHolds M x s)
    (hSubK : ∀ x T, (∀ s ∈ T, atomHolds M x s) → subClash T = true → False)
    (x : M.E) (T : List Nat) (hT : ∀ s ∈ T, atomHolds M x s) :
    ∀ s ∈ revStep rules subClose subClash T, atomHolds M x s := by
  intro s hs
  rw [revStep, mem_dedup] at hs
  simp only [List.mem_append] at hs
  rcases hs with (((hs | hs) | hs) | hs) | hs
  · exact revStepBase_holds hM hSubC hSubK x T hT s hs
  · exact patternStep_holds hM x T hT s hs
  · exact splitStep_holds hM hSubC hSubK x T hT s hs
  · exact backAtoms_holds hM hSubC x T hT s hs
  · exact loopAtoms_holds hM x T hT s hs

theorem closeLoop_holds {M : Model} {rules : List Rule} (hM : Sat M rules)
    {subClose : List Nat → List Nat} {subClash : List Nat → Bool}
    (hSubC : ∀ x S, (∀ s ∈ S, atomHolds M x s) → ∀ s ∈ subClose S, atomHolds M x s)
    (hSubK : ∀ x T, (∀ s ∈ T, atomHolds M x s) → subClash T = true → False) :
    ∀ (k : Nat) (x : M.E) (S : List Nat), (∀ s ∈ S, atomHolds M x s) →
      ∀ s ∈ closeLoop rules subClose subClash k S, atomHolds M x s
  | 0, x, S, hS => close0_holds hM x S hS
  | k + 1, x, S, hS => by
    have hT := close0_holds hM x S hS
    simp only [closeLoop]
    split
    · exact hT
    · apply closeLoop_holds hM hSubC hSubK k x
      intro s hs
      rcases List.mem_append.mp hs with hs | hs
      · exact hT s hs
      · exact revStep_holds hM hSubC hSubK x _ hT s hs

theorem needsSeeds_sound {M : Model} {rules : List Rule} (hM : Sat M rules) (x : M.E)
    (T : List Nat) (hT : ∀ s ∈ T, atomHolds M x s) :
    ∀ seeds ∈ needsSeeds rules T, ∃ y : M.E, ∀ s ∈ seeds, atomHolds M y s := by
  intro seeds hseeds
  obtain ⟨r, hr, hseeds⟩ := List.mem_flatMap.mp hseeds
  cases r with
  | someVal a p d =>
    simp only at hseeds
    split at hseeds
    · rename_i ha; simp at hseeds; subst hseeds
      obtain ⟨y, hxy, hd⟩ := hM _ hr x (atom_C.mp (hT _ ha))
      exact ⟨y, valSeeds_holds hM x y T hT p [d] hxy (by simpa using hd)⟩
    · simp at hseeds
  | minCard a p n =>
    simp only at hseeds
    split at hseeds
    · rename_i ha; simp at hseeds; subst hseeds
      obtain ⟨l, _, hlen, hall⟩ := hM _ hr x (atom_C.mp (hT _ ha.1))
      cases l with
      | nil => simp at hlen; omega
      | cons y _ => exact ⟨y, valSeeds_holds hM x y T hT p [] (hall y (by simp)) (by simp)⟩
    · simp at hseeds
  | hasVal a p i =>
    simp only at hseeds
    split at hseeds
    · rename_i ha; simp at hseeds; subst hseeds
      have hxy := hM _ hr x (atom_C.mp (hT _ ha))
      refine ⟨M.ind i, fun s hs => ?_⟩
      rcases List.mem_append.mp hs with hs | hs
      · exact seedsInd_holds hM i s hs
      · exact valSeeds_holds hM x (M.ind i) T hT p [] hxy (by simp) s hs
    · simp at hseeds
  | hasLit a p v =>
    simp only at hseeds
    split at hseeds
    · rename_i ha; simp at hseeds; subst hseeds
      have hxy := hM _ hr x (atom_C.mp (hT _ ha))
      exact ⟨M.lit v, valSeeds_holds hM x (M.lit v) T hT p [] hxy (by simp)⟩
    · simp at hseeds
  | _ => simp at hseeds

theorem mergeClash_sound {M : Model} {rules : List Rule} (hM : Sat M rules)
    {subClose : List Nat → List Nat} {subClash : List Nat → Bool}
    (hSubC : ∀ x S, (∀ s ∈ S, atomHolds M x s) → ∀ s ∈ subClose S, atomHolds M x s)
    (hSubK : ∀ x T, (∀ s ∈ T, atomHolds M x s) → subClash T = true → False)
    (x : M.E) (T : List Nat) (hT : ∀ s ∈ T, atomHolds M x s)
    (h : mergeClash rules subClose subClash T = true) : False := by
  have hw : ∀ w ∈ (rules.filterMap fun r => match r with
      | .someVal a p d => if 3 * a ∈ T then some (p, d) else none
      | _ => none), ∃ y, M.rel w.1 x y ∧ M.cls w.2 y := by
    intro w hw
    obtain ⟨r, hr, hw⟩ := List.mem_filterMap.mp hw
    cases r with
    | someVal a p d =>
      simp only at hw
      split at hw
      · rename_i ha
        cases hw
        exact hM _ hr x (atom_C.mp (hT _ ha))
      · cases hw
    | _ => simp at hw
  simp only [mergeClash, List.any_eq_true, Bool.and_eq_true] at h
  obtain ⟨w, hwm, w', hwm', ⟨_, hamo⟩, hk⟩ := h
  obtain ⟨y, hxy, hdy⟩ := hw w hwm
  obtain ⟨y', hxy', hdy'⟩ := hw w' hwm'
  have heq := isAtMostOne_sound hM x y y' T hT hamo hxy hxy'
  subst heq
  have hds : ∀ d ∈ [w.2, w'.2], M.cls d y := by
    intro d hd; simp at hd; rcases hd with rfl | rfl <;> assumption
  exact hSubK y _ (hSubC y _ (valSeeds_holds hM x y T hT w.1 _ hxy hds)) hk

theorem backAllClash_sound {M : Model} {rules : List Rule} (hM : Sat M rules)
    {subClose : List Nat → List Nat}
    (hSubC : ∀ x S, (∀ s ∈ S, atomHolds M x s) → ∀ s ∈ subClose S, atomHolds M x s)
    (x : M.E) (T : List Nat) (hT : ∀ s ∈ T, atomHolds M x s)
    (h : backAllClash rules subClose T = true) : False := by
  simp only [backAllClash, Bool.and_eq_true, List.any_eq_true] at h
  obtain ⟨_, pr, hpr, _, r, hr, hk⟩ := h
  obtain ⟨y, hxy, hy⟩ := allVals_sound hM x T hT pr hpr
  have hC := hSubC y _ hy
  cases r with
  | allValRev a q e =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
    obtain ⟨⟨⟨he, hq⟩, hamo⟩, ho⟩ := hk
    have hna := outsideOf_sound hM y _ hC ho
    have hyx : M.rel q y x := propInv_sound hM pr.1 q hq x y hxy
    apply hna
    apply hM _ hr y
    intro z hyz
    have hzx := isAtMostOne_sound hM y z x _ hC hamo hyz hyx
    rw [hzx]
    exact atom_C.mp (hT _ he)
  | _ => simp at hk

theorem clashStep_sound {M : Model} {rules : List Rule} (hM : Sat M rules)
    {subClose : List Nat → List Nat} {subClash : List Nat → Bool}
    (hSubC : ∀ x S, (∀ s ∈ S, atomHolds M x s) → ∀ s ∈ subClose S, atomHolds M x s)
    (hSubK : ∀ x T, (∀ s ∈ T, atomHolds M x s) → subClash T = true → False)
    (x : M.E) (T : List Nat) (hT : ∀ s ∈ T, atomHolds M x s)
    (h : clashStep rules subClose subClash T = true) : False := by
  simp only [clashStep, Bool.or_eq_true] at h
  rcases h with (((((((h | h) | hsplit) | hval) | hloop) | hself) | hmerge) | hback) | h
  · exact clashC_sound hM x T hT h
  · obtain ⟨seeds, hseeds, hk⟩ := List.any_eq_true.mp h
    obtain ⟨y, hy⟩ := needsSeeds_sound hM x T hT seeds hseeds
    exact hSubK y _ (hSubC y seeds hy) hk
  · exact splitClash_sound hM hSubC hSubK x T hT hsplit
  · exact valClash_sound hM hSubC hSubK x T hT hval
  · exact loopClash_sound hM x T hT hloop
  · exact selfClash_sound hM x T hT hself
  · exact mergeClash_sound hM hSubC hSubK x T hT hmerge
  · exact backAllClash_sound hM hSubC x T hT hback
  · obtain ⟨r, hr, hu⟩ := List.any_eq_true.mp h
    cases r with
    | union a bs =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hu
      obtain ⟨ha, hall⟩ := hu
      obtain ⟨b, hb, hbx⟩ := hM _ hr x (atom_C.mp (hT _ ha))
      have hS : ∀ s ∈ 3 * b :: T, atomHolds M x s := by
        intro s hs; rcases List.mem_cons.mp hs with rfl | hs
        · exact atom_C.mpr hbx
        · exact hT s hs
      exact hSubK x _ (hSubC x _ hS) (hall b hb)
    | oneOf a is =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hu
      obtain ⟨ha, hall⟩ := hu
      obtain ⟨i, hi, hxi⟩ := (hM _ hr x).mp (atom_C.mp (hT _ ha))
      have hS : ∀ s ∈ seedsInd rules i ++ T, atomHolds M x s := by
        intro s hs; rcases List.mem_append.mp hs with hs | hs
        · exact hxi ▸ seedsInd_holds hM i s hs
        · exact hT s hs
      exact hSubK x _ (hSubC x _ hS) (hall i hi)
    | _ => simp at hu

theorem engine_sound {M : Model} {rules : List Rule} (hM : Sat M rules) :
    ∀ d : Nat,
      (∀ x S, (∀ s ∈ S, atomHolds M x s) → ∀ s ∈ (engine rules d).1 S, atomHolds M x s) ∧
      (∀ x T, (∀ s ∈ T, atomHolds M x s) → (engine rules d).2 T = true → False)
  | 0 => ⟨fun x S hS => close0_holds hM x S hS, fun x T hT h => clashC_sound hM x T hT h⟩
  | d + 1 => by
    obtain ⟨ihC, ihK⟩ := engine_sound hM d
    refine ⟨fun x S hS => closeLoop_holds hM ihC ihK _ x S hS,
            fun x T hT h => clashStep_sound hM ihC ihK x T hT h⟩

/-- Every atom of `closureWith d` of atoms that hold also holds. -/
theorem closureWith_holds {M : Model} {rules : List Rule} (hM : Sat M rules) (d : Nat) (x : M.E)
    (S : List Nat) (hS : ∀ s ∈ S, atomHolds M x s) :
    ∀ s ∈ closureWith d rules S, atomHolds M x s :=
  (engine_sound hM d).1 x S hS

theorem clashWWith_sound {M : Model} {rules : List Rule} (hM : Sat M rules) (d : Nat) (x : M.E)
    (T : List Nat) (hT : ∀ s ∈ T, atomHolds M x s) (h : clashWWith d rules T = true) : False :=
  (engine_sound hM d).2 x T hT h

/-- Every atom of the closure of atoms that hold also holds. -/
theorem closure_holds {M : Model} {rules : List Rule} (hM : Sat M rules) (x : M.E)
    (S : List Nat) (hS : ∀ s ∈ S, atomHolds M x s) :
    ∀ s ∈ closure rules S, atomHolds M x s :=
  closureWith_holds hM witnessDepth x S hS

theorem clashW_sound {M : Model} {rules : List Rule} (hM : Sat M rules) (x : M.E)
    (T : List Nat) (hT : ∀ s ∈ T, atomHolds M x s) (h : clashW rules T = true) : False :=
  clashWWith_sound hM witnessDepth x T hT h

theorem splitsOf_core {rules : List Rule} (hcore : ∀ r ∈ rules, r.isCore = true) (T : List Nat) :
    splitsOf rules T = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro sp hsp
  obtain ⟨r, hr, _⟩ := List.mem_filterMap.mp hsp
  have h := hcore r hr
  cases r <;> simp_all [Rule.isCore]

theorem backRelevant_core {rules : List Rule} (hcore : ∀ r ∈ rules, r.isCore = true) (p : Nat) :
    backRelevant rules p = false := by
  rw [backRelevant, List.any_eq_false]
  intro r hr
  have h := hcore r hr
  cases r <;> simp_all [Rule.isCore]

theorem loopProps_core {rules : List Rule} (hcore : ∀ r ∈ rules, r.isCore = true) (T : List Nat) :
    loopProps rules T = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro q hq
  rw [loopProps, mem_dedup] at hq
  obtain ⟨k, _, hq⟩ := List.mem_flatMap.mp hq
  split at hq
  · rename_i hc
    have h := hcore _ hc.2.1
    simp [Rule.isCore] at h
  · simp at hq

theorem mergeClash_core {rules : List Rule} (hcore : ∀ r ∈ rules, r.isCore = true)
    (subC : List Nat → List Nat) (subK : List Nat → Bool) (T : List Nat) :
    mergeClash rules subC subK T = false := by
  rw [mergeClash, List.any_eq_false]
  intro w hw
  obtain ⟨r, hr, _⟩ := List.mem_filterMap.mp hw
  have h := hcore r hr
  cases r <;> simp_all [Rule.isCore]

theorem revStep_core {rules : List Rule} (hcore : ∀ r ∈ rules, r.isCore = true)
    (subC : List Nat → List Nat) (subK : List Nat → Bool) (T : List Nat) :
    revStep rules subC subK T = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro s hs
  rw [revStep, mem_dedup] at hs
  simp only [List.mem_append] at hs
  rcases hs with (((hs | hs) | hs) | hs) | hs
  · rw [revStepBase, mem_dedup] at hs
    obtain ⟨r, hr, hs⟩ := List.mem_flatMap.mp hs
    have h := hcore r hr
    cases r with
    | sub | disj | subProp | dom | rng => simp at hs
    | _ => simp [Rule.isCore] at h
  · rw [patternStep, mem_dedup] at hs
    simp only [List.mem_append] at hs
    rcases hs with hs | hs
    · obtain ⟨r, hr, hs⟩ := List.mem_flatMap.mp hs
      have h := hcore r hr
      cases r with
      | maxCardRev | allValRev | someVal => simp [Rule.isCore] at h
      | _ => simp at hs
    · rw [compBackStep_core hcore] at hs
      simp at hs
  · rw [splitStep, splitsOf_core hcore, List.flatMap_nil] at hs
    simp [dedup] at hs
  · rw [backAtoms, mem_dedup] at hs
    obtain ⟨pr, _, hs⟩ := List.mem_flatMap.mp hs
    rw [backRelevant_core hcore] at hs
    simp at hs
  · rw [loopAtoms, loopProps_core hcore] at hs
    simp at hs

theorem needsSeeds_core {rules : List Rule} (hcore : ∀ r ∈ rules, r.isCore = true) (T : List Nat) :
    needsSeeds rules T = [] := by
  simp only [needsSeeds, List.flatMap_eq_nil_iff]
  intro r hr
  have := hcore r hr
  cases r <;> simp_all [Rule.isCore]

theorem engine_core {rules : List Rule} (hcore : ∀ r ∈ rules, r.isCore = true) :
    ∀ d : Nat,
      (∀ S, (engine rules d).1 S = reach (ruleEdges rules) S) ∧
      (∀ T, (engine rules d).2 T = clashC rules T)
  | 0 => ⟨fun S => close0_core hcore S, fun _ => rfl⟩
  | d + 1 => by
    constructor
    · intro S
      simp only [engine, closeLoop, revStep_core hcore, ite_true, close0_core hcore]
    · intro T
      have hall : rules.all Rule.isCore = true := List.all_eq_true.mpr hcore
      simp only [engine, clashStep, needsSeeds_core hcore, splitClash, splitsOf_core hcore,
        valClash, backAllClash, hall, loopClash, loopProps_core hcore, selfClash_core hcore,
        mergeClash_core hcore, List.any_nil, Bool.or_false,
        Bool.not_true, Bool.false_and]
      rw [Bool.or_eq_left_iff_imp]
      intro h
      obtain ⟨r, hr, h'⟩ := List.any_eq_true.mp h
      have hc := hcore r hr
      cases r with
      | sub | disj | subProp | dom | rng => simp at h'
      | _ => simp [Rule.isCore] at hc

theorem closureWith_core {rules : List Rule} (hcore : ∀ r ∈ rules, r.isCore = true) (d : Nat) (S : List Nat) :
    closureWith d rules S = reach (ruleEdges rules) S := (engine_core hcore d).1 S

theorem clashWWith_core {rules : List Rule} (hcore : ∀ r ∈ rules, r.isCore = true) (d : Nat) (T : List Nat) :
    clashWWith d rules T = clashC rules T := (engine_core hcore d).2 T

theorem closure_core {rules : List Rule} (hcore : ∀ r ∈ rules, r.isCore = true) (S : List Nat) :
    closure rules S = reach (ruleEdges rules) S := closureWith_core hcore witnessDepth S

theorem clashW_core {rules : List Rule} (hcore : ∀ r ∈ rules, r.isCore = true) (T : List Nat) :
    clashW rules T = clashC rules T := clashWWith_core hcore witnessDepth T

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
  | diffInd j k =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact hM _ hr rfl
  | disjProp p q =>
    simp only [List.any_eq_true] at h
    obtain ⟨r', hr', h'⟩ := h
    cases r' with
    | edge p1 j k =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h'
      obtain ⟨rfl, r'', hr'', h''⟩ := h'
      cases r'' with
      | edge p2 j2 k2 =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h''
        obtain ⟨⟨⟨rfl, rfl⟩, hp⟩, hq⟩ := h''
        exact hM _ hr _ _ (propUp_sound hM p1 p hp _ _ (hM _ hr')) (propUp_sound hM p2 q hq _ _ (hM _ hr''))
      | _ => simp at h''
    | _ => simp at h'
  | attr p j v =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
    obtain ⟨rfl, r', hr', h'⟩ := h
    cases r' with
    | enum q vals =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
        decide_eq_false_iff_not] at h'
      obtain ⟨hq, hv⟩ := h'
      have hrel := propUp_sound hM p q hq (M.ind j) (M.lit v) (hM _ hr)
      obtain ⟨v', hv', heq⟩ := hM _ hr' _ _ hrel
      have := M.lit_inj _ _ heq
      subst this; exact hv hv'
    | attr p2 j2 v2 =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
        decide_eq_false_iff_not] at h'
      obtain ⟨⟨rfl, hne⟩, hamo⟩ := h'
      have heq := isAtMostOne_sound hM _ (M.lit v) (M.lit v2) S hS hamo (hM _ hr) (hM _ hr')
      exact hne (M.lit_inj v v2 heq)
    | _ => simp at h'
  | edge p j k =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
    obtain ⟨rfl, r', hr', h'⟩ := h
    cases r' with
    | irrefl q =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
      obtain ⟨rfl, hq⟩ := h'
      exact hM _ hr' _ (propUp_sound hM p q hq _ _ (hM _ hr))
    | edge p2 j2 k2 =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h'
      obtain ⟨⟨rfl, hamo⟩, r'', hr'', h''⟩ := h'
      cases r'' with
      | diffInd d1 d2 =>
        have heq := isAtMostOne_sound hM _ (M.ind k) (M.ind k2) S hS hamo (hM _ hr) (hM _ hr')
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h''
        rcases h'' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hM _ hr'' heq
        · exact hM _ hr'' heq.symm
      | _ => simp at h''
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

/-- A contradiction found by derivation at depth `d` means there is no model. -/
theorem inconsBWith_sound {M : Model} {rules : List Rule} (hM : Sat M rules) {d : Nat}
    (h : inconsBWith d rules = true) : False := by
  simp only [inconsBWith, Bool.or_eq_true, List.any_eq_true] at h
  rcases h with (h | ⟨i, _, h⟩) | ⟨r, hr, h⟩
  · exact unitClash_sound hM h
  · have hS := closureWith_holds hM d (M.ind i) _ (seedsInd_holds hM i)
    rcases h with h | h
    · exact clashWWith_sound hM d _ _ hS h
    · exact clashFact_sound hM i _ hS h
  · cases r with
    | overlap a b =>
      obtain ⟨x, ha, hb⟩ := hM _ hr
      have hS := closureWith_holds hM d x [3 * a, 3 * b] (by
        intro s hs; simp at hs
        rcases hs with rfl | rfl
        · exact atom_C.mpr ha
        · exact atom_C.mpr hb)
      exact clashWWith_sound hM d x _ hS h
    | _ => simp at h

/-- A contradiction found by derivation means there is no model. -/
theorem inconsB_sound {M : Model} {rules : List Rule} (hM : Sat M rules)
    (h : inconsB rules = true) : False :=
  inconsBWith_sound hM h

/-- The subject of a `p` pair has every atom of `subjWith`. -/
theorem subjWith_holds {M : Model} {rules : List Rule} (hM : Sat M rules) (d : Nat) {p : Nat}
    {x y : M.E} (hxy : M.rel p x y) : ∀ s ∈ subjWith d rules p, atomHolds M x s :=
  closureWith_holds hM d x _ (by intro s hs; simp at hs; subst hs; exact atom_H.mpr ⟨y, hxy⟩)

/-- The value of a `p` pair has every atom of `valWith`. -/
theorem valWith_holds {M : Model} {rules : List Rule} (hM : Sat M rules) (d : Nat) {p : Nat}
    {x y : M.E} (hxy : M.rel p x y) : ∀ s ∈ valWith d rules p, atomHolds M y s :=
  closureWith_holds hM d y _
    (valSeeds_holds hM x y _ (subjWith_holds hM d hxy) p [] hxy (by simp))

/-- An unusable property has no pair. -/
theorem unusableWith_sound {M : Model} {rules : List Rule} (hM : Sat M rules) {d p : Nat}
    (h : unusableWith d rules p = true) (x y : M.E) (hxy : M.rel p x y) : False := by
  simp only [unusableWith, Bool.or_eq_true] at h
  rcases h with h | h
  · exact clashWWith_sound hM d x _ (subjWith_holds hM d hxy) h
  · exact clashWWith_sound hM d y _ (valWith_holds hM d hxy) h

theorem isAtMostOneSubj_sound {M : Model} {rules : List Rule} (hM : Sat M rules)
    (x y z : M.E) (T V : List Nat) (hx : ∀ s ∈ T, atomHolds M x s) (hy : ∀ s ∈ T, atomHolds M y s)
    (hz : ∀ s ∈ V, atomHolds M z s) {p : Nat} (h : isAtMostOneSubj rules T V p = true)
    (hxz : M.rel p x z) (hyz : M.rel p y z) : x = y := by
  simp only [isAtMostOneSubj, List.any_eq_true] at h
  obtain ⟨r, hr, h⟩ := h
  cases r with
  | func f =>
    simp only [decide_eq_true_eq] at h
    exact hM _ hr z x y (propInv_sound hM p f h x z hxz) (propInv_sound hM p f h y z hyz)
  | maxCard b f m =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hm, hb⟩, hf⟩ := h
    have h1 := propInv_sound hM p f hf x z hxz
    have h2 := propInv_sound hM p f hf y z hyz
    apply Classical.byContradiction
    intro hne
    have hnd : ([x, y] : List M.E).Nodup := by simp [hne]
    have hall : ∀ w ∈ ([x, y] : List M.E), M.rel f z w := by
      intro w hw; simp at hw; rcases hw with rfl | rfl <;> assumption
    have hle := hM _ hr z (atom_C.mp (hz _ hb)) [x, y] hnd hall
    simp at hle; omega
  | key a q =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact hM _ hr x y z (atom_C.mp (hx _ h.1)) (atom_C.mp (hy _ h.1))
      (propUp_sound hM p q h.2 x z hxz) (propUp_sound hM p q h.2 y z hyz)
  | _ => simp at h

/-- A derived property rule holds in every model. -/
theorem derivesProp_sound {M : Model} {rules : List Rule} (hM : Sat M rules) {d : Nat}
    {r : PropRule} (h : derivesProp d rules r = true) : r.holds M := by
  cases r with
  | dom p a =>
    intro x y hxy
    simp only [derivesProp, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · exact atom_C.mp (subjWith_holds hM d hxy _ h)
    · exact (unusableWith_sound hM h x y hxy).elim
  | rng p a =>
    intro x y hxy
    simp only [derivesProp, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · exact atom_C.mp (valWith_holds hM d hxy _ h)
    · exact (unusableWith_sound hM h x y hxy).elim
  | subProp p q =>
    intro x y hxy
    simp only [derivesProp, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · exact propUp_sound hM p q h x y hxy
    · exact (unusableWith_sound hM h x y hxy).elim
  | func p =>
    intro x y z hxy hxz
    simp only [derivesProp, Bool.or_eq_true] at h
    rcases h with h | h
    · exact isAtMostOne_sound hM x y z _ (subjWith_holds hM d hxy) h hxy hxz
    · exact (unusableWith_sound hM h x y hxy).elim
  | invFunc p =>
    intro x y z hxz hyz
    simp only [derivesProp, Bool.or_eq_true] at h
    rcases h with h | h
    · exact isAtMostOneSubj_sound hM x y z _ _ (subjWith_holds hM d hxz) (subjWith_holds hM d hyz)
        (valWith_holds hM d hxz) h hxz hyz
    · exact (unusableWith_sound hM h x z hxz).elim
  | symm p =>
    intro x y hxy
    simp only [derivesProp, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · exact propInv_sound hM p p h x y hxy
    · exact (unusableWith_sound hM h x y hxy).elim
  | trans p =>
    intro x y z hxy hyz
    simp only [derivesProp, Bool.or_eq_true, List.any_eq_true] at h
    rcases h with ⟨r, hr, h⟩ | h
    · cases r with
      | trans q =>
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact propUp_sound hM q p h2 x z
            (hM _ hr x y z (propUp_sound hM p q h1 x y hxy) (propUp_sound hM p q h1 y z hyz))
        · exact propInv_sound hM q p h2 z x
            (hM _ hr z y x (propInv_sound hM p q h1 y z hyz) (propInv_sound hM p q h1 x y hxy))
      | _ => simp at h
    · exact (unusableWith_sound hM h x y hxy).elim
  | irrefl p =>
    intro x hxx
    simp only [derivesProp, Bool.or_eq_true, List.any_eq_true] at h
    rcases h with (⟨r, hr, h⟩ | h) | h
    · cases r with
      | irrefl q =>
        simp only [decide_eq_true_eq] at h
        exact hM _ hr x (propUp_sound hM p q h x x hxx)
      | disjProp a b =>
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hM _ hr x x (propUp_sound hM p a h1 x x hxx) (propInv_sound hM p b h2 x x hxx)
        · exact hM _ hr x x (propInv_sound hM p a h1 x x hxx) (propUp_sound hM p b h2 x x hxx)
      | _ => simp at h
    · refine clashWWith_sound hM d x _ (closureWith_holds hM d x _ ?_) h
      intro s hs; simp at hs
      rcases hs with rfl | rfl
      · exact atom_H.mpr ⟨x, hxx⟩
      · exact atom_I.mpr ⟨x, hxx⟩
    · exact unusableWith_sound hM h x x hxx
  | disjProp p q =>
    intro x y hxy hq
    simp only [derivesProp, Bool.or_eq_true, List.any_eq_true] at h
    rcases h with (((⟨r, hr, h⟩ | h) | h) | h) | h
    · cases r with
      | disjProp a b =>
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
        rcases h with ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩
        · exact hM _ hr x y (propUp_sound hM p a h1 x y hxy) (propUp_sound hM q b h2 x y hq)
        · exact hM _ hr x y (propUp_sound hM q a h1 x y hq) (propUp_sound hM p b h2 x y hxy)
        · exact hM _ hr y x (propInv_sound hM p a h1 x y hxy) (propInv_sound hM q b h2 x y hq)
        · exact hM _ hr y x (propInv_sound hM q a h1 x y hq) (propInv_sound hM p b h2 x y hxy)
      | _ => simp at h
    · refine clashWWith_sound hM d x _ (closureWith_holds hM d x _ ?_) h
      intro s hs; simp at hs
      rcases hs with rfl | rfl
      · exact atom_H.mpr ⟨y, hxy⟩
      · exact atom_H.mpr ⟨y, hq⟩
    · refine clashWWith_sound hM d y _ (closureWith_holds hM d y _ ?_) h
      intro s hs; simp at hs
      rcases hs with rfl | rfl
      · exact atom_I.mpr ⟨x, hxy⟩
      · exact atom_I.mpr ⟨x, hq⟩
    · exact unusableWith_sound hM h x y hxy
    · exact unusableWith_sound hM h x y hq
  | unusable p =>
    intro x y hxy
    simp only [derivesProp] at h
    exact unusableWith_sound hM h x y hxy

/-- Derivation at arbitrary depth `d` is sound: a derived claim holds in every model. -/
theorem derivesWith_sound {d : Nat} {rules : List Rule} {c : Claim}
    (h : derivesWith d rules c = true) : Entails rules c := by
  intro M hM
  simp only [derivesWith, Bool.or_eq_true] at h
  rcases h with h | h
  · exact (inconsBWith_sound hM h).elim
  cases c with
  | sub a b =>
    intro x hx
    have hS := closureWith_holds hM d x [3 * a] (by intro s hs; simp at hs; subst hs; exact atom_C.mpr hx)
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · exact atom_C.mp (hS _ h)
    · exact (clashWWith_sound hM d x _ hS h).elim
  | disj a b =>
    intro x ha hb
    have hS := closureWith_holds hM d x [3 * a, 3 * b] (by
      intro s hs; simp at hs
      rcases hs with rfl | rfl
      · exact atom_C.mpr ha
      · exact atom_C.mpr hb)
    exact clashWWith_sound hM d x _ hS h
  | empty a =>
    intro x ha
    have hS := closureWith_holds hM d x [3 * a] (by intro s hs; simp at hs; subst hs; exact atom_C.mpr ha)
    exact clashWWith_sound hM d x _ hS h
  | incons => simp at h
  | prop r => exact derivesProp_sound hM h

/-- Derivation is sound: a derived claim holds in every model. -/
theorem derives_sound {rules : List Rule} {c : Claim} (h : derives rules c = true) :
    Entails rules c :=
  derivesWith_sound h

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
    m.toModel.cls a x ↔ m.holdsCls a x = true := Iff.rfl
@[simp] theorem toModel_rel {m : FinModel} {p : Nat} {x y : Elt} :
    m.toModel.rel p x y ↔ (p, x, y) ∈ m.rel := Iff.rfl
@[simp] theorem toModel_ind {m : FinModel} {i : Nat} : m.toModel.ind i = m.ind i := rfl
@[simp] theorem toModel_lit {m : FinModel} {v : String} : m.toModel.lit v = Elt.val v := rfl
@[simp] theorem toModel_unitOf {m : FinModel} {p : Nat} : m.toModel.unitOf p = m.unitOf p := rfl

theorem holdsCls_of_not_cofin {m : FinModel} {a : Nat} {x : Elt} (h : a ∉ m.cofin) :
    m.holdsCls a x = true ↔ (a, x) ∈ m.cls := by
  simp [FinModel.holdsCls, h]

theorem holdsCls_of_cofin {m : FinModel} {a : Nat} {x : Elt} (h : a ∈ m.cofin) :
    m.holdsCls a x = true ↔ (a, x) ∉ m.cls := by
  simp [FinModel.holdsCls, h]

theorem checkRule_sound {m : FinModel} {r : Rule} (h : m.checkRule r = true) :
    r.holds m.toModel := by
  cases r with
  | sub a b =>
    dsimp only [Rule.holds, FinModel.toModel]
    intro x hx
    simp only [FinModel.checkRule] at h
    split at h
    · rename_i hac
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
      obtain ⟨hbc, hall⟩ := h
      rw [holdsCls_of_cofin hbc]
      rw [holdsCls_of_cofin hac] at hx
      intro hbx
      have := hall _ hbx; simp at this; exact hx this
    · rename_i hna
      simp only [List.all_eq_true] at h
      rw [holdsCls_of_not_cofin hna] at hx
      have := h _ hx; simp at this; exact this
  | disj a b =>
    dsimp only [Rule.holds, FinModel.toModel]
    intro x ha hb
    simp only [FinModel.checkRule] at h
    split at h
    · rename_i hac
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.all_eq_true] at h
      obtain ⟨hnb, hall⟩ := h
      rw [holdsCls_of_cofin hac] at ha
      rw [holdsCls_of_not_cofin hnb] at hb
      have := hall _ hb; simp at this; exact ha this
    · rename_i hna
      simp only [List.all_eq_true] at h
      rw [holdsCls_of_not_cofin hna] at ha
      have := h _ ha; simp at this
      rw [hb] at this; cases this
  | subProp p q =>
    dsimp only [Rule.holds, FinModel.toModel]
    intro x y hxy
    simp only [FinModel.checkRule, List.all_eq_true] at h
    have := h _ hxy; simp at this; exact this
  | dom p a =>
    dsimp only [Rule.holds, FinModel.toModel]
    intro x y hxy
    simp only [FinModel.checkRule, List.all_eq_true] at h
    have := h _ hxy; simp at this; exact this
  | rng p a =>
    dsimp only [Rule.holds, FinModel.toModel]
    intro x y hxy
    simp only [FinModel.checkRule, List.all_eq_true] at h
    have := h _ hxy; simp at this; exact this
  | domAny p as =>
    dsimp only [Rule.holds, FinModel.toModel]
    intro x y hxy
    simp only [FinModel.checkRule, List.all_eq_true] at h
    have := h _ hxy; simp at this
    obtain ⟨a, ha, hc⟩ := this; exact ⟨a, ha, hc⟩
  | rngAny p as =>
    dsimp only [Rule.holds, FinModel.toModel]
    intro x y hxy
    simp only [FinModel.checkRule, List.all_eq_true] at h
    have := h _ hxy; simp at this
    obtain ⟨a, ha, hc⟩ := this; exact ⟨a, ha, hc⟩
  | minCard a p n =>
    dsimp only [Rule.holds, FinModel.toModel]
    intro x hx
    simp only [FinModel.checkRule, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, List.all_eq_true] at h
    obtain ⟨hna, hall⟩ := h
    rw [holdsCls_of_not_cofin hna] at hx
    have := hall _ hx; simp at this
    exact ⟨m.succ p x, nodup_succ, this, fun y hy => mem_succ.mp hy⟩
  | maxCard a p n =>
    dsimp only [Rule.holds, FinModel.toModel]
    intro x hx l hnd hall
    simp only [FinModel.checkRule, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, List.all_eq_true] at h
    obtain ⟨hna, hchk⟩ := h
    rw [holdsCls_of_not_cofin hna] at hx
    have h1 := hchk _ hx; simp at h1
    have hsub : ∀ y ∈ l, y ∈ m.succ p x := fun y hy => mem_succ.mpr (hall y hy)
    have h2 := @List.Nodup.length_le_of_subset Elt l (m.succ p x) hnd hsub
    exact Nat.le_trans h2 h1
  | enum p vals =>
    dsimp only [Rule.holds, FinModel.toModel]
    intro x y hxy
    simp only [FinModel.checkRule, List.all_eq_true] at h
    have := h _ hxy; simp at this
    obtain ⟨v, hv, rfl⟩ := this; exact ⟨v, hv, rfl⟩
  | key a p =>
    dsimp only [Rule.holds, FinModel.toModel]
    intro x x' y hx hx' hxy hx'y
    simp only [FinModel.checkRule, List.all_eq_true] at h
    have h1 := h _ hxy
    simp only [decide_true, Bool.not_true, Bool.false_or, hx, List.all_eq_true] at h1
    have h2 := h1 _ hx'y
    simp only [decide_true, Bool.not_true, Bool.false_or, hx', decide_eq_true_eq] at h2
    exact h2.symm
  | irrefl p =>
    dsimp only [Rule.holds, FinModel.toModel]
    intro x hxx
    simp only [FinModel.checkRule, List.all_eq_true] at h
    have := h _ hxx; simp at this
  | defn a b p v =>
    dsimp only [Rule.holds, FinModel.toModel]
    intro x
    simp only [FinModel.checkRule, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, List.all_eq_true] at h
    obtain ⟨⟨hna, h1⟩, h2⟩ := h
    constructor
    · intro hx
      rw [holdsCls_of_not_cofin hna] at hx
      have := h1 _ hx; simp at this; exact this
    · rintro ⟨hb, hv⟩
      have := h2 _ hv
      simp only [decide_true, Bool.not_true, Bool.false_or, hb] at this
      exact this
  | unit p u =>
    simp [FinModel.checkRule] at h; exact h
  | sameUnit p q =>
    simp [FinModel.checkRule] at h; exact h
  | overlap a b =>
    dsimp only [Rule.holds, FinModel.toModel]
    simp only [FinModel.checkRule, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, List.any_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨ha, hb⟩ | ⟨hna, e, he, rfl, hb⟩
    · exact ⟨.node 0, ha, hb⟩
    · exact ⟨e.2, (holdsCls_of_not_cofin hna).mpr he, hb⟩
  | isA i a =>
    simp [FinModel.checkRule] at h; exact h
  | notA i a =>
    dsimp only [Rule.holds, FinModel.toModel]
    simp only [FinModel.checkRule, Bool.not_eq_true'] at h
    intro hc; rw [hc] at h; cases h
  | edge p i j =>
    simp [FinModel.checkRule] at h; exact h
  | attr p i v =>
    simp [FinModel.checkRule] at h; exact h
  | someVal a p d =>
    dsimp only [Rule.holds, FinModel.toModel]
    intro x hx
    simp only [FinModel.checkRule, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, List.all_eq_true] at h
    obtain ⟨hna, hall⟩ := h
    rw [holdsCls_of_not_cofin hna] at hx
    have h1 := hall _ hx
    simp at h1
    obtain ⟨_, _, y, hr, ⟨rfl, rfl⟩, hd⟩ := h1
    exact ⟨y, hr, hd⟩
  | allVal a p d =>
    dsimp only [Rule.holds, FinModel.toModel]
    intro x y hx hxy
    simp only [FinModel.checkRule, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, List.all_eq_true] at h
    obtain ⟨hna, hall⟩ := h
    rw [holdsCls_of_not_cofin hna] at hx
    have h1 := hall _ hx
    simp only [decide_true, Bool.not_true, Bool.false_or, List.all_eq_true] at h1
    have h2 := h1 _ hxy
    simp only [decide_true, Bool.not_true, Bool.false_or] at h2
    exact h2
  | inter a bs =>
    dsimp only [Rule.holds, FinModel.toModel]
    intro x hx
    simp only [FinModel.checkRule] at h
    cases hf : bs.find? (fun b => !(b ∈ m.cofin)) with
    | none => rw [hf] at h; simp at h
    | some b =>
      rw [hf] at h
      simp only [List.all_eq_true] at h
      have hbf := List.mem_of_find?_eq_some hf
      have hnb : b ∉ m.cofin := by
        have := List.find?_some hf; simpa using this
      have hbx := (holdsCls_of_not_cofin hnb).mp (hx b hbf)
      have h1 := h _ hbx
      have hall : (bs.all fun c => m.holdsCls c x) = true :=
        List.all_eq_true.mpr fun c hc => hx c hc
      simp only [decide_true, Bool.not_true, Bool.false_or, hall] at h1
      exact h1
  | hasVal a p i =>
    dsimp only [Rule.holds, FinModel.toModel]
    intro x hx
    simp only [FinModel.checkRule, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, List.all_eq_true] at h
    obtain ⟨hna, hall⟩ := h
    rw [holdsCls_of_not_cofin hna] at hx
    have := hall _ hx; simp at this; exact this
  | hasLit a p v =>
    dsimp only [Rule.holds, FinModel.toModel]
    intro x hx
    simp only [FinModel.checkRule, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, List.all_eq_true] at h
    obtain ⟨hna, hall⟩ := h
    rw [holdsCls_of_not_cofin hna] at hx
    have := hall _ hx; simp at this; exact this
  | union a bs =>
    dsimp only [Rule.holds, FinModel.toModel]
    intro x hx
    simp only [FinModel.checkRule, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, List.all_eq_true] at h
    obtain ⟨hna, hall⟩ := h
    rw [holdsCls_of_not_cofin hna] at hx
    have := hall _ hx; simp at this
    obtain ⟨b, hb, hc⟩ := this; exact ⟨b, hb, hc⟩
  | comp a b =>
    dsimp only [Rule.holds, FinModel.toModel]
    intro x
    simp only [FinModel.checkRule, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨⟨hdiff, hab⟩, hba⟩ := h
    have hiff : (a, x) ∈ m.cls ↔ (b, x) ∈ m.cls := by
      constructor
      · intro hax; have := hab _ hax; simp at this; exact this
      · intro hbx; have := hba _ hbx; simp at this; exact this
    by_cases ha : a ∈ m.cofin
    · have hb : b ∉ m.cofin := by
        intro hb; simp [ha, hb] at hdiff
      rw [holdsCls_of_cofin ha, holdsCls_of_not_cofin hb, hiff]
    · have hb : b ∈ m.cofin := by
        by_cases hb : b ∈ m.cofin
        · exact hb
        · simp [ha, hb] at hdiff
      rw [holdsCls_of_not_cofin ha, holdsCls_of_cofin hb, hiff]
      exact ⟨fun h hn => hn h, fun hn => Classical.byContradiction hn⟩
  | inv p q =>
    dsimp only [Rule.holds, FinModel.toModel]
    intro x y
    simp only [FinModel.checkRule, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨hpq, hqp⟩ := h
    constructor
    · intro hxy; have := hpq _ hxy; simp at this; exact this
    · intro hyx; have := hqp _ hyx; simp at this; exact this
  | trans p =>
    dsimp only [Rule.holds, FinModel.toModel]
    intro x y z hxy hyz
    simp only [FinModel.checkRule, List.all_eq_true] at h
    have h1 := h _ hxy
    simp only [decide_true, Bool.not_true, Bool.false_or, List.all_eq_true] at h1
    have h2 := h1 _ hyz
    simp at h2; exact h2
  | symm p =>
    dsimp only [Rule.holds, FinModel.toModel]
    intro x y hxy
    simp only [FinModel.checkRule, List.all_eq_true] at h
    have := h _ hxy; simp at this; exact this
  | someValRev a p d =>
    dsimp only [Rule.holds, FinModel.toModel]
    rintro x ⟨y, hxy, hdy⟩
    simp only [FinModel.checkRule, List.all_eq_true] at h
    have h1 := h _ hxy
    simp only [decide_true, Bool.not_true, Bool.false_or, hdy] at h1
    exact h1
  | allValRev a p d =>
    dsimp only [Rule.holds, FinModel.toModel]
    intro x hall
    simp only [FinModel.checkRule, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨hac, hchk⟩ := h
    rw [holdsCls_of_cofin hac]
    intro hax
    have h1 := hchk _ hax
    simp only [decide_true, Bool.not_true, Bool.false_or, List.any_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, Bool.not_eq_true'] at h1
    obtain ⟨r, hr, ⟨rfl, rfl⟩, hnd⟩ := h1
    have hdy := hall r.2.2 hr
    rw [hdy] at hnd; cases hnd
  | hasValRev a p i =>
    dsimp only [Rule.holds, FinModel.toModel]
    intro x hxi
    simp only [FinModel.checkRule, List.all_eq_true] at h
    have h1 := h _ hxi; simp at h1; exact h1
  | hasLitRev a p v =>
    dsimp only [Rule.holds, FinModel.toModel]
    intro x hxv
    simp only [FinModel.checkRule, List.all_eq_true] at h
    have h1 := h _ hxv; simp at h1; exact h1
  | minCardRev a p n =>
    dsimp only [Rule.holds, FinModel.toModel]
    rintro x ⟨l, hnd, hlen, hall⟩
    simp only [FinModel.checkRule] at h
    split at h
    · rename_i hn0; subst hn0
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
      obtain ⟨hac, hchk⟩ := h
      rw [holdsCls_of_cofin hac]
      intro hax
      have := hchk _ hax; simp at this
    · rename_i hn0
      cases l with
      | nil => simp at hlen; omega
      | cons y rest =>
        have hxy : (p, x, y) ∈ m.rel := hall y (by simp)
        have hsub : ∀ z ∈ y :: rest, z ∈ m.succ p x := fun z hz => mem_succ.mpr (hall z hz)
        have hle := Nat.le_trans hlen (@List.Nodup.length_le_of_subset Elt (y :: rest) (m.succ p x) hnd hsub)
        simp only [List.all_eq_true] at h
        have h1 := h _ hxy
        simp only [decide_true, Bool.not_true, Bool.false_or, hle] at h1
        exact h1
  | func p =>
    dsimp only [Rule.holds, FinModel.toModel]
    intro x y z hxy hxz
    simp only [FinModel.checkRule, List.all_eq_true] at h
    have h1 := h _ hxy
    simp only [decide_true, Bool.not_true, Bool.false_or, List.all_eq_true] at h1
    have h2 := h1 _ hxz
    simp only [decide_true, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h2
    exact h2.symm
  | maxCardRev a p n =>
    dsimp only [Rule.holds, FinModel.toModel]
    intro x hmax
    simp only [FinModel.checkRule, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨hac, hchk⟩ := h
    rw [holdsCls_of_cofin hac]
    intro hax
    have h1 := hchk _ hax
    simp only [decide_true, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h1
    have hle := hmax (m.succ p x) nodup_succ (fun y hy => mem_succ.mp hy)
    omega
  | oneOf a is =>
    dsimp only [Rule.holds, FinModel.toModel]
    intro x
    simp only [FinModel.checkRule, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, List.all_eq_true] at h
    obtain ⟨⟨hna, hfwd⟩, hrev⟩ := h
    rw [holdsCls_of_not_cofin hna]
    constructor
    · intro hax
      have h1 := hfwd _ hax
      simp only [decide_true, Bool.not_true, Bool.false_or, List.any_eq_true, decide_eq_true_eq] at h1
      exact h1
    · rintro ⟨i, hi, rfl⟩
      have h1 := hrev i hi
      simpa using h1
  | diffInd i j =>
    dsimp only [Rule.holds, FinModel.toModel]
    simp only [FinModel.checkRule, Bool.not_eq_true', decide_eq_false_iff_not] at h
    exact h
  | chain p q r =>
    dsimp only [Rule.holds, FinModel.toModel]
    intro x y z hxy hyz
    simp only [FinModel.checkRule, List.all_eq_true] at h
    have h1 := h _ hxy
    simp only [decide_true, Bool.not_true, Bool.false_or, List.all_eq_true] at h1
    have h2 := h1 _ hyz
    simp at h2; exact h2
  | disjProp p q =>
    dsimp only [Rule.holds, FinModel.toModel]
    intro x y hxy hq
    simp only [FinModel.checkRule, List.all_eq_true] at h
    have h1 := h _ hxy
    simp [hq] at h1
  | self a p =>
    dsimp only [Rule.holds, FinModel.toModel]
    intro x hx
    simp only [FinModel.checkRule, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, List.all_eq_true] at h
    obtain ⟨hna, hall⟩ := h
    rw [holdsCls_of_not_cofin hna] at hx
    have := hall _ hx
    simpa using this
  | selfRev a p =>
    dsimp only [Rule.holds, FinModel.toModel]
    intro x hxx
    simp only [FinModel.checkRule, List.all_eq_true] at h
    have := h _ hxx
    simpa using this
  | refl _ =>
    simp [FinModel.checkRule] at h

theorem checkAll_sound {m : FinModel} {rules : List Rule} (h : m.checkAll rules = true) :
    Sat m.toModel rules := by
  intro r hr
  simp only [FinModel.checkAll, List.all_eq_true] at h
  exact checkRule_sound (h r hr)

/-- A pair the checker finds breaks the property rule in the model. -/
theorem violatesProp_sound {m : FinModel} {r : PropRule} (h : m.violatesProp r = true) :
    ¬ r.holds m.toModel := by
  intro hc
  cases r with
  | dom p a =>
    simp only [FinModel.violatesProp, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true'] at h
    obtain ⟨⟨_, x, y⟩, he, rfl, hn⟩ := h
    have : m.holdsCls a x = true := hc x y he
    simp [this] at hn
  | rng p a =>
    simp only [FinModel.violatesProp, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true'] at h
    obtain ⟨⟨_, x, y⟩, he, rfl, hn⟩ := h
    have : m.holdsCls a y = true := hc x y he
    simp [this] at hn
  | subProp p q =>
    simp only [FinModel.violatesProp, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true', decide_eq_false_iff_not] at h
    obtain ⟨⟨_, x, y⟩, he, rfl, hn⟩ := h
    exact hn (hc x y he)
  | func p =>
    simp only [FinModel.violatesProp, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true', decide_eq_false_iff_not] at h
    obtain ⟨⟨_, x, y⟩, he, rfl, ⟨_, x', z⟩, he', ⟨rfl, rfl⟩, hn⟩ := h
    exact hn (hc _ y z he he')
  | invFunc p =>
    simp only [FinModel.violatesProp, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true', decide_eq_false_iff_not] at h
    obtain ⟨⟨_, x, z⟩, he, rfl, ⟨_, y, z'⟩, he', ⟨rfl, rfl⟩, hn⟩ := h
    exact hn (hc x y _ he he')
  | symm p =>
    simp only [FinModel.violatesProp, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true', decide_eq_false_iff_not] at h
    obtain ⟨⟨_, x, y⟩, he, rfl, hn⟩ := h
    exact hn (hc x y he)
  | trans p =>
    simp only [FinModel.violatesProp, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true', decide_eq_false_iff_not] at h
    obtain ⟨⟨_, x, y⟩, he, rfl, ⟨_, y', z⟩, he', ⟨rfl, rfl⟩, hn⟩ := h
    exact hn (hc x _ z he he')
  | irrefl p =>
    simp only [FinModel.violatesProp, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨_, x, y⟩, he, rfl, hxy⟩ := h
    have hxy : x = y := hxy
    subst hxy
    exact hc x he
  | disjProp p q =>
    simp only [FinModel.violatesProp, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨_, x, y⟩, he, rfl, hq⟩ := h
    exact hc x y he hq
  | unusable p =>
    simp only [FinModel.violatesProp, List.any_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨_, x, y⟩, he, rfl⟩ := h
    exact hc x y he

theorem violates_sound {m : FinModel} {c : Claim} (h : m.violates c = true) :
    ¬ c.holds m.toModel := by
  cases c with
  | sub a b =>
    dsimp only [Claim.holds, FinModel.toModel]
    simp only [FinModel.violates, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, List.any_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨ha, hb⟩ | ⟨hna, e, he, rfl, hb⟩
    · intro hc; have := hc (.node 0) ha; rw [this] at hb; cases hb
    · intro hc; have := hc e.2 ((holdsCls_of_not_cofin hna).mpr he); rw [this] at hb; cases hb
  | disj a b =>
    dsimp only [Claim.holds, FinModel.toModel]
    simp only [FinModel.violates, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, List.any_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨ha, hb⟩ | ⟨hna, e, he, rfl, hb⟩
    · intro hc; exact hc (.node 0) ha hb
    · intro hc; exact hc e.2 ((holdsCls_of_not_cofin hna).mpr he) hb
  | empty a =>
    dsimp only [Claim.holds, FinModel.toModel]
    simp only [FinModel.violates, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, List.any_eq_true, decide_eq_true_eq] at h
    rcases h with ha | ⟨hna, e, he, rfl⟩
    · intro hc; exact hc (.node 0) ha
    · intro hc; exact hc e.2 ((holdsCls_of_not_cofin hna).mpr he)
  | incons => intro hc; exact hc
  | prop r => exact violatesProp_sound h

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

theorem coreModel_cofin {rules : List Rule} {c : Claim} :
    (coreModel rules c).cofin = [] := rfl

theorem coreModel_holdsCls {rules : List Rule} {c : Claim} {a : Nat} {x : Elt} :
    (coreModel rules c).holdsCls a x = decide ((a, x) ∈ (coreModel rules c).cls) := by
  simp [FinModel.holdsCls, coreModel_cofin]

theorem coreModel_check {rules : List Rule} {c : Claim}
    (hcore : ∀ r ∈ rules, r.isCore = true)
    (hclash : clashC rules (reach (ruleEdges rules) c.seeds) = false) :
    (coreModel rules c).checkAll rules = true := by
  simp only [FinModel.checkAll, List.all_eq_true]
  intro r hr
  have hc := hcore r hr
  cases r with
  | sub a b =>
    simp only [FinModel.checkRule, coreModel_cofin, List.not_mem_nil, ite_false,
      coreModel_holdsCls, List.all_eq_true]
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
    simp only [FinModel.checkRule, coreModel_cofin, List.not_mem_nil, ite_false,
      coreModel_holdsCls, List.all_eq_true]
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

theorem coreModel_violates {rules : List Rule} {c : Claim} (hcls : c.isClass = true)
    (hnot : ∀ a b, c = Claim.sub a b → 3 * b ∉ reach (ruleEdges rules) [3 * a]) :
    (coreModel rules c).violates c = true := by
  cases c with
  | sub a b =>
    simp only [FinModel.violates, coreModel_holdsCls, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
    left
    refine ⟨coreModel_cls.mpr ⟨rfl, mem_reach_of_mem (by simp [Claim.seeds])⟩, ?_⟩
    intro hb
    obtain ⟨_, hb⟩ := coreModel_cls.mp hb
    exact hnot a b rfl (by simpa [Claim.seeds] using hb)
  | disj a b =>
    simp only [FinModel.violates, coreModel_holdsCls, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq]
    left
    exact ⟨coreModel_cls.mpr ⟨rfl, mem_reach_of_mem (by simp [Claim.seeds])⟩,
           coreModel_cls.mpr ⟨rfl, mem_reach_of_mem (by simp [Claim.seeds])⟩⟩
  | empty a =>
    simp only [FinModel.violates, coreModel_holdsCls, Bool.or_eq_true, decide_eq_true_eq]
    left
    exact coreModel_cls.mpr ⟨rfl, mem_reach_of_mem (by simp [Claim.seeds])⟩
  | incons => rfl
  | prop r => cases hcls

end MetaOntology
