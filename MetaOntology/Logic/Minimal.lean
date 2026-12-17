import MetaOntology.Logic.Soundness

/-!
# Minimal rule sets, proved by countermodels

A report item names the rules behind it. `minimal_of_witnesses` turns "remove any
one of them and the item goes away" into a theorem: when every rule `r` of a set
`S` has a finite model that meets every other rule of `S` and breaks the claim,
no proper subset of `S` entails the claim. The guarantee covers every proper
subset, not only the sets one rule short.

`minimalCheck` is the computation the engine and `cert-verify` run on the models
the report carries, one per rule in the order of the rules; `minimal_of_check`
says what its `true` means.
-/

namespace MetaOntology

/-- Every rule of `S` is needed: for each `r ∈ S` a finite model meets the rest of
`S` and breaks `c`. Then no subset of `S` that misses a rule of `S` entails `c`. -/
theorem minimal_of_witnesses {S : List Rule} {c : Claim}
    (hw : ∀ r ∈ S, ∃ m : FinModel, (m.checkAll (S.erase r) && m.violates c) = true)
    {T : List Rule} (hsub : ∀ x ∈ T, x ∈ S) (hmiss : ∃ r ∈ S, r ∉ T) :
    ¬ Entails T c := by
  intro hT
  obtain ⟨r, hrS, hrT⟩ := hmiss
  obtain ⟨m, hm⟩ := hw r hrS
  simp only [Bool.and_eq_true] at hm
  have hsat : Sat m.toModel (S.erase r) := checkAll_sound hm.1
  have hsatT : Sat m.toModel T := by
    intro x hx
    have hne : x ≠ r := fun h => hrT (h ▸ hx)
    exact hsat x ((List.mem_erase_of_ne hne).mpr (hsub x hx))
  exact violates_sound hm.2 (hT m.toModel hsatT)

/-- The models of a minimality certificate, one per rule of `S` in order: the
`i`-th meets every rule of `S` but the `i`-th and breaks `c`. -/
def minimalCheck (S : List Rule) (c : Claim) (ms : List FinModel) : Bool :=
  ms.length == S.length && (S.zip ms).all fun p => p.2.checkAll (S.erase p.1) && p.2.violates c

theorem exists_mem_zip_of_mem {α β : Type} :
    ∀ {S : List α} {ms : List β}, S.length ≤ ms.length → ∀ r ∈ S, ∃ m, (r, m) ∈ S.zip ms
  | [], _, _, r, h => by simp at h
  | _ :: _, [], hl, _, _ => by simp at hl
  | s :: S, m :: ms, hl, r, h => by
    simp only [List.zip_cons_cons, List.mem_cons] at h ⊢
    rcases h with rfl | h
    · exact ⟨m, Or.inl rfl⟩
    · have hl' : S.length ≤ ms.length := by simp at hl; omega
      obtain ⟨m', hm'⟩ := exists_mem_zip_of_mem hl' r h
      exact ⟨m', Or.inr hm'⟩

/-- What a passing `minimalCheck` means: no subset of `S` that misses a rule of
`S` entails `c`. -/
theorem minimal_of_check {S : List Rule} {c : Claim} {ms : List FinModel}
    (h : minimalCheck S c ms = true)
    {T : List Rule} (hsub : ∀ x ∈ T, x ∈ S) (hmiss : ∃ r ∈ S, r ∉ T) :
    ¬ Entails T c := by
  simp only [minimalCheck, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨hlen, hall⟩ := h
  apply minimal_of_witnesses _ hsub hmiss
  intro r hr
  obtain ⟨m, hm⟩ := exists_mem_zip_of_mem (ms := ms) (by omega) r hr
  exact ⟨m, by simpa only [Bool.and_eq_true] using hall _ hm⟩

end MetaOntology
