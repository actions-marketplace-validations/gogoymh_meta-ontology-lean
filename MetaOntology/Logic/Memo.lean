/-!
# Reusing results between runs

`check --baseline <dir> --incremental` reuses what an earlier run computed when
the inputs of that computation did not change. Two small laws make that safe,
each proved here and used by the code that runs.

**Splitting the work.** The kernel proofs of a run are cut into units (one
theorem, or one closed-world source with its definitions). `split cached us`
puts the units the cache holds on one side and the units to check again on the
other. Every unit lands on exactly one side (`split_perm`, `split_mem`,
`split_disjoint`), so reusing never drops a proof from the check.

**Looking up a result.** A memo is sound for a function `f` under a key
function `key` when every result it holds is `f` of an input with that key
(`Sound`). A lookup in a sound memo gives `f` of the input (`lookup_eq`), and
storing `f x` under `key x` keeps the memo sound when the key determines the
result (`insert_sound`). The engine's keys are SHA-256 digests of the whole
input text and the engine's source, so the key determines the result up to a
hash collision.
-/

namespace MetaOntology
namespace Memo

variable {α β κ : Type}

/-- The units a cache holds, then the units to check again, each in the order given. -/
def split (cached : α → Bool) (us : List α) : List α × List α :=
  (us.filter cached, us.filter (fun u => !cached u))

/-- Both sides together are the units given, up to order. -/
theorem split_perm (cached : α → Bool) (us : List α) :
    List.Perm ((split cached us).1 ++ (split cached us).2) us := by
  simp only [split]
  exact List.filter_append_perm cached us

/-- A unit is given exactly when it is reused or checked again. -/
theorem split_mem (cached : α → Bool) (us : List α) (u : α) :
    u ∈ us ↔ u ∈ (split cached us).1 ∨ u ∈ (split cached us).2 := by
  by_cases h : cached u = true <;> simp [split, h]

/-- No unit is both reused and checked again. -/
theorem split_disjoint (cached : α → Bool) (us : List α) (u : α)
    (h : u ∈ (split cached us).1) : u ∉ (split cached us).2 := by
  simp only [split, List.mem_filter] at h ⊢
  intro h2
  simp [h.2] at h2

/-- Every result the memo holds is `f` of an input with that key. -/
def Sound (key : α → κ) (f : α → β) (m : κ → Option β) : Prop :=
  ∀ k v, m k = some v → ∀ x, key x = k → f x = v

/-- A lookup in a sound memo gives the result the function gives. -/
theorem lookup_eq {key : α → κ} {f : α → β} {m : κ → Option β} {x : α} {v : β}
    (h : Sound key f m) (hx : m (key x) = some v) : v = f x :=
  (h _ _ hx x rfl).symm

/-- Storing `f x` under `key x` keeps a memo sound when the key determines the result. -/
theorem insert_sound [DecidableEq κ] {key : α → κ} {f : α → β} {m : κ → Option β} (x : α)
    (h : Sound key f m) (hk : ∀ y, key y = key x → f y = f x) :
    Sound key f (fun k => if k = key x then some (f x) else m k) := by
  intro k v hv y hy
  by_cases e : k = key x
  · simp only [e, ite_true, Option.some.injEq] at hv
    subst hv
    exact hk y (hy.trans e)
  · simp only [e, ite_false] at hv
    exact h k v hv y hy

end Memo
end MetaOntology
