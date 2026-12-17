import Std.Data.HashSet

/-!
# Keeping the original: statement patches and source fingerprints

Two small pieces the readers and the certificate build on, each with its laws
proved here.

**Statement patches.** The statements two readings of an ontology differ by
are a patch: what to add and what to remove. `diff old new` is that patch,
`Patch.apply` applies it, `Patch.inv` undoes it. Applying `diff old new` to
`old` gives exactly the statements of `new` (`apply_diff_mem`), undoing it
from `new` gives exactly `old` back (`inv_apply_diff_mem`), and the patch is
empty exactly when both hold the same statements (`diff_isEmpty_iff`). An empty
patch leaves a list as it was, order included (`empty_apply`), so an untouched
ontology is never rewritten. `diffFast` is the hash-set version the command
runs; `diffFast_eq` proves it equal to `diff`.

**Source fingerprints.** A fingerprint list pairs each file read with the
SHA-256 of its bytes. `sourceChanges old new` names every file whose bytes
changed, went missing or were added. It is empty exactly when every file has
the same hash on both sides (`sourceChanges_nil_iff`), and it never reports a
change that is not there (`sourceChanges_changed_sound`,
`sourceChanges_removed_sound`, `sourceChanges_added_sound`).
-/

namespace MetaOntology
namespace Preserve

/-- Statements to add and statements to remove. -/
structure Patch (α : Type) where
  add : List α
  del : List α
  deriving Repr, Inhabited

section Patch

variable {α : Type} [BEq α] [LawfulBEq α]

/-- The patch from `old` to `new`. -/
def diff (old new : List α) : Patch α :=
  ⟨new.filter (fun x => !old.contains x), old.filter (fun x => !new.contains x)⟩

/-- Remove the statements of `del`, then add those of `add`. -/
def Patch.apply (p : Patch α) (g : List α) : List α :=
  g.filter (fun x => !p.del.contains x) ++ p.add

/-- The patch that undoes `p`. -/
def Patch.inv (p : Patch α) : Patch α := ⟨p.del, p.add⟩

def Patch.isEmpty (p : Patch α) : Bool := p.add.isEmpty && p.del.isEmpty

theorem apply_diff_mem (old new : List α) (x : α) :
    x ∈ (diff old new).apply old ↔ x ∈ new := by
  by_cases ho : x ∈ old <;> by_cases hn : x ∈ new <;> simp [diff, Patch.apply, ho, hn]

theorem inv_apply_diff_mem (old new : List α) (x : α) :
    x ∈ (diff old new).inv.apply new ↔ x ∈ old := by
  by_cases ho : x ∈ old <;> by_cases hn : x ∈ new <;> simp [diff, Patch.inv, Patch.apply, ho, hn]

theorem diff_isEmpty_iff (old new : List α) :
    (diff old new).isEmpty = true ↔ ∀ x, x ∈ old ↔ x ∈ new := by
  simp only [diff, Patch.isEmpty, Bool.and_eq_true, List.isEmpty_iff, List.filter_eq_nil_iff,
    Bool.not_eq_eq_eq_not, Bool.not_true]
  constructor
  · intro ⟨h1, h2⟩ x
    exact ⟨fun hx => by simpa using h2 x hx, fun hx => by simpa using h1 x hx⟩
  · intro h
    exact ⟨fun x hx => by simpa using (h x).2 hx, fun x hx => by simpa using (h x).1 hx⟩

theorem diff_self_isEmpty (g : List α) : (diff g g).isEmpty = true :=
  (diff_isEmpty_iff g g).2 fun _ => Iff.rfl

theorem empty_apply (g : List α) : (⟨[], []⟩ : Patch α).apply g = g := by
  simp [Patch.apply]

/-- `diff` over hash sets, for large readings. -/
def diffFast [Hashable α] (old new : List α) : Patch α :=
  let so := Std.HashSet.ofList old
  let sn := Std.HashSet.ofList new
  ⟨new.filter (fun x => !so.contains x), old.filter (fun x => !sn.contains x)⟩

theorem diffFast_eq [Hashable α] [LawfulHashable α] (old new : List α) :
    diffFast old new = diff old new := by
  simp [diffFast, diff, Std.HashSet.contains_ofList]

end Patch

/-! ## Source fingerprints -/

/-- The hash a fingerprint list gives a file: the first entry for it. -/
def hashOf (f : String) (l : List (String × String)) : Option String :=
  (l.find? (·.1 == f)).map (·.2)

/-- One file whose bytes are not the ones fingerprinted. -/
inductive Change where
  | changed (file was now : String)
  | removed (file was : String)
  | added (file now : String)
  deriving Repr, BEq, Inhabited, DecidableEq

def Change.file : Change → String
  | .changed f _ _ | .removed f _ | .added f _ => f

/-- Every file of `old` whose hash is not the one `new` gives, then every file
of `new` that `old` does not list. -/
def sourceChanges (old new : List (String × String)) : List Change :=
  old.filterMap (fun e => match hashOf e.1 new with
    | some h' => if h' == e.2 then none else some (.changed e.1 e.2 h')
    | none => some (.removed e.1 e.2)) ++
  new.filterMap (fun e => match hashOf e.1 old with
    | some _ => none
    | none => some (.added e.1 e.2))

theorem sourceChanges_nil_iff (old new : List (String × String)) :
    sourceChanges old new = [] ↔
      (∀ e ∈ old, hashOf e.1 new = some e.2) ∧ (∀ e ∈ new, (hashOf e.1 old).isSome) := by
  simp only [sourceChanges, List.append_eq_nil_iff, List.filterMap_eq_nil_iff]
  constructor
  · intro ⟨h1, h2⟩
    refine ⟨fun e he => ?_, fun e he => ?_⟩
    · have := h1 e he
      split at this
      · rename_i h' hh
        split at this
        · rename_i heq
          rw [hh, eq_of_beq heq]
        · exact absurd this (by simp)
      · exact absurd this (by simp)
    · have := h2 e he
      split at this
      · rename_i _ hh
        simp [hh]
      · exact absurd this (by simp)
  · intro ⟨h1, h2⟩
    refine ⟨fun e he => ?_, fun e he => ?_⟩
    · rw [h1 e he]
      simp
    · have := h2 e he
      cases hh : hashOf e.1 old with
      | none => simp [hh] at this
      | some _ => simp

theorem sourceChanges_changed_sound {old new : List (String × String)} {f was now : String}
    (h : Change.changed f was now ∈ sourceChanges old new) :
    (f, was) ∈ old ∧ hashOf f new = some now ∧ now ≠ was := by
  simp only [sourceChanges, List.mem_append, List.mem_filterMap] at h
  rcases h with ⟨e, he, hm⟩ | ⟨e, _, hm⟩
  · split at hm
    · rename_i h' hh
      split at hm
      · exact absurd hm (by simp)
      · rename_i hne
        simp only [Option.some.injEq, Change.changed.injEq] at hm
        obtain ⟨rfl, rfl, rfl⟩ := hm
        exact ⟨he, hh, fun heq => hne (by simp [heq])⟩
    · simp at hm
  · split at hm <;> simp at hm

theorem sourceChanges_removed_sound {old new : List (String × String)} {f was : String}
    (h : Change.removed f was ∈ sourceChanges old new) :
    (f, was) ∈ old ∧ hashOf f new = none := by
  simp only [sourceChanges, List.mem_append, List.mem_filterMap] at h
  rcases h with ⟨e, he, hm⟩ | ⟨e, _, hm⟩
  · split at hm
    · split at hm <;> simp at hm
    · rename_i hh
      simp only [Option.some.injEq, Change.removed.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      exact ⟨he, hh⟩
  · split at hm <;> simp at hm

theorem sourceChanges_added_sound {old new : List (String × String)} {f now : String}
    (h : Change.added f now ∈ sourceChanges old new) :
    (f, now) ∈ new ∧ hashOf f old = none := by
  simp only [sourceChanges, List.mem_append, List.mem_filterMap] at h
  rcases h with ⟨e, _, hm⟩ | ⟨e, he, hm⟩
  · split at hm
    · split at hm <;> simp at hm
    · simp at hm
  · split at hm
    · simp at hm
    · rename_i hh
      simp only [Option.some.injEq, Change.added.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      exact ⟨he, hh⟩

end Preserve
end MetaOntology
