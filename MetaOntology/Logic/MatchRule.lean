/-!
# When AI-typed cases may back a 'match'

A 'same' mapping X = Y between classes with cases on both sides is a match only
when the cases single out the target (`MetaOntology/Engine/Run.lean`, `analyze`).
When an AI put the things into the classes (a case's `by`), equal case sets are
one more AI judgment: the typer read the same names and descriptions the
proposal did. Such cases **test** a mapping; they never **ground** it
(`bench/realdata/match-rules.md`, Part 2, rule `tests_only`):

1. something other than the cases must have proposed the mapping (an AI
   proposal, a shared name or label, an `iri`);
2. no other class of either ontology may hold the same cases and pass every
   check in that side's place, whatever the definitions say;
3. on each side, the cases must refute 'same' with some parent, child or
   sibling of that side's class.

A mapping some shared thing of which a person or an unmarked file puts in both
classes is not AI-typed, and a mapping a person or a declaration vouches for is
left alone: the rule changes nothing there.

`sameReason` is the status rule the engine runs for an accepted 'same' mapping
(`none`: match). The theorems say what a match it gives guarantees
(`sameReason_match`), that the rule is exactly the condition `Independent`
(`check_none_iff`), that it does not depend on which ontology comes first
(`check_swap`, `sameReason_swap`), and that it leaves alone the mappings it is
not about (`check_not_ai`, `check_vouched`).
-/

namespace MetaOntology
namespace MatchRule

/-- What the rule reads about one side of a 'same' mapping between classes. -/
structure Side where
  /-- another class of this side's ontology holds the same cases and passes
  every check in this side's place -/
  rival : Bool := false
  /-- the cases refute 'same' between the other side's class and some parent,
  child or sibling of this side's class -/
  neighbourRefuted : Bool := true
  deriving DecidableEq, Repr, Inhabited

/-- What the rule reads about a 'same' mapping X = Y between classes. -/
structure Input where
  /-- every thing X and Y share is, on at least one side, in its class only by
  an AI's typing -/
  aiTyped : Bool := false
  /-- a person or a declaration backs the mapping -/
  vouched : Bool := false
  /-- something other than the cases proposed it -/
  otherGround : Bool := true
  src : Side := {}
  dst : Side := {}
  deriving DecidableEq, Repr, Inhabited

/-- The part of the rule a mapping fails; `onTarget` names the side. -/
inductive Fail where
  | noOtherGround
  | rival (onTarget : Bool)
  | noNeighbourRefuted (onTarget : Bool)
  deriving DecidableEq, Repr, Inhabited

/-- The part a mapping fails, the target's side before the source's; `none` when
the cases may back a match. -/
def check (i : Input) : Option Fail :=
  if !i.aiTyped || i.vouched then none
  else if !i.otherGround then some .noOtherGround
  else if i.dst.rival then some (.rival true)
  else if i.src.rival then some (.rival false)
  else if !i.dst.neighbourRefuted then some (.noNeighbourRefuted true)
  else if !i.src.neighbourRefuted then some (.noNeighbourRefuted false)
  else none

/-- The condition the rule stands for: the cases are not AI-typed, or a person or
a declaration vouches for the mapping, or another ground proposed it, no rival
holds the same cases on either side, and a neighbour is refuted on each side. -/
def Independent (i : Input) : Prop :=
  i.aiTyped = false ∨ i.vouched = true ∨
    (i.otherGround = true ∧ i.src.rival = false ∧ i.dst.rival = false ∧
      i.src.neighbourRefuted = true ∧ i.dst.neighbourRefuted = true)

/-- The same mapping read the other way round: Y = X. -/
def Input.swap (i : Input) : Input := { i with src := i.dst, dst := i.src }

/-- The reason an accepted 'same' mapping is not a match, or `none` for a match:
no cases in one class of an ontology with cases, no wrong substitute caught, a
rival the definitions do not out-rank, then the rule above. -/
def sameReason (noCases : Bool) (caught : Nat) (defRival : Bool) (i : Input) : Option String :=
  if noCases then some "no_cases"
  else if caught = 0 then some "power_zero"
  else if defRival then some "indistinguishable"
  else if (check i).isSome then some "cases_not_independent"
  else none

/-- The rule gives no failure exactly when the condition holds. -/
theorem check_none_iff (i : Input) : check i = none ↔ Independent i := by
  obtain ⟨a, v, g, ⟨sr, sn⟩, ⟨dr, dn⟩⟩ := i
  cases a <;> cases v <;> cases g <;> cases sr <;> cases sn <;> cases dr <;> cases dn <;>
    simp [check, Independent]

/-- The verdict does not depend on which ontology comes first. -/
theorem check_swap (i : Input) : (check i.swap).isNone = (check i).isNone := by
  obtain ⟨a, v, g, ⟨sr, sn⟩, ⟨dr, dn⟩⟩ := i
  cases a <;> cases v <;> cases g <;> cases sr <;> cases sn <;> cases dr <;> cases dn <;>
    simp [check, Input.swap]

/-- Where no shared thing rests on an AI's typing alone, the rule changes nothing. -/
theorem check_not_ai (i : Input) (h : i.aiTyped = false) : check i = none := by
  simp [check, h]

/-- A person's or a declaration's word leaves the mapping to the other checks. -/
theorem check_vouched (i : Input) (h : i.vouched = true) : check i = none := by
  simp [check, h]

/-- A match the status rule gives has cases in both classes, a caught substitute,
no rival the definitions leave standing, and meets the independence condition. -/
theorem sameReason_match {noCases : Bool} {caught : Nat} {defRival : Bool} {i : Input}
    (h : sameReason noCases caught defRival i = none) :
    noCases = false ∧ 0 < caught ∧ defRival = false ∧ Independent i := by
  unfold sameReason at h
  cases noCases <;> simp at h
  by_cases hc : caught = 0 <;> simp [hc] at h
  cases defRival <;> simp at h
  refine ⟨rfl, Nat.pos_of_ne_zero hc, rfl, (check_none_iff i).1 ?_⟩
  cases e : check i <;> simp_all

/-- The status rule gives the same reason whichever ontology comes first. -/
theorem sameReason_swap (noCases : Bool) (caught : Nat) (defRival : Bool) (i : Input) :
    sameReason noCases caught defRival i.swap = sameReason noCases caught defRival i := by
  have h := check_swap i
  unfold sameReason
  cases e1 : check i.swap <;> cases e2 : check i <;> simp_all

end MatchRule
end MetaOntology
