import MetaOntology.Logic.Syntax

/-!
# Scoped Context Semantics & Open-World Non-Negation

Represents the seven context dimensions:
- time (`timeFrom`, `timeUntil`)
- organization (`org`)
- project (`project`)
- perspective (`perspective`)
- source (`source`)
- completeness (`completeness`: `"complete"`, `"partial"`, `"open"`)
- unit (`unit`)

Proves that conclusions in one scope do not propagate to a different scope
without an explicit justified bridge (`no_unjustified_scope_propagation`),
and that record absence does not entail negation (`open_world_absence_not_negation`).
-/

namespace MetaOntology

/-- Seven-dimensional applicability scope for ontologies, mappings, and facts. -/
structure Scope where
  timeFrom : Option String := none
  timeUntil : Option String := none
  org : Option String := none
  project : Option String := none
  perspective : Option String := none
  source : Option String := none
  completeness : String := "open"
  unit : Option String := none
  deriving Repr, BEq, DecidableEq, Inhabited, Hashable

/-- True when two optional ISO-like time intervals overlap (or are unbounded). -/
def scopeTimeOverlaps (f1 u1 f2 u2 : Option String) : Bool :=
  let disjoint12 := match u1, f2 with
    | some e, some s => e < s
    | _, _ => false
  let disjoint21 := match u2, f1 with
    | some e, some s => e < s
    | _, _ => false
  !(disjoint12 || disjoint21)

private def optDimClash (a b : Option String) : Bool :=
  match a, b with
  | some x, some y => x != y
  | _, _ => false

/-- Return the list of context dimensions where `s1` and `s2` are incompatible. -/
def Scope.mismatches (s1 s2 : Scope) : List String :=
  (if !scopeTimeOverlaps s1.timeFrom s1.timeUntil s2.timeFrom s2.timeUntil then ["time"] else []) ++
  (if optDimClash s1.org s2.org then ["org"] else []) ++
  (if optDimClash s1.project s2.project then ["project"] else []) ++
  (if optDimClash s1.perspective s2.perspective then ["perspective"] else []) ++
  (if optDimClash s1.source s2.source then ["source"] else []) ++
  (if s1.completeness != s2.completeness && s1.completeness != "open" && s2.completeness != "open" then ["completeness"] else []) ++
  (if optDimClash s1.unit s2.unit then ["unit"] else [])

/-- Two scopes are compatible when none of the seven dimensions conflict. -/
def Scope.compatible (s1 s2 : Scope) : Bool :=
  (s1.mismatches s2).isEmpty

/-- A scoped model interprets each scope independently unless bridged. -/
abbrev ScopedModel := Scope → Model

/-- A rule tagged with the scope in which it is asserted. -/
structure ScopedRule where
  scope : Scope
  rule : Rule
  deriving Repr, DecidableEq, Inhabited

/-- Satisfaction of a list of scoped rules. -/
def ScopedSat (SM : ScopedModel) (rules : List ScopedRule) : Prop :=
  ∀ sr ∈ rules, sr.rule.holds (SM sr.scope)

/-- An explicit, justified bridge allowing rules to propagate from `fromScope` to `toScope`. -/
structure ScopeBridge where
  fromScope : Scope
  toScope : Scope
  justification : String
  deriving Repr, DecidableEq, Inhabited

/-- Semantics of a justified scope bridge: every rule holding in `fromScope` holds in `toScope`. -/
def ScopeBridge.holds (SM : ScopedModel) (b : ScopeBridge) : Prop :=
  ∀ r : Rule, r.holds (SM b.fromScope) → r.holds (SM b.toScope)

/-- Without an explicit bridge, rules holding in scope `s1` do not propagate to a
distinct scope `s2`: if `rs` is satisfiable by `M1` and `r` is falsifiable by `M2`,
then `rs` at `s1` does not entail `r` at `s2`. -/
theorem no_unjustified_scope_propagation {s1 s2 : Scope} (hne : s1 ≠ s2)
    {rs : List Rule} {M1 M2 : Model} (h1 : Sat M1 rs) {r : Rule} (h2 : ¬ r.holds M2) :
    ¬ (∀ SM : ScopedModel, ScopedSat SM (rs.map (ScopedRule.mk s1)) → r.holds (SM s2)) := by
  intro hent
  let SM : ScopedModel := fun s => if s = s1 then M1 else M2
  have hsat : ScopedSat SM (rs.map (ScopedRule.mk s1)) := by
    intro sr hsr
    simp only [List.mem_map] at hsr
    obtain ⟨r0, hr0, rfl⟩ := hsr
    show r0.holds (if s1 = s1 then M1 else M2)
    simp only [ite_true]
    exact h1 r0 hr0
  have hr2 : r.holds (SM s2) := hent SM hsat
  have hneq : ¬ (s2 = s1) := fun h => hne h.symm
  simp only [SM, hneq, ite_false] at hr2
  exact h2 hr2

/-- Concrete instance: `sub a b` in scope `s1` does not propagate to `s2 ≠ s1`
without a bridge. -/
theorem no_unjustified_sub_propagation {s1 s2 : Scope} (hne : s1 ≠ s2) {a b : Nat} (hab : a ≠ b) :
    ¬ (∀ SM : ScopedModel, ScopedSat SM [⟨s1, Rule.sub a b⟩] → (Rule.sub a b).holds (SM s2)) := by
  let M1 : Model :=
    { E := String, cls := fun _ _ => True, rel := fun _ _ _ => False,
      ind := fun _ => "", lit := id, unitOf := fun _ => "", lit_inj := fun _ _ h => h }
  let M2 : Model :=
    { E := String, cls := fun c _ => c = a, rel := fun _ _ _ => False,
      ind := fun _ => "", lit := id, unitOf := fun _ => "", lit_inj := fun _ _ h => h }
  have h1 : Sat M1 [Rule.sub a b] := by
    intro r hr; simp at hr; subst hr; intro _ _; trivial
  have h2 : ¬ (Rule.sub a b).holds M2 := by
    intro h
    have hb : b = a := h "" rfl
    exact hab hb.symm
  exact no_unjustified_scope_propagation hne h1 h2

/-- With an explicit justified bridge from `s1` to `s2`, any rule holding in `s1`
validly propagates to `s2`. -/
theorem bridge_enables_propagation {SM : ScopedModel} {b : ScopeBridge}
    (hb : b.holds SM) {r : Rule} (hr : r.holds (SM b.fromScope)) :
    r.holds (SM b.toScope) :=
  hb r hr

/-- Open-world non-negation: absence of a record `isA i a` does not entail `notA i a`.
Even when other individuals are recorded, an unmentioned individual `i` can still
belong to `a`. -/
theorem open_world_absence_not_negation (i a : Nat) :
    ¬ EntailsRule [] (Rule.notA i a) := by
  intro hent
  let M : Model :=
    { E := String, cls := fun _ _ => True, rel := fun _ _ _ => False,
      ind := fun _ => "", lit := id, unitOf := fun _ => "", lit_inj := fun _ _ h => h }
  have hsat : Sat M [] := fun _ h => by simp at h
  exact hent M hsat trivial

end MetaOntology
