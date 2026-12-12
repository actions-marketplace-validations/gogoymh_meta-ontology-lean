/-
Probes for the meta-ontology PRD. Lean core only, no Mathlib.
Each section states one fact about delegating mapping checks to Lean.
-/

/-! ## 1. Structure cannot tell a mapping from its mirror image -/

/-- An ontology over class names `C`: declared subclass and disjointness rules. -/
structure Onto (C : Type) where
  sub : C → C → Prop
  disj : C → C → Prop

/-- An interpretation `I` (which things belong to which class) is a model when it obeys every rule. -/
def Onto.Model {C D : Type} (o : Onto C) (I : C → D → Prop) : Prop :=
  (∀ a b, o.sub a b → ∀ x, I a x → I b x) ∧
  (∀ a b, o.disj a b → ∀ x, ¬ (I a x ∧ I b x))

/-- A mapping `m` from `S` to `T` is verified when every model of `T`, read through `m`, is a model of `S`. -/
def Verified {S T : Type} (oS : Onto S) (oT : Onto T) (m : S → T) : Prop :=
  ∀ (D : Type) (I : T → D → Prop), oT.Model I → oS.Model (fun s => I (m s))

/-- A symmetry of `T`: a renaming of its classes that keeps every rule. -/
def Symmetry {T : Type} (oT : Onto T) (σ : T → T) : Prop :=
  (∀ a b, oT.sub a b → oT.sub (σ a) (σ b)) ∧ (∀ a b, oT.disj a b → oT.disj (σ a) (σ b))

/-- If `m` is verified, so is `m` followed by any symmetry of the target.
    A proof that a mapping preserves structure never says which of the two was meant. -/
theorem verified_up_to_symmetry {S T : Type} (oS : Onto S) (oT : Onto T) (m : S → T) (σ : T → T)
    (hσ : Symmetry oT σ) (hm : Verified oS oT m) : Verified oS oT (fun s => σ (m s)) := by
  intro D I hI
  have hI' : oT.Model (fun t => I (σ t)) := by
    constructor
    · intro a b hab x hx
      exact hI.1 (σ a) (σ b) (hσ.1 a b hab) x hx
    · intro a b hab x hx
      exact hI.2 (σ a) (σ b) (hσ.2 a b hab) x hx
  exact hm D (fun t => I (σ t)) hI'

/-- Concrete case: Buyer and Seller are both kinds of Party and disjoint. -/
inductive Role | party | buyer | seller
  deriving DecidableEq

def trade : Onto Role where
  sub a b := (a = .buyer ∧ b = .party) ∨ (a = .seller ∧ b = .party)
  disj a b := (a = .buyer ∧ b = .seller) ∨ (a = .seller ∧ b = .buyer)

def swap : Role → Role
  | .party => .party | .buyer => .seller | .seller => .buyer

theorem swap_is_symmetry : Symmetry trade swap := by
  constructor <;> intro a b h <;> cases a <;> cases b <;> simp_all [trade, swap]

theorem identity_verified : Verified trade trade id := fun _ _ h => h

/-- "Buyer means Seller and Seller means Buyer" passes the same check as the identity mapping. -/
theorem swapped_also_verified : Verified trade trade swap :=
  verified_up_to_symmetry trade trade id swap swap_is_symmetry identity_verified

/-! ## 2. Rules written as axioms make every claim provable -/

namespace AxiomTrap
axiom Thing : Type
axiom Customer : Thing → Prop
axiom Supplier : Thing → Prop
axiom acme : Thing
axiom customers_are_not_suppliers : ∀ t, ¬ (Customer t ∧ Supplier t)
axiom acme_is_customer : Customer acme
axiom acme_is_supplier : Supplier acme

/-- With one contradictory fact in the axioms, Lean accepts any statement at all. -/
theorem any_mapping_is_correct : (2 + 2 = 5) :=
  absurd ⟨acme_is_customer, acme_is_supplier⟩ (customers_are_not_suppliers acme)

#print axioms any_mapping_is_correct
end AxiomTrap

/-! ## 3. Going up to a more abstract layer loses what the layer does not distinguish -/

/-- If the upper layer sends two different classes to the same concept, nothing can bring them back apart. -/
theorem no_way_back {S M : Type} (up : S → M) (a b : S) (hne : a ≠ b) (hsame : up a = up b) :
    ¬ ∃ down : M → S, ∀ s, down (up s) = s := by
  intro ⟨down, h⟩
  exact hne (by rw [← h a, ← h b, hsame])

/-! ## 4. A real case: FOAF and schema.org on Person and Organization -/

inductive V | fPerson | fOrg | sPerson | sOrg
  deriving DecidableEq

/-- FOAF says Person and Organization are disjoint. schema.org has no such rule.
    Bridges: Person = Person (declared by both sides) and Organization = Organization (a candidate). -/
def merged : Onto V where
  sub a b := (a = .fPerson ∧ b = .sPerson) ∨ (a = .sPerson ∧ b = .fPerson) ∨
             (a = .fOrg ∧ b = .sOrg) ∨ (a = .sOrg ∧ b = .fOrg)
  disj a b := a = .fPerson ∧ b = .fOrg

def schemaAlone : Onto V where
  sub _ _ := False
  disj _ _ := False

/-- In every model of the merge, nothing is both a schema.org Person and a schema.org Organization. -/
theorem merge_forces_schema_disjointness {D : Type} (I : V → D → Prop) (h : merged.Model I) :
    ∀ x, ¬ (I .sPerson x ∧ I .sOrg x) := by
  intro x ⟨hp, ho⟩
  have h1 : I .fPerson x := h.1 .sPerson .fPerson (by simp [merged]) x hp
  have h2 : I .fOrg x := h.1 .sOrg .fOrg (by simp [merged]) x ho
  exact h.2 .fPerson .fOrg (by simp [merged]) x ⟨h1, h2⟩

/-- schema.org on its own allows such a thing: here is a model with one. So the rule is new. -/
theorem schema_alone_allows_overlap :
    ∃ (I : V → Unit → Prop), schemaAlone.Model I ∧ ∃ x, I .sPerson x ∧ I .sOrg x :=
  ⟨fun _ _ => True, ⟨fun _ _ h => h.elim, fun _ _ h => h.elim⟩, (), trivial, trivial⟩

#print axioms verified_up_to_symmetry
#print axioms swapped_also_verified
#print axioms no_way_back
#print axioms merge_forces_schema_disjointness
#print axioms schema_alone_allows_overlap
