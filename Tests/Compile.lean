import MetaOntology

/-!
# Compile-time checks

These run when `lake test` builds the test executable. `#guard_msgs` fails the
build if the output differs, so the eight theorems use only Lean's three
standard axioms, and the sample claims below are checked by the kernel
(`decide +kernel`, never `native_decide`).
-/

namespace Tests
open MetaOntology

/-- info: 'MetaOntology.proved_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms proved_sound
/-- info: 'MetaOntology.refuted_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms refuted_sound
/-- info: 'MetaOntology.core_decided' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms core_decided
/-- info: 'MetaOntology.preserve_comp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms preserve_comp
/-- info: 'MetaOntology.verified_symmetry' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms verified_symmetry
/-- info: 'MetaOntology.no_way_back' depends on axioms: [propext] -/
#guard_msgs in #print axioms no_way_back
/-- info: 'MetaOntology.question_transfer' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms question_transfer
/-- info: 'MetaOntology.witness_consistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms witness_consistent

/-- Kernel proof: a chain of subclass rules. -/
theorem kernel_chain : Entails [.sub 0 1, .sub 1 2] (.sub 0 2) :=
  proved_sound' (by decide +kernel)

/-- Kernel proof: a class below two disjoint classes is empty. -/
theorem kernel_empty : Entails [.sub 0 1, .sub 0 2, .disj 1 2] (.empty 0) :=
  proved_sound' (by decide +kernel)

/-- Kernel proof: at least two values and at most one value contradict. -/
theorem kernel_card : Entails [.minCard 0 5 2, .maxCard 1 6 1, .sub 0 1, .subProp 5 6] (.empty 0) :=
  proved_sound' (by decide +kernel)

/-- Kernel proof: a case in two disjoint classes. -/
theorem kernel_case : Entails [.isA 7 0, .isA 7 1, .disj 0 1] .incons :=
  proved_sound' (by decide +kernel)

/-- Kernel proof: different units joined by a mapping. -/
theorem kernel_unit : Entails [.unit 3 "EUR", .unit 4 "USD", .sameUnit 3 4] .incons :=
  proved_sound' (by decide +kernel)

/-- Kernel proof: every `p` value of a 3 is a 1, some `p` value of a 3 is a
2, and 1 and 2 are disjoint: 3 is empty. -/
theorem kernel_all_some : Entails [.disj 1 2, .allVal 3 5 1, .someVal 3 5 2] (.empty 3) :=
  proved_sound' (by decide +kernel)

/-- Kernel proof: 0 is exactly the things in 1 and 2, so 4 (below both) is a 0. -/
theorem kernel_inter : Entails [.sub 0 1, .sub 0 2, .inter 0 [1, 2], .sub 4 1, .sub 4 2] (.sub 4 0) :=
  proved_sound' (by decide +kernel)

/-- Refutation beyond the core: a required value in its own class. -/
example : (judge [.someVal 0 5 1, .allVal 0 5 2] (.empty 0)).isRefuted = true := by decide +kernel

/-- Refutation: the judge's countermodel is checked by the kernel. -/
example : (judge [.sub 0 1] (.sub 1 0)).isRefuted = true := by decide +kernel

-- The axioms of a kernel proof above.
/-- info: 'Tests.kernel_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms kernel_card

def compileChecks : String :=
  "axioms of the 8 theorems: propext, Classical.choice, Quot.sound only; kernel proofs: kernel_chain, kernel_empty, kernel_card, kernel_case, kernel_unit, kernel_all_some, kernel_inter"

end Tests
