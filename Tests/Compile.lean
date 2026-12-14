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

/-- Kernel proof: a `data_disagrees` witness (`isA`, `notA` under CWA, `sub`). -/
theorem kernel_data_disagrees : Entails [.isA 7 0, .notA 7 1, .sub 0 1] .incons :=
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

/-- Kernel proof via `refuted_sound'` with an explicit `FinModel`. -/
theorem kernel_refuted_sub :
    Sat ({ cls := [(1, .node 0)], rel := [], inds := [], units := [] } : FinModel).toModel [.sub 0 1] ∧
      ¬ ((.sub 1 0 : Claim).holds ({ cls := [(1, .node 0)], rel := [], inds := [], units := [] } : FinModel).toModel) :=
  refuted_sound' (by decide +kernel)

/-- Kernel proof via `witness_consistent` with an explicit `FinModel`. -/
theorem kernel_witness_consistent :
    Consistent [.sub 0 1, .disj 1 2] ∧ ¬ Entails [.sub 0 1, .disj 1 2] .incons :=
  witness_consistent (m := ({ cls := [], rel := [], inds := [], units := [] } : FinModel)) (by decide +kernel)

/-- Kernel proof: `hasVal` + `trans` + `edge` + `hasValRev` + `inter`
(e.g. AlsatianWine locatedIn AlsaceRegion -> FrenchRegion -> FrenchWine). -/
theorem kernel_hasVal_trans :
    Entails [.sub 0 1, .hasVal 0 5 10, .edge 5 10 11, .trans 5,
             .hasValRev 3 5 11, .inter 2 [1, 3]] (.sub 0 2) :=
  proved_sound' (by decide +kernel)

/-- Kernel proof: `hasLit` + `hasLitRev`. -/
theorem kernel_hasLit :
    Entails [.hasLit 0 5 "dry", .hasLitRev 1 5 "dry"] (.sub 0 1) :=
  proved_sound' (by decide +kernel)

/-- Kernel proof: `union` implies any class implied by every branch. -/
theorem kernel_union :
    Entails [.union 0 [1, 2], .sub 1 3, .sub 2 3] (.sub 0 3) :=
  proved_sound' (by decide +kernel)

/-- Kernel proof: `comp` (if `0` is disjoint from `2`, every `0` is in `¬2`). -/
theorem kernel_comp :
    Entails [.disj 0 2, .comp 1 2] (.sub 0 1) :=
  proved_sound' (by decide +kernel)

/-- Kernel proof: `inv` transfers property domain to inverse range. -/
theorem kernel_inv :
    Entails [.someVal 0 5 2, .inv 5 6, .rng 6 3] (.sub 0 3) :=
  proved_sound' (by decide +kernel)

/-- Kernel proof: `symm` transfers property range to domain. -/
theorem kernel_symm :
    Entails [.someVal 0 5 2, .symm 5, .rng 5 3] (.sub 0 3) :=
  proved_sound' (by decide +kernel)

/-- Kernel proof: reverse `someValuesFrom` + `inter` (e.g. pizza with cheese topping -> CheeseyPizza). -/
theorem kernel_someValRev :
    Entails [.sub 0 1, .someVal 0 5 6, .sub 6 7, .someValRev 3 5 7, .inter 2 [1, 3]] (.sub 0 2) :=
  proved_sound' (by decide +kernel)

/-- Kernel proof: reverse `allValuesFrom` + `inter` (e.g. BlandFishCourse -> FishCourse). -/
theorem kernel_allValRev :
    Entails [.sub 0 1, .allVal 0 5 6, .sub 6 7, .allValRev 3 5 7, .inter 2 [1, 3]] (.sub 0 2) :=
  proved_sound' (by decide +kernel)

/-- Kernel proof: reverse `minCardinality`. -/
theorem kernel_minCardRev :
    Entails [.minCard 0 5 3, .minCardRev 1 5 2] (.sub 0 1) :=
  proved_sound' (by decide +kernel)

/-- Kernel proof: `func` contradicts `minCard ≥ 2`. -/
theorem kernel_func_clash :
    Entails [.minCard 0 5 2, .func 5] (.empty 0) :=
  proved_sound' (by decide +kernel)

/-- Kernel proof: `func` implies `maxCardRev` with `n ≥ 1`. -/
theorem kernel_maxCardRev :
    Entails [.func 5, .maxCardRev 1 5 1] (.sub 0 1) :=
  proved_sound' (by decide +kernel)

/-- Kernel proof: `oneOf` implies any class common to every listed individual. -/
theorem kernel_oneOf :
    Entails [.oneOf 0 [10, 11], .isA 10 1, .isA 11 1] (.sub 0 1) :=
  proved_sound' (by decide +kernel)

/-- Kernel proof: `func` + `hasVal` + `oneOf` implies `allValRev`. -/
theorem kernel_func_allValRev :
    Entails [.func 5, .hasVal 0 5 10, .oneOf 2 [10, 11], .allValRev 1 5 2] (.sub 0 1) :=
  proved_sound' (by decide +kernel)

/-- Kernel proof: pairwise-disjoint existential witnesses imply `minCardRev`. -/
theorem kernel_minCardRev_disj :
    Entails [.someVal 0 5 2, .someVal 0 5 3, .disj 2 3, .minCardRev 1 5 2] (.sub 0 1) :=
  proved_sound' (by decide +kernel)

/-- Refutations for new OWL 2 DL rules, all kernel-checked. -/
example : (judge [.hasVal 0 5 10, .hasValRev 1 5 11] (.sub 0 1)).isRefuted = true := by decide +kernel
example : (judge [.union 0 [1, 2]] (.sub 0 1)).isRefuted = true := by decide +kernel
example : (judge [.comp 1 0] (.sub 1 2)).isRefuted = true := by decide +kernel
example : (judge [.inv 5 6, .trans 5, .symm 5, .sub 0 1] (.sub 1 0)).isRefuted = true := by decide +kernel
example : (judge [.someVal 0 5 6, .someValRev 1 5 7] (.sub 0 1)).isRefuted = true := by decide +kernel
example : (judge [.minCard 0 5 2, .minCardRev 1 5 3] (.sub 0 1)).isRefuted = true := by decide +kernel
example : (judge [.func 5, .minCard 0 5 1] (.empty 0)).isRefuted = true := by decide +kernel
example : (judge [.maxCardRev 1 5 1, .sub 0 2] (.sub 0 3)).isRefuted = true := by decide +kernel
example : (judge [.oneOf 2 [10, 11], .isA 10 1] (.sub 1 2)).isRefuted = true := by decide +kernel

-- The axioms of a kernel proof above.
/-- info: 'Tests.kernel_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms kernel_card
/-- info: 'Tests.kernel_hasVal_trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms kernel_hasVal_trans
/-- info: 'Tests.kernel_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms kernel_comp
/-- info: 'Tests.kernel_someValRev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms kernel_someValRev
/-- info: 'Tests.kernel_func_allValRev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms kernel_func_allValRev
/-- info: 'Tests.kernel_minCardRev_disj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms kernel_minCardRev_disj
/-- info: 'Tests.kernel_data_disagrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms kernel_data_disagrees

def compileChecks : String :=
  "axioms of the 8 theorems: propext, Classical.choice, Quot.sound only; kernel proofs: kernel_chain, kernel_empty, kernel_card, kernel_case, kernel_data_disagrees, kernel_unit, kernel_all_some, kernel_inter, kernel_hasVal_trans, kernel_hasLit, kernel_union, kernel_comp, kernel_inv, kernel_symm, kernel_someValRev, kernel_allValRev, kernel_minCardRev, kernel_func_clash, kernel_maxCardRev, kernel_oneOf, kernel_func_allValRev, kernel_minCardRev_disj"

end Tests
