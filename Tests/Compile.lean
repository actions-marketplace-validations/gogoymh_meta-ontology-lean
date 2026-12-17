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
/-- info: 'MetaOntology.proved_sound_with' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms proved_sound_with
/-- info: 'MetaOntology.proved_sound_with'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms proved_sound_with'
/-- info: 'MetaOntology.checkProof_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms checkProof_sound
/-- info: 'MetaOntology.refuted_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms refuted_sound
/-- info: 'MetaOntology.refuted_sound_with' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms refuted_sound_with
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
/-- info: 'MetaOntology.CW.cw_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CW.cw_exact
/-- info: 'MetaOntology.CW.cw_located' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CW.cw_located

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

-- Depth 4+ inference chains: `unknown` at default `witnessDepth := 3`,
-- `proved` and kernel-verified via `proved_sound_with'`.

/-- 4-level `someVal` + `allVal` chain ending in `disj`. -/
def deepSomeAllRules : List Rule := [
  .someVal 0 50 1, .allVal 0 50 10,
  .someVal 1 50 2, .allVal 10 50 11,
  .someVal 2 50 3, .allVal 11 50 12,
  .someVal 3 50 4, .allVal 12 50 13,
  .disj 4 13]

example : (judge deepSomeAllRules (.empty 0)).isProved = false ∧
    (judge deepSomeAllRules (.empty 0)).isRefuted = false := by decide +kernel

theorem kernel_deep_some_all : Entails deepSomeAllRules (.empty 0) :=
  proved_sound_with' (d := 4) (by decide +kernel)

/-- `union` where both branches clash only via 3-level `someVal`/`allVal` chains
(needs depth 4). -/
def deepUnionRules : List Rule := [
  .union 0 [1, 2],
  .someVal 1 50 3, .allVal 1 50 10,
  .someVal 3 50 4, .allVal 10 50 11,
  .someVal 4 50 5, .allVal 11 50 12,
  .disj 5 12,
  .someVal 2 51 6, .allVal 2 51 20,
  .someVal 6 51 7, .allVal 20 51 21,
  .someVal 7 51 8, .allVal 21 51 22,
  .disj 8 22]

example : (judge deepUnionRules (.empty 0)).isProved = false ∧
    (judge deepUnionRules (.empty 0)).isRefuted = false := by decide +kernel

theorem kernel_deep_union : Entails deepUnionRules (.empty 0) :=
  proved_sound_with' (d := 4) (by decide +kernel)

/-- `comp` + 3-level `someVal`/`allVal` chain (needs depth 4). -/
def deepCompRules : List Rule := [
  .comp 100 0,
  .someVal 0 50 1, .allVal 0 50 10,
  .someVal 1 50 2, .allVal 10 50 11,
  .someVal 2 50 3, .allVal 11 50 12,
  .disj 3 12]

example : (judge deepCompRules (.sub 99 100)).isProved = false ∧
    (judge deepCompRules (.sub 99 100)).isRefuted = false := by decide +kernel

theorem kernel_deep_comp : Entails deepCompRules (.sub 99 100) :=
  proved_sound_with' (d := 4) (by decide +kernel)

/-- `minCardRev` with two existential witnesses whose incompatibility is
3 levels deep via `someVal`/`allVal` (needs depth 4). -/
def deepMinCardRevRules : List Rule := [
  .someVal 0 50 1, .someVal 0 50 10,
  .someVal 1 51 2, .allVal 10 51 11,
  .someVal 2 51 3, .allVal 11 51 12,
  .someVal 3 51 4, .allVal 12 51 13,
  .disj 4 13,
  .minCardRev 60 50 2]

example : (judge deepMinCardRevRules (.sub 0 60)).isProved = false ∧
    (judge deepMinCardRevRules (.sub 0 60)).isRefuted = false := by decide +kernel

theorem kernel_deep_minCardRev : Entails deepMinCardRevRules (.sub 0 60) :=
  proved_sound_with' (d := 4) (by decide +kernel)

-- Proof-carrying checker: multi-branching union + someVal + allVal + comp + trans + func
-- (beyond `judgeWith 8`), kernel-verified in linear time via `checkProof_sound`.

def complexOwlCertRules : List Rule := [
  .union 0 [1, 2],
  .trans 50,
  .someVal 1 50 3, .someVal 3 50 4, .allVal 1 50 5, .disj 4 5,
  .func 51,
  .someVal 2 51 6, .someVal 2 51 7, .sub 6 8, .comp 9 8, .sub 7 9]

def complexOwlCertProof : Proof :=
  .unionBranch 0 0 [1, 2] [
    .someValIntro 1 50 3 0
      (.someValIntro 3 50 4 1
        (.step (.trans 50 0 1 2)
          (.step (.allVal 1 50 5 0 2)
            (.clashDisj 4 5 2)))),
    .someValIntro 2 51 6 0
      (.step (.sub 1 6 8)
        (.step (.compNeg 9 8 1 true)
          (.someValIntro 2 51 7 0
            (.step (.funcEq 51 0 1 2)
              (.step (.sub 2 7 9)
                (.step (.eqSubstNegCls 1 2 9)
                  (.clashNeg 2 9)))))))
  ]

theorem kernel_cert_complex_owl : Entails complexOwlCertRules (.empty 0) :=
  checkProof_sound (pf := complexOwlCertProof) (by decide +kernel)

-- Finite model finder witness: complex union + comp + func + maxCard + key + trans
-- where `consistencyModel` (empty + `extModel`) returns `none`, yet a finite model
-- exists and passes `witness_consistent (by decide +kernel)`.

def complexModelFinderRules : List Rule := [
  .isA 10 0, .isA 11 0,
  .union 0 [1, 2],
  .someVal 1 50 3, .someVal 1 50 4, .disj 3 4, .func 50,
  .comp 6 2,
  .someVal 2 51 7, .maxCard 2 51 1, .key 2 51,
  .trans 52, .edge 52 10 11, .someVal 7 52 8]

example : consistencyModel complexModelFinderRules = none := by decide +kernel

def complexModelFinderWitness : FinModel := {
  cls := [(0, .node 0), (2, .node 0), (6, .node 0), (7, .node 1), (8, .node 1)]
  rel := [(51, .node 0, .node 1), (52, .node 0, .node 0), (52, .node 1, .node 1)]
  inds := [(10, .node 0), (11, .node 0)]
  units := []
  cofin := [6]
}

theorem kernel_model_finder_consistent :
    Consistent complexModelFinderRules ∧ ¬ Entails complexModelFinderRules .incons :=
  witness_consistent (m := complexModelFinderWitness) (by decide +kernel)

/-- Tamper rejection: forged proof steps and missing branches are rejected by the kernel. -/
example : checkProof [.sub 0 1] (.sub 0 2)
    (.step (.sub 0 0 1) (.step (.sub 0 1 2) (.clashNeg 0 2))) = false := by decide +kernel
example : checkProof [.union 0 [1, 2], .disj 1 3] (.empty 0)
    (.unionBranch 0 0 [1, 2] [.clashDisj 1 3 0]) = false := by decide +kernel
example : checkProof [.comp 1 2] (.empty 0)
    (.compBranch 1 2 5 (.clashComp 1 2 5) (.clashComp 1 2 5)) = false := by decide +kernel

-- Functional literal/individual clashes and `Rule.diffInd` (MOL-70)

theorem kernel_diffInd_self :
    Entails [.diffInd 1 1] .incons :=
  proved_sound' (by decide +kernel)

theorem kernel_diffInd_func_edge :
    Entails [.func 6, .subProp 5 6, .edge 5 1 2, .edge 6 1 3, .diffInd 2 3] .incons :=
  proved_sound' (by decide +kernel)

theorem kernel_func_subProp_attr :
    Entails [.func 6, .subProp 5 6, .attr 5 1 "CTO", .attr 6 1 "VP"] .incons :=
  proved_sound' (by decide +kernel)

theorem kernel_func_subProp_attr_cert :
    Entails [.func 6, .subProp 5 6, .attr 5 1 "CTO", .attr 6 1 "VP"] .incons :=
  checkProof_sound
    (pf := .indIntro 1
      (.step (.attr 5 1 0 "CTO")
        (.step (.attr 6 1 0 "VP")
          (.clashFuncLit 5 6 6 0 "CTO" "VP" [.subProp 5 6 false] []))))
    (by decide +kernel)

theorem kernel_maxCard1_subProp_hasLit :
    Entails [.maxCard 0 6 1, .subProp 5 6, .hasLit 0 5 "A", .hasLit 0 6 "B"] (.empty 0) :=
  proved_sound' (by decide +kernel)

theorem kernel_maxCard1_subProp_hasLit_cert :
    Entails [.maxCard 0 6 1, .subProp 5 6, .hasLit 0 5 "A", .hasLit 0 6 "B"] (.empty 0) :=
  checkProof_sound
    (pf := .step (.hasLit 0 5 0 "A")
      (.step (.hasLit 0 6 0 "B")
        (.clashMaxCardLit 0 5 6 6 1 0 "A" "B" [.subProp 5 6 false] [])))
    (by decide +kernel)

theorem kernel_diffInd_func_edge_cert :
    Entails [.func 6, .subProp 5 6, .edge 5 1 2, .edge 6 1 3, .diffInd 2 3] .incons :=
  checkProof_sound
    (pf := .indIntro 1 (.indIntro 2 (.indIntro 3
      (.step (.edge 5 1 2 0 1)
        (.step (.subPropRel 5 6 0 1)
          (.step (.edge 6 1 3 0 2)
            (.step (.funcEq 6 0 1 2)
              (.step (.diffInd 2 3 1 2)
                (.clashNeq 1 2)))))))))
    (by decide +kernel)

/-- info: 'Tests.kernel_diffInd_func_edge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms kernel_diffInd_func_edge
/-- info: 'Tests.kernel_func_subProp_attr_cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms kernel_func_subProp_attr_cert
/-- info: 'Tests.kernel_maxCard1_subProp_hasLit_cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms kernel_maxCard1_subProp_hasLit_cert
/-- info: 'Tests.kernel_diffInd_func_edge_cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms kernel_diffInd_func_edge_cert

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
/-- info: 'Tests.kernel_deep_some_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms kernel_deep_some_all
/-- info: 'Tests.kernel_deep_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms kernel_deep_union
/-- info: 'Tests.kernel_deep_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms kernel_deep_comp
/-- info: 'Tests.kernel_deep_minCardRev' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms kernel_deep_minCardRev
/-- info: 'Tests.kernel_cert_complex_owl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms kernel_cert_complex_owl
/-- info: 'Tests.kernel_model_finder_consistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms kernel_model_finder_consistent

-- Expansion theorems: query coverage, aggregation bounds, scope isolation, open-world non-negation
/-- info: 'MetaOntology.query_transfer_exact' depends on axioms: [propext] -/
#guard_msgs in #print axioms query_transfer_exact
/-- info: 'MetaOntology.query_transfer_sub' depends on axioms: [propext] -/
#guard_msgs in #print axioms query_transfer_sub
/-- info: 'MetaOntology.query_transfer_sup' depends on axioms: [propext] -/
#guard_msgs in #print axioms query_transfer_sup
/-- info: 'MetaOntology.exists_transfer_exact' depends on axioms: [propext] -/
#guard_msgs in #print axioms exists_transfer_exact
/-- info: 'MetaOntology.count_bounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms count_bounds
/-- info: 'MetaOntology.sum_bounds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sum_bounds
/-- info: 'MetaOntology.coverage_full_requires_all' depends on axioms: [propext] -/
#guard_msgs in #print axioms coverage_full_requires_all
/-- info: 'MetaOntology.guarded_coverage_full_requires_all' depends on axioms: [propext] -/
#guard_msgs in #print axioms guarded_coverage_full_requires_all
/-- info: 'MetaOntology.guarded_coverage_withheld_unverified' does not depend on any axioms -/
#guard_msgs in #print axioms guarded_coverage_withheld_unverified
/-- info: 'MetaOntology.guarded_coverage_withheld_scope_blocked' does not depend on any axioms -/
#guard_msgs in #print axioms guarded_coverage_withheld_scope_blocked
/-- info: 'MetaOntology.no_unjustified_scope_propagation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms no_unjustified_scope_propagation
/-- info: 'MetaOntology.no_unjustified_sub_propagation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms no_unjustified_sub_propagation
/-- info: 'MetaOntology.bridge_enables_propagation' does not depend on any axioms -/
#guard_msgs in #print axioms bridge_enables_propagation
/-- info: 'MetaOntology.open_world_absence_not_negation' depends on axioms: [propext] -/
#guard_msgs in #print axioms open_world_absence_not_negation

/-! Keeping the original (`MetaOntology/Logic/Preserve.lean`): the patch laws and
the source comparison use only the standard axioms, and the kernel checks a
patch and a fingerprint comparison on sample data. -/

/-- info: 'MetaOntology.Preserve.apply_diff_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Preserve.apply_diff_mem
/-- info: 'MetaOntology.Preserve.inv_apply_diff_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Preserve.inv_apply_diff_mem
/-- info: 'MetaOntology.Preserve.diff_isEmpty_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Preserve.diff_isEmpty_iff
/-- info: 'MetaOntology.Preserve.diffFast_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Preserve.diffFast_eq
/-- info: 'MetaOntology.Preserve.sourceChanges_nil_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Preserve.sourceChanges_nil_iff
/-- info: 'MetaOntology.Preserve.sourceChanges_changed_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Preserve.sourceChanges_changed_sound

/-- Kernel check: the patch from `[1, 2, 3]` to `[2, 3, 4]` applied to the first gives the second. -/
example : (Preserve.diff [1, 2, 3] [2, 3, 4]).apply [1, 2, 3] = [2, 3, 4] := by decide +kernel

/-- Kernel check: one changed file and one added file are named, the unchanged one is not. -/
example : Preserve.sourceChanges [("a.nt", "h1"), ("b.nt", "h2")] [("a.nt", "h1"), ("b.nt", "h3"), ("c.nt", "h4")] =
    [.changed "b.nt" "h2" "h3", .added "c.nt" "h4"] := by decide +kernel

def compileChecks : String :=
  "axioms of the 8 theorems + checkProof_sound + arbitrary-depth soundness + expansion theorems (query_transfer_exact/sub/sup, exists_transfer_exact, count_bounds, sum_bounds, coverage_full_requires_all, no_unjustified_scope_propagation, bridge_enables_propagation, open_world_absence_not_negation) + statement patch and source fingerprint laws (Preserve.*): standard axioms only"

end Tests
