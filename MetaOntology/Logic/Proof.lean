import MetaOntology.Logic.Syntax

/-!
# Proof-Carrying Checker: explicit proof certificates and kernel checker

This module decouples ontology search (unverified prover) from Lean kernel
verification. A `Proof` is an explicit, finite tableau/derivation certificate
proving `False` from the negation of a `Claim` in a multi-node context.

`checkProof rules c pf` checks every step of `pf` in linear time by pure
structural recursion without performing any search or fixpoint iteration.
`checkProof_sound` proves that `checkProof rules c pf = true → Entails rules c`
using only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace MetaOntology

/-! ## Facts and property/unit chains -/

/-- A single-step directed property implication.
`rev = false` means forward `(x, y)`, `rev = true` means backward `(y, x)`. -/
inductive PropStep where
  | subProp (p q : Nat) (rev : Bool)
  | invL (p q : Nat) (rev : Bool)
  | invR (p q : Nat) (rev : Bool)
  | symm (p : Nat) (rev : Bool)
  deriving Repr, Inhabited, DecidableEq, Hashable

/-- One step in a `sameUnit` chain: `rev = false` uses `.sameUnit p q`,
`rev = true` uses `.sameUnit q p`. -/
structure UnitStep where
  p : Nat
  q : Nat
  rev : Bool
  deriving Repr, Inhabited, DecidableEq, Hashable

/-- An atomic fact about named nodes `0, 1, 2, ...` in a model. -/
inductive Fact where
  /-- node `u` is in class `a` -/
  | cls (u a : Nat)
  /-- node `u` is not in class `a` -/
  | negCls (u a : Nat)
  /-- node `u` is `p`-related to node `v` -/
  | rel (p u v : Nat)
  /-- node `u` has some outgoing `p` value -/
  | hasOut (p u : Nat)
  /-- node `u` has some incoming `p` value -/
  | hasIn (p u : Nat)
  /-- node `u` has literal `p` value `s` -/
  | litRel (p u : Nat) (s : String)
  /-- node `u` denotes individual `i` -/
  | eqInd (u i : Nat)
  /-- nodes `u` and `v` denote the same element -/
  | eq (u v : Nat)
  /-- nodes `u` and `v` denote distinct elements -/
  | neq (u v : Nat)
  /-- node `u` is not `p`-related to node `v` -/
  | negRel (p u v : Nat)
  deriving Repr, Inhabited, DecidableEq, Hashable

/-- A single non-branching derivation step adding one `Fact` to the context. -/
inductive Step where
  | sub (u a b : Nat)
  | subPropRel (p q u v : Nat)
  | subPropOut (p q u : Nat)
  | subPropIn (p q u : Nat)
  | subPropLit (p q u : Nat) (s : String)
  | domRel (p a u v : Nat)
  | domOut (p a u : Nat)
  | domLit (p a u : Nat) (s : String)
  | rngRel (p a u v : Nat)
  | rngIn (p a v : Nat)
  | relOut (p u v : Nat)
  | relIn (p u v : Nat)
  | litOut (p u : Nat) (s : String)
  | inter (u a : Nat) (bs : List Nat)
  | invRel (p q u v : Nat) (rev : Bool)
  | invOutIn (p q u : Nat) (rev : Bool)
  | invInOut (p q u : Nat) (rev : Bool)
  | symmRel (p u v : Nat)
  | symmOutIn (p u : Nat)
  | symmInOut (p u : Nat)
  | trans (p u v w : Nat)
  | allVal (a p d u v : Nat)
  | hasLit (a p u : Nat) (s : String)
  | defnCls (a b p u : Nat) (s : String)
  | defnLit (a b p u : Nat) (s : String)
  | defnRev (a b p u : Nat) (s : String)
  | someValOut (a p d u : Nat)
  | minCardOut (a p n u : Nat)
  | someValRev (a p d u v : Nat)
  | hasValRev (a p i u v : Nat)
  | hasLitRev (a p u : Nat) (s : String)
  | minCardRevZero (a p u : Nat)
  | minCardRevOne (a p u : Nat)
  | minCardRevSub (a p n c q m u : Nat) (pchain : List PropStep)
  | minCardRevWitnesses (a p n u : Nat) (vs : List Nat)
  | maxCardRevSub (a p n c q m u : Nat) (pchain : List PropStep)
  | maxCardRevFunc (a p n q u : Nat) (pchain : List PropStep)
  | funcEq (p u v w : Nat)
  | maxCard1Eq (a p m u v w : Nat)
  | keyEq (a p u v w : Nat)
  | indEq (u v i : Nat)
  | eqSymm (u v : Nat)
  | eqSubstCls (u v a : Nat)
  | eqSubstNegCls (u v a : Nat)
  | eqSubstRelL (p u v w : Nat)
  | eqSubstRelR (p u v w : Nat)
  | eqSubstLit (p u v : Nat) (s : String)
  | eqSubstInd (u v i : Nat)
  | isA (u i a : Nat)
  | notA (u i a : Nat)
  | edge (p i j u v : Nat)
  | attr (p i u : Nat) (s : String)
  | oneOfRev (a u i : Nat) (is : List Nat)
  | compNeg (a b u : Nat) (rev : Bool)
  | compPos (a b u : Nat) (rev : Bool)
  | diffInd (i j u v : Nat)
  | chain (p q r u v w : Nat)
  deriving Repr, Inhabited, DecidableEq, Hashable

/-- Explicit refutation proof tree for a `Claim` under `rules`. -/
inductive Proof where
  /-- Apply one non-branching derivation step and continue. -/
  | step (st : Step) (rest : Proof)
  /-- Introduce a fresh witness `nextNode` from `.someVal a p d`. -/
  | someValIntro (a p d u : Nat) (rest : Proof)
  /-- Introduce a fresh witness `nextNode` from `.minCard a p n` (`0 < n`). -/
  | minCardIntro (a p n u : Nat) (rest : Proof)
  /-- Introduce a fresh witness `nextNode` for individual `i` from `.hasVal a p i`. -/
  | hasValIntro (a p i u : Nat) (rest : Proof)
  /-- Introduce a fresh node `nextNode` denoting individual `i`. -/
  | indIntro (i : Nat) (rest : Proof)
  /-- Introduce a fresh node `nextNode` from `.overlap a b`. -/
  | overlapIntro (a b : Nat) (rest : Proof)
  /-- Derive `cls u a` via `.allValRev a p d` by refuting a fresh `p`-successor
  not in `d`, then continue. -/
  | allValRevIntro (a p d u : Nat) (sub : Proof) (rest : Proof)
  /-- Derive `neq u v` by refuting `eq u v`, then continue. -/
  | neqIntro (u v : Nat) (sub : Proof) (rest : Proof)
  /-- Case split on `.union a bs` (`bs = []` is an immediate clash). -/
  | unionBranch (a u : Nat) (bs : List Nat) (branches : List Proof)
  /-- Case split on `.oneOf a is` (`is = []` is an immediate clash). -/
  | oneOfBranch (a u : Nat) (is : List Nat) (branches : List Proof)
  /-- Case split on `.domAny p as`. -/
  | domAnyBranch (p u : Nat) (as : List Nat) (branches : List Proof)
  /-- Case split on `.rngAny p v`. -/
  | rngAnyBranch (p v : Nat) (as : List Nat) (branches : List Proof)
  /-- Classical case split on `.comp a b` for node `u`: either `cls u a` or `cls u b`. -/
  | compBranch (a b u : Nat) (pfA pfB : Proof)
  /-- Direct contradiction: `cls u a` and `negCls u a`. -/
  | clashNeg (u a : Nat)
  /-- Disjointness contradiction: `.disj a b`, `cls u a`, `cls u b`. -/
  | clashDisj (a b u : Nat)
  /-- Complement contradiction: `.comp a b`, `cls u a`, `cls u b`. -/
  | clashComp (a b u : Nat)
  /-- Equality/inequality contradiction: `eq u v`, `neq u v`. -/
  | clashNeq (u v : Nat)
  /-- Direct contradiction: `rel p u v` and `negRel p u v`. -/
  | clashNegRel (p u v : Nat)
  /-- Irreflexivity contradiction: `.irrefl p`, `rel p u u`. -/
  | clashIrrefl (p u : Nat)
  /-- Disjoint-property contradiction: `.disjProp p q`, `rel p u v`, `rel q u v`. -/
  | clashDisjProp (p q u v : Nat)
  /-- Zero max-cardinality contradiction: `.maxCard a p 0`, `cls u a`, `hasOut p u`. -/
  | clashMaxCardZero (a p u : Nat)
  /-- Cardinality contradiction: `.minCard a p n`, `.maxCard b q m`, `m < n`, `p ⊑ q`. -/
  | clashCard (a p n b q m u : Nat) (pchain : List PropStep)
  /-- Functional cardinality contradiction: `.minCard a p n`, `.func q`, `1 < n`, `p ⊑ q`. -/
  | clashCardFunc (a p n q u : Nat) (pchain : List PropStep)
  /-- Enumeration contradiction: `.enum p vals`, `litRel p u s`, `s ∉ vals`. -/
  | clashEnum (p u : Nat) (s : String) (vals : List String)
  /-- Unit contradiction: `.unit p u1`, `.unit q u2`, `u1 ≠ u2`, connected by `sameUnit`. -/
  | clashUnit (p q : Nat) (u1 u2 : String) (chain : List UnitStep)
  /-- Functional literal contradiction: `.func q`, `litRel p1 u s1`, `litRel p2 u s2`, `s1 ≠ s2`, `p1 ⊑ q`, `p2 ⊑ q`. -/
  | clashFuncLit (p1 p2 q u : Nat) (s1 s2 : String) (ch1 ch2 : List PropStep)
  /-- MaxCard≤1 literal contradiction: `.maxCard a q m`, `m ≤ 1`, `cls u a`, `litRel p1 u s1`, `litRel p2 u s2`, `s1 ≠ s2`. -/
  | clashMaxCardLit (a p1 p2 q m u : Nat) (s1 s2 : String) (ch1 ch2 : List PropStep)
  deriving Repr, Inhabited

/-! ## Checker -/

/-- Fast rule membership test. -/
def hasRule (rules : List Rule) (r : Rule) : Bool :=
  decide (r ∈ rules)

/-- Fast fact membership test. -/
def hasFact (facts : List Fact) (f : Fact) : Bool :=
  decide (f ∈ facts)

/-- Check a chain of directed property steps from `(p, dir)` to `(q, endDir)`. -/
def checkPropChain (rules : List Rule) : Nat → Bool → Nat → Bool → List PropStep → Bool
  | p, dir, q, endDir, [] => decide (p = q) && decide (dir = endDir)
  | p, dir, q, endDir, st :: rest =>
    match st with
    | .subProp p' q' rev =>
      decide (p = p') && decide (dir = rev) && hasRule rules (.subProp p' q') &&
        checkPropChain rules q' rev q endDir rest
    | .invL p' q' rev =>
      decide (p = p') && decide (dir = rev) && hasRule rules (.inv p' q') &&
        checkPropChain rules q' (!rev) q endDir rest
    | .invR p' q' rev =>
      decide (p = q') && decide (dir = rev) && hasRule rules (.inv p' q') &&
        checkPropChain rules p' (!rev) q endDir rest
    | .symm p' rev =>
      decide (p = p') && decide (dir = rev) && hasRule rules (.symm p') &&
        checkPropChain rules p' (!rev) q endDir rest

/-- Check a forward property implication chain `p ⊑ q`. -/
def checkPropUp (rules : List Rule) (p q : Nat) (steps : List PropStep) : Bool :=
  checkPropChain rules p false q false steps

/-- Check a `sameUnit` chain from `p` to `q`. -/
def checkUnitChain (rules : List Rule) : Nat → Nat → List UnitStep → Bool
  | p, q, [] => decide (p = q)
  | p, q, st :: rest =>
    if st.rev then
      decide (p = st.q) && hasRule rules (.sameUnit st.p st.q) &&
        checkUnitChain rules st.p q rest
    else
      decide (p = st.p) && hasRule rules (.sameUnit st.p st.q) &&
        checkUnitChain rules st.q q rest

/-- Check that every distinct pair in `vs` has `neq` recorded in `facts`. -/
def checkPairwiseNeq (facts : List Fact) : List Nat → Bool
  | [] => true
  | v :: rest =>
    rest.all (fun w => hasFact facts (.neq v w) || hasFact facts (.neq w v)) &&
      checkPairwiseNeq facts rest

/-- Validate one non-branching `Step`, returning the derived `Fact` if valid. -/
def checkStep (rules : List Rule) (nextNode : Nat) (facts : List Fact) : Step → Option Fact
  | .sub u a b =>
    if hasRule rules (.sub a b) && hasFact facts (.cls u a) then some (.cls u b) else none
  | .subPropRel p q u v =>
    if hasRule rules (.subProp p q) && hasFact facts (.rel p u v) then some (.rel q u v) else none
  | .subPropOut p q u =>
    if hasRule rules (.subProp p q) && hasFact facts (.hasOut p u) then some (.hasOut q u) else none
  | .subPropIn p q u =>
    if hasRule rules (.subProp p q) && hasFact facts (.hasIn p u) then some (.hasIn q u) else none
  | .subPropLit p q u s =>
    if hasRule rules (.subProp p q) && hasFact facts (.litRel p u s) then some (.litRel q u s) else none
  | .domRel p a u v =>
    if hasRule rules (.dom p a) && hasFact facts (.rel p u v) then some (.cls u a) else none
  | .domOut p a u =>
    if hasRule rules (.dom p a) && hasFact facts (.hasOut p u) then some (.cls u a) else none
  | .domLit p a u s =>
    if hasRule rules (.dom p a) && hasFact facts (.litRel p u s) then some (.cls u a) else none
  | .rngRel p a u v =>
    if hasRule rules (.rng p a) && hasFact facts (.rel p u v) then some (.cls v a) else none
  | .rngIn p a v =>
    if hasRule rules (.rng p a) && hasFact facts (.hasIn p v) then some (.cls v a) else none
  | .relOut p u v =>
    if hasFact facts (.rel p u v) then some (.hasOut p u) else none
  | .relIn p u v =>
    if hasFact facts (.rel p u v) then some (.hasIn p v) else none
  | .litOut p u s =>
    if hasFact facts (.litRel p u s) then some (.hasOut p u) else none
  | .inter u a bs =>
    if decide (u < nextNode) && hasRule rules (.inter a bs) &&
        bs.all (fun b => hasFact facts (.cls u b)) then
      some (.cls u a)
    else none
  | .invRel p q u v rev =>
    if hasRule rules (.inv p q) then
      if !rev then
        if hasFact facts (.rel p u v) then some (.rel q v u) else none
      else
        if hasFact facts (.rel q u v) then some (.rel p v u) else none
    else none
  | .invOutIn p q u rev =>
    if hasRule rules (.inv p q) then
      if !rev then
        if hasFact facts (.hasOut p u) then some (.hasIn q u) else none
      else
        if hasFact facts (.hasOut q u) then some (.hasIn p u) else none
    else none
  | .invInOut p q u rev =>
    if hasRule rules (.inv p q) then
      if !rev then
        if hasFact facts (.hasIn p u) then some (.hasOut q u) else none
      else
        if hasFact facts (.hasIn q u) then some (.hasOut p u) else none
    else none
  | .symmRel p u v =>
    if hasRule rules (.symm p) && hasFact facts (.rel p u v) then some (.rel p v u) else none
  | .symmOutIn p u =>
    if hasRule rules (.symm p) && hasFact facts (.hasOut p u) then some (.hasIn p u) else none
  | .symmInOut p u =>
    if hasRule rules (.symm p) && hasFact facts (.hasIn p u) then some (.hasOut p u) else none
  | .trans p u v w =>
    if hasRule rules (.trans p) && hasFact facts (.rel p u v) && hasFact facts (.rel p v w) then
      some (.rel p u w)
    else none
  | .allVal a p d u v =>
    if hasRule rules (.allVal a p d) && hasFact facts (.cls u a) && hasFact facts (.rel p u v) then
      some (.cls v d)
    else none
  | .hasLit a p u s =>
    if hasRule rules (.hasLit a p s) && hasFact facts (.cls u a) then some (.litRel p u s) else none
  | .defnCls a b p u s =>
    if hasRule rules (.defn a b p s) && hasFact facts (.cls u a) then some (.cls u b) else none
  | .defnLit a b p u s =>
    if hasRule rules (.defn a b p s) && hasFact facts (.cls u a) then some (.litRel p u s) else none
  | .defnRev a b p u s =>
    if hasRule rules (.defn a b p s) && hasFact facts (.cls u b) && hasFact facts (.litRel p u s) then
      some (.cls u a)
    else none
  | .someValOut a p d u =>
    if hasRule rules (.someVal a p d) && hasFact facts (.cls u a) then some (.hasOut p u) else none
  | .minCardOut a p n u =>
    if decide (0 < n) && hasRule rules (.minCard a p n) && hasFact facts (.cls u a) then
      some (.hasOut p u)
    else none
  | .someValRev a p d u v =>
    if hasRule rules (.someValRev a p d) && hasFact facts (.rel p u v) && hasFact facts (.cls v d) then
      some (.cls u a)
    else none
  | .hasValRev a p i u v =>
    if hasRule rules (.hasValRev a p i) && hasFact facts (.rel p u v) && hasFact facts (.eqInd v i) then
      some (.cls u a)
    else none
  | .hasLitRev a p u s =>
    if hasRule rules (.hasLitRev a p s) && hasFact facts (.litRel p u s) then some (.cls u a) else none
  | .minCardRevZero a p u =>
    if decide (u < nextNode) && hasRule rules (.minCardRev a p 0) then some (.cls u a) else none
  | .minCardRevOne a p u =>
    if hasRule rules (.minCardRev a p 1) && hasFact facts (.hasOut p u) then some (.cls u a) else none
  | .minCardRevSub a p n c q m u pchain =>
    if decide (n ≤ m) && hasRule rules (.minCardRev a p n) && hasRule rules (.minCard c q m) &&
        hasFact facts (.cls u c) && checkPropUp rules q p pchain then
      some (.cls u a)
    else none
  | .minCardRevWitnesses a p n u vs =>
    if decide (u < nextNode) && decide (n ≤ vs.length) && hasRule rules (.minCardRev a p n) &&
        vs.all (fun v => hasFact facts (.rel p u v)) && checkPairwiseNeq facts vs then
      some (.cls u a)
    else none
  | .maxCardRevSub a p n c q m u pchain =>
    if decide (m ≤ n) && hasRule rules (.maxCardRev a p n) && hasRule rules (.maxCard c q m) &&
        hasFact facts (.cls u c) && checkPropUp rules p q pchain then
      some (.cls u a)
    else none
  | .maxCardRevFunc a p n q u pchain =>
    if decide (u < nextNode) && decide (1 ≤ n) && hasRule rules (.maxCardRev a p n) &&
        hasRule rules (.func q) && checkPropUp rules p q pchain then
      some (.cls u a)
    else none
  | .funcEq p u v w =>
    if hasRule rules (.func p) && hasFact facts (.rel p u v) && hasFact facts (.rel p u w) then
      some (.eq v w)
    else none
  | .maxCard1Eq a p m u v w =>
    if decide (m ≤ 1) && hasRule rules (.maxCard a p m) && hasFact facts (.cls u a) &&
        hasFact facts (.rel p u v) && hasFact facts (.rel p u w) then
      some (.eq v w)
    else none
  | .keyEq a p u v w =>
    if hasRule rules (.key a p) && hasFact facts (.cls u a) && hasFact facts (.cls v a) &&
        hasFact facts (.rel p u w) && hasFact facts (.rel p v w) then
      some (.eq u v)
    else none
  | .indEq u v i =>
    if hasFact facts (.eqInd u i) && hasFact facts (.eqInd v i) then some (.eq u v) else none
  | .eqSymm u v =>
    if hasFact facts (.eq u v) then some (.eq v u) else none
  | .eqSubstCls u v a =>
    if hasFact facts (.eq u v) && hasFact facts (.cls u a) then some (.cls v a) else none
  | .eqSubstNegCls u v a =>
    if hasFact facts (.eq u v) && hasFact facts (.negCls u a) then some (.negCls v a) else none
  | .eqSubstRelL p u v w =>
    if hasFact facts (.eq u v) && hasFact facts (.rel p u w) then some (.rel p v w) else none
  | .eqSubstRelR p u v w =>
    if hasFact facts (.eq u v) && hasFact facts (.rel p w u) then some (.rel p w v) else none
  | .eqSubstLit p u v s =>
    if hasFact facts (.eq u v) && hasFact facts (.litRel p u s) then some (.litRel p v s) else none
  | .eqSubstInd u v i =>
    if hasFact facts (.eq u v) && hasFact facts (.eqInd u i) then some (.eqInd v i) else none
  | .isA u i a =>
    if hasRule rules (.isA i a) && hasFact facts (.eqInd u i) then some (.cls u a) else none
  | .notA u i a =>
    if hasRule rules (.notA i a) && hasFact facts (.eqInd u i) then some (.negCls u a) else none
  | .edge p i j u v =>
    if hasRule rules (.edge p i j) && hasFact facts (.eqInd u i) && hasFact facts (.eqInd v j) then
      some (.rel p u v)
    else none
  | .attr p i u s =>
    if hasRule rules (.attr p i s) && hasFact facts (.eqInd u i) then some (.litRel p u s) else none
  | .oneOfRev a u i is =>
    if hasRule rules (.oneOf a is) && decide (i ∈ is) && hasFact facts (.eqInd u i) then
      some (.cls u a)
    else none
  | .compNeg a b u rev =>
    if hasRule rules (.comp a b) then
      if !rev then
        if hasFact facts (.cls u a) then some (.negCls u b) else none
      else
        if hasFact facts (.cls u b) then some (.negCls u a) else none
    else none
  | .compPos a b u rev =>
    if hasRule rules (.comp a b) then
      if !rev then
        if hasFact facts (.negCls u b) then some (.cls u a) else none
      else
        if hasFact facts (.negCls u a) then some (.cls u b) else none
    else none
  | .diffInd i j u v =>
    if hasRule rules (.diffInd i j) && hasFact facts (.eqInd u i) && hasFact facts (.eqInd v j) then
      some (.neq u v)
    else none
  | .chain p q r u v w =>
    if hasRule rules (.chain p q r) && hasFact facts (.rel p u v) && hasFact facts (.rel q v w) then
      some (.rel r u w)
    else none

mutual

/-- Structurally recursive checker for a `Proof` in state `(nextNode, facts)`. -/
def checkProofState (rules : List Rule) (nextNode : Nat) (facts : List Fact) : Proof → Bool
  | .step st rest =>
    match checkStep rules nextNode facts st with
    | some f => checkProofState rules nextNode (f :: facts) rest
    | none => false
  | .someValIntro a p d u rest =>
    hasRule rules (.someVal a p d) && hasFact facts (.cls u a) &&
      checkProofState rules (nextNode + 1) (.rel p u nextNode :: .cls nextNode d :: facts) rest
  | .minCardIntro a p n u rest =>
    decide (0 < n) && hasRule rules (.minCard a p n) && hasFact facts (.cls u a) &&
      checkProofState rules (nextNode + 1) (.rel p u nextNode :: facts) rest
  | .hasValIntro a p i u rest =>
    hasRule rules (.hasVal a p i) && hasFact facts (.cls u a) &&
      checkProofState rules (nextNode + 1) (.rel p u nextNode :: .eqInd nextNode i :: facts) rest
  | .indIntro i rest =>
    checkProofState rules (nextNode + 1) (.eqInd nextNode i :: facts) rest
  | .overlapIntro a b rest =>
    hasRule rules (.overlap a b) &&
      checkProofState rules (nextNode + 1) (.cls nextNode a :: .cls nextNode b :: facts) rest
  | .allValRevIntro a p d u sub rest =>
    decide (u < nextNode) && hasRule rules (.allValRev a p d) &&
      checkProofState rules (nextNode + 1) (.rel p u nextNode :: .negCls nextNode d :: facts) sub &&
      checkProofState rules nextNode (.cls u a :: facts) rest
  | .neqIntro u v sub rest =>
    decide (u < nextNode) && decide (v < nextNode) &&
      checkProofState rules nextNode (.eq u v :: facts) sub &&
      checkProofState rules nextNode (.neq u v :: facts) rest
  | .unionBranch a u bs branches =>
    hasRule rules (.union a bs) && hasFact facts (.cls u a) &&
      checkBranchesCls rules nextNode facts u bs branches
  | .oneOfBranch a u is branches =>
    hasRule rules (.oneOf a is) && hasFact facts (.cls u a) &&
      checkBranchesInd rules nextNode facts u is branches
  | .domAnyBranch p u as branches =>
    hasRule rules (.domAny p as) && hasFact facts (.hasOut p u) &&
      checkBranchesCls rules nextNode facts u as branches
  | .rngAnyBranch p v as branches =>
    hasRule rules (.rngAny p as) && hasFact facts (.hasIn p v) &&
      checkBranchesCls rules nextNode facts v as branches
  | .compBranch a b u pfA pfB =>
    decide (u < nextNode) && hasRule rules (.comp a b) &&
      checkProofState rules nextNode (.cls u a :: facts) pfA &&
      checkProofState rules nextNode (.cls u b :: facts) pfB
  | .clashNeg u a =>
    hasFact facts (.cls u a) && hasFact facts (.negCls u a)
  | .clashDisj a b u =>
    hasRule rules (.disj a b) && hasFact facts (.cls u a) && hasFact facts (.cls u b)
  | .clashComp a b u =>
    hasRule rules (.comp a b) && hasFact facts (.cls u a) && hasFact facts (.cls u b)
  | .clashNeq u v =>
    hasFact facts (.eq u v) && hasFact facts (.neq u v)
  | .clashNegRel p u v =>
    hasFact facts (.rel p u v) && hasFact facts (.negRel p u v)
  | .clashIrrefl p u =>
    hasRule rules (.irrefl p) && hasFact facts (.rel p u u)
  | .clashDisjProp p q u v =>
    hasRule rules (.disjProp p q) && hasFact facts (.rel p u v) && hasFact facts (.rel q u v)
  | .clashMaxCardZero a p u =>
    hasRule rules (.maxCard a p 0) && hasFact facts (.cls u a) && hasFact facts (.hasOut p u)
  | .clashCard a p n b q m u pchain =>
    decide (m < n) && hasRule rules (.minCard a p n) && hasRule rules (.maxCard b q m) &&
      hasFact facts (.cls u a) && hasFact facts (.cls u b) && checkPropUp rules p q pchain
  | .clashCardFunc a p n q u pchain =>
    decide (1 < n) && hasRule rules (.minCard a p n) && hasRule rules (.func q) &&
      hasFact facts (.cls u a) && checkPropUp rules p q pchain
  | .clashEnum p u s vals =>
    hasRule rules (.enum p vals) && hasFact facts (.litRel p u s) && !decide (s ∈ vals)
  | .clashUnit p q u1 u2 chain =>
    !decide (u1 = u2) && hasRule rules (.unit p u1) && hasRule rules (.unit q u2) &&
      checkUnitChain rules p q chain
  | .clashFuncLit p1 p2 q u s1 s2 ch1 ch2 =>
    !decide (s1 = s2) && hasRule rules (.func q) &&
      hasFact facts (.litRel p1 u s1) && hasFact facts (.litRel p2 u s2) &&
      checkPropUp rules p1 q ch1 && checkPropUp rules p2 q ch2
  | .clashMaxCardLit a p1 p2 q m u s1 s2 ch1 ch2 =>
    decide (m ≤ 1) && !decide (s1 = s2) && hasRule rules (.maxCard a q m) &&
      hasFact facts (.cls u a) && hasFact facts (.litRel p1 u s1) && hasFact facts (.litRel p2 u s2) &&
      checkPropUp rules p1 q ch1 && checkPropUp rules p2 q ch2

/-- Check branches where each branch adds `Fact.cls u b`. -/
def checkBranchesCls (rules : List Rule) (nextNode : Nat) (facts : List Fact) (u : Nat) :
    List Nat → List Proof → Bool
  | [], [] => true
  | b :: bs, pf :: pfs =>
    checkProofState rules nextNode (.cls u b :: facts) pf &&
      checkBranchesCls rules nextNode facts u bs pfs
  | _, _ => false

/-- Check branches where each branch adds `Fact.eqInd u i`. -/
def checkBranchesInd (rules : List Rule) (nextNode : Nat) (facts : List Fact) (u : Nat) :
    List Nat → List Proof → Bool
  | [], [] => true
  | i :: is, pf :: pfs =>
    checkProofState rules nextNode (.eqInd u i :: facts) pf &&
      checkBranchesInd rules nextNode facts u is pfs
  | _, _ => false

end

/-- Initial state for refuting the negation of a property rule: the pairs that
break it, on nodes `0, 1, 2`. -/
def initPropState : PropRule → Nat × List Fact
  | .dom p a => (2, [.rel p 0 1, .negCls 0 a])
  | .rng p a => (2, [.rel p 0 1, .negCls 1 a])
  | .subProp p q => (2, [.rel p 0 1, .negRel q 0 1])
  | .func p => (3, [.rel p 0 1, .rel p 0 2, .neq 1 2])
  | .invFunc p => (3, [.rel p 0 2, .rel p 1 2, .neq 0 1])
  | .symm p => (2, [.rel p 0 1, .negRel p 1 0])
  | .trans p => (3, [.rel p 0 1, .rel p 1 2, .negRel p 0 2])
  | .irrefl p => (1, [.rel p 0 0])
  | .disjProp p q => (2, [.rel p 0 1, .rel q 0 1])
  | .unusable p => (2, [.rel p 0 1])

/-- Initial state `(nextNode, facts)` for refuting the negation of `c`. -/
def initClaimState : Claim → Nat × List Fact
  | .prop r => initPropState r
  | .sub a b => (1, [.cls 0 a, .negCls 0 b])
  | .disj a b => (1, [.cls 0 a, .cls 0 b])
  | .empty a => (1, [.cls 0 a])
  | .incons => (0, [])

/-- Top-level proof certificate checker. -/
def checkProof (rules : List Rule) (c : Claim) (pf : Proof) : Bool :=
  let (nextNode, facts) := initClaimState c
  checkProofState rules nextNode facts pf

/-! ## Lean source serialization (`toLean`) -/

private def natListToLean (xs : List Nat) : String :=
  "[" ++ ", ".intercalate (xs.map toString) ++ "]"

private def strListToLean (xs : List String) : String :=
  "[" ++ ", ".intercalate (xs.map reprStr) ++ "]"

def PropStep.toLean : PropStep → String
  | .subProp p q rev => s!".subProp {p} {q} {rev}"
  | .invL p q rev => s!".invL {p} {q} {rev}"
  | .invR p q rev => s!".invR {p} {q} {rev}"
  | .symm p rev => s!".symm {p} {rev}"

private def propChainToLean (xs : List PropStep) : String :=
  "[" ++ ", ".intercalate (xs.map PropStep.toLean) ++ "]"

def UnitStep.toLean (s : UnitStep) : String :=
  s!"\{ p := {s.p}, q := {s.q}, rev := {s.rev} }"

private def unitChainToLean (xs : List UnitStep) : String :=
  "[" ++ ", ".intercalate (xs.map UnitStep.toLean) ++ "]"

def Step.toLean : Step → String
  | .sub u a b => s!".sub {u} {a} {b}"
  | .subPropRel p q u v => s!".subPropRel {p} {q} {u} {v}"
  | .subPropOut p q u => s!".subPropOut {p} {q} {u}"
  | .subPropIn p q u => s!".subPropIn {p} {q} {u}"
  | .subPropLit p q u s => s!".subPropLit {p} {q} {u} {reprStr s}"
  | .domRel p a u v => s!".domRel {p} {a} {u} {v}"
  | .domOut p a u => s!".domOut {p} {a} {u}"
  | .domLit p a u s => s!".domLit {p} {a} {u} {reprStr s}"
  | .rngRel p a u v => s!".rngRel {p} {a} {u} {v}"
  | .rngIn p a v => s!".rngIn {p} {a} {v}"
  | .relOut p u v => s!".relOut {p} {u} {v}"
  | .relIn p u v => s!".relIn {p} {u} {v}"
  | .litOut p u s => s!".litOut {p} {u} {reprStr s}"
  | .inter u a bs => s!".inter {u} {a} {natListToLean bs}"
  | .invRel p q u v rev => s!".invRel {p} {q} {u} {v} {rev}"
  | .invOutIn p q u rev => s!".invOutIn {p} {q} {u} {rev}"
  | .invInOut p q u rev => s!".invInOut {p} {q} {u} {rev}"
  | .symmRel p u v => s!".symmRel {p} {u} {v}"
  | .symmOutIn p u => s!".symmOutIn {p} {u}"
  | .symmInOut p u => s!".symmInOut {p} {u}"
  | .trans p u v w => s!".trans {p} {u} {v} {w}"
  | .allVal a p d u v => s!".allVal {a} {p} {d} {u} {v}"
  | .hasLit a p u s => s!".hasLit {a} {p} {u} {reprStr s}"
  | .defnCls a b p u s => s!".defnCls {a} {b} {p} {u} {reprStr s}"
  | .defnLit a b p u s => s!".defnLit {a} {b} {p} {u} {reprStr s}"
  | .defnRev a b p u s => s!".defnRev {a} {b} {p} {u} {reprStr s}"
  | .someValOut a p d u => s!".someValOut {a} {p} {d} {u}"
  | .minCardOut a p n u => s!".minCardOut {a} {p} {n} {u}"
  | .someValRev a p d u v => s!".someValRev {a} {p} {d} {u} {v}"
  | .hasValRev a p i u v => s!".hasValRev {a} {p} {i} {u} {v}"
  | .hasLitRev a p u s => s!".hasLitRev {a} {p} {u} {reprStr s}"
  | .minCardRevZero a p u => s!".minCardRevZero {a} {p} {u}"
  | .minCardRevOne a p u => s!".minCardRevOne {a} {p} {u}"
  | .minCardRevSub a p n c q m u ch => s!".minCardRevSub {a} {p} {n} {c} {q} {m} {u} {propChainToLean ch}"
  | .minCardRevWitnesses a p n u vs => s!".minCardRevWitnesses {a} {p} {n} {u} {natListToLean vs}"
  | .maxCardRevSub a p n c q m u ch => s!".maxCardRevSub {a} {p} {n} {c} {q} {m} {u} {propChainToLean ch}"
  | .maxCardRevFunc a p n q u ch => s!".maxCardRevFunc {a} {p} {n} {q} {u} {propChainToLean ch}"
  | .funcEq p u v w => s!".funcEq {p} {u} {v} {w}"
  | .maxCard1Eq a p m u v w => s!".maxCard1Eq {a} {p} {m} {u} {v} {w}"
  | .keyEq a p u v w => s!".keyEq {a} {p} {u} {v} {w}"
  | .indEq u v i => s!".indEq {u} {v} {i}"
  | .eqSymm u v => s!".eqSymm {u} {v}"
  | .eqSubstCls u v a => s!".eqSubstCls {u} {v} {a}"
  | .eqSubstNegCls u v a => s!".eqSubstNegCls {u} {v} {a}"
  | .eqSubstRelL p u v w => s!".eqSubstRelL {p} {u} {v} {w}"
  | .eqSubstRelR p u v w => s!".eqSubstRelR {p} {u} {v} {w}"
  | .eqSubstLit p u v s => s!".eqSubstLit {p} {u} {v} {reprStr s}"
  | .eqSubstInd u v i => s!".eqSubstInd {u} {v} {i}"
  | .isA u i a => s!".isA {u} {i} {a}"
  | .notA u i a => s!".notA {u} {i} {a}"
  | .edge p i j u v => s!".edge {p} {i} {j} {u} {v}"
  | .attr p i u s => s!".attr {p} {i} {u} {reprStr s}"
  | .oneOfRev a u i is => s!".oneOfRev {a} {u} {i} {natListToLean is}"
  | .compNeg a b u rev => s!".compNeg {a} {b} {u} {rev}"
  | .compPos a b u rev => s!".compPos {a} {b} {u} {rev}"
  | .diffInd i j u v => s!".diffInd {i} {j} {u} {v}"
  | .chain p q r u v w => s!".chain {p} {q} {r} {u} {v} {w}"

mutual

def Proof.toLean : Proof → String
  | .step st rest => s!"(.step ({st.toLean}) {rest.toLean})"
  | .someValIntro a p d u rest => s!"(.someValIntro {a} {p} {d} {u} {rest.toLean})"
  | .minCardIntro a p n u rest => s!"(.minCardIntro {a} {p} {n} {u} {rest.toLean})"
  | .hasValIntro a p i u rest => s!"(.hasValIntro {a} {p} {i} {u} {rest.toLean})"
  | .indIntro i rest => s!"(.indIntro {i} {rest.toLean})"
  | .overlapIntro a b rest => s!"(.overlapIntro {a} {b} {rest.toLean})"
  | .allValRevIntro a p d u sub rest => s!"(.allValRevIntro {a} {p} {d} {u} {sub.toLean} {rest.toLean})"
  | .neqIntro u v sub rest => s!"(.neqIntro {u} {v} {sub.toLean} {rest.toLean})"
  | .unionBranch a u bs branches => s!"(.unionBranch {a} {u} {natListToLean bs} [{proofListToLean branches}])"
  | .oneOfBranch a u is branches => s!"(.oneOfBranch {a} {u} {natListToLean is} [{proofListToLean branches}])"
  | .domAnyBranch p u as branches => s!"(.domAnyBranch {p} {u} {natListToLean as} [{proofListToLean branches}])"
  | .rngAnyBranch p v as branches => s!"(.rngAnyBranch {p} {v} {natListToLean as} [{proofListToLean branches}])"
  | .compBranch a b u pfA pfB => s!"(.compBranch {a} {b} {u} {pfA.toLean} {pfB.toLean})"
  | .clashNeg u a => s!"(.clashNeg {u} {a})"
  | .clashDisj a b u => s!"(.clashDisj {a} {b} {u})"
  | .clashComp a b u => s!"(.clashComp {a} {b} {u})"
  | .clashNeq u v => s!"(.clashNeq {u} {v})"
  | .clashNegRel p u v => s!"(.clashNegRel {p} {u} {v})"
  | .clashIrrefl p u => s!"(.clashIrrefl {p} {u})"
  | .clashDisjProp p q u v => s!"(.clashDisjProp {p} {q} {u} {v})"
  | .clashMaxCardZero a p u => s!"(.clashMaxCardZero {a} {p} {u})"
  | .clashCard a p n b q m u ch => s!"(.clashCard {a} {p} {n} {b} {q} {m} {u} {propChainToLean ch})"
  | .clashCardFunc a p n q u ch => s!"(.clashCardFunc {a} {p} {n} {q} {u} {propChainToLean ch})"
  | .clashEnum p u s vals => s!"(.clashEnum {p} {u} {reprStr s} {strListToLean vals})"
  | .clashUnit p q u1 u2 ch => s!"(.clashUnit {p} {q} {reprStr u1} {reprStr u2} {unitChainToLean ch})"
  | .clashFuncLit p1 p2 q u s1 s2 ch1 ch2 =>
    s!"(.clashFuncLit {p1} {p2} {q} {u} {reprStr s1} {reprStr s2} {propChainToLean ch1} {propChainToLean ch2})"
  | .clashMaxCardLit a p1 p2 q m u s1 s2 ch1 ch2 =>
    s!"(.clashMaxCardLit {a} {p1} {p2} {q} {m} {u} {reprStr s1} {reprStr s2} {propChainToLean ch1} {propChainToLean ch2})"

def proofListToLean : List Proof → String
  | [] => ""
  | [p] => p.toLean
  | p :: ps => p.toLean ++ ", " ++ proofListToLean ps

end

end MetaOntology
