import MetaOntology.Engine.Run
import MetaOntology.Engine.Prover
import MetaOntology.Engine.ModelFinder
import MetaOntology.Logic.Minimal

/-!
# Report items

Each finding becomes an item: a case, the verdict in each ontology, the minimal
rule set, who declared the mapping, and what the tool did. The claim is
confirmed by `judge` (whose `proved` answer is covered by `proved_sound`), and
the set is shrunk by deleting rules one at a time while the judge still proves
the claim. The judge is bounded in depth, so "it no longer proves the claim" does
not show that a rule is needed: `sharpen` then looks for a countermodel of the
other rules for each rule. With one for every rule the set is minimal by
`minimal_of_witnesses` (no proper subset entails the claim); a rule without one
whose removal a deeper judge or the certificate search still proves is dropped,
and a rule with neither is named as unchecked.
-/

namespace MetaOntology

/-- Sub-derivations one round of the judge can start one level down: case
splits, union and one-of branches, required values and reverse restrictions.
The judge's work grows about as this number to the power of the depth. -/
def judgeWidth (rules : List Rule) : Nat :=
  rules.foldl (fun n r => n + match r with
    | .comp .. | .maxCardRev .. | .allValRev .. => 2
    | .union _ bs => bs.length
    | .oneOf _ is => is.length
    | .domAny _ as | .rngAny _ as => if as.length == 1 then 0 else as.length
    | .someVal .. | .minCard .. | .hasVal .. | .hasLit .. | .someValRev .. | .chain ..
    | .minCardRev .. => 1
    | _ => 0) 0

/-- Estimated work of one judge call at depth `d`: the width to the power of `d`,
times the rules each step reads. -/
def judgeCost (rules : List Rule) (d : Nat) : Nat :=
  (judgeWidth rules + 1) ^ d * (rules.length + 1)

/-- Estimated work of confirming at depth `d`: one judge call per rule while
minimizing (`minimizeWithDepth`). -/
def confirmCost (rules : List Rule) (d : Nat) : Nat :=
  judgeCost rules d * (rules.length + 1)

/-- The most estimated work the confirmation spends on one depth (measured: one
unit takes 10 to 90 ns, so a depth within the bound ends in a few seconds at
most). A depth above it is skipped: the claim stays undecided with the reason,
never confirmed. -/
def judgeBudget : Nat := 50000000

/-- The depths of `depths` within `judgeBudget` for these rules. -/
def affordableDepths (rules : List Rule) (depths : List Nat) : List Nat :=
  depths.filter fun d => confirmCost rules d ≤ judgeBudget

/-- Deletion-based minimization with progressive witness depth retry
(`progressiveDepths`: 1 -> 2 -> 3 -> 5 -> 8, each within `judgeBudget`),
checked by `judgeWith`. Returns the minimal rule set together with the smallest
depth in `depths` that proved it. -/
def minimizeWithDepth (rules : Array RuleRec) (claim : Claim)
    (depths : List Nat := progressiveDepths) : Option (Array RuleRec × Nat) := Id.run do
  -- dedup by rule
  let mut seen : Std.HashSet Rule := {}
  let mut rs : Array RuleRec := #[]
  for r in rules do
    if !seen.contains r.rule then
      seen := seen.insert r.rule
      rs := rs.push r
  let mut provedDepth : Option Nat := none
  for d in affordableDepths (rs.map (·.rule)).toList depths do
    if (judgeWith d (rs.map (·.rule)).toList claim).isProved then
      provedDepth := some d
      break
  let some d := provedDepth | return none
  let mut i := rs.size
  while i > 0 do
    i := i - 1
    let without := rs.eraseIdx! i
    if (judgeWith d (without.map (·.rule)).toList claim).isProved then rs := without
  return some (rs, d)

/-- Deletion-based minimization using the unverified proof-carrying prover: one
search finds a certificate, then each rule the certificate does not need is
dropped (`checkProof` on the same certificate, no new search, so a failing search
is never repeated per rule). Removing any rule of the result breaks the checked
certificate. Returns the rule set together with its verified `Proof`. -/
def minimizeWithProver (rules : Array RuleRec) (claim : Claim) :
    Option (Array RuleRec × Proof) := Id.run do
  let mut seen : Std.HashSet Rule := {}
  let mut rs : Array RuleRec := #[]
  for r in rules do
    if !seen.contains r.rule then
      seen := seen.insert r.rule
      rs := rs.push r
  let some initPf := prove (rs.map (·.rule)).toList claim | return none
  let pf := initPf
  let mut i := rs.size
  while i > 0 do
    i := i - 1
    let without := rs.eraseIdx! i
    if checkProof (without.map (·.rule)).toList claim pf then rs := without
  return some (rs, pf)

/-- Deletion-based minimization, checked by the verified judge (with progressive
depth retry). -/
def minimize (rules : Array RuleRec) (claim : Claim) : Option (Array RuleRec) :=
  (minimizeWithDepth rules claim).map Prod.fst

/-- Is the set minimal at depth `d`? (Each rule is needed.) -/
def isMinimalWith (d : Nat) (rs : Array RuleRec) (claim : Claim) : Bool :=
  (judgeWith d (rs.map (·.rule)).toList claim).isProved &&
  (List.range rs.size).all fun i => !(judgeWith d ((rs.eraseIdx! i).map (·.rule)).toList claim).isProved

/-- Is the set minimal? (Each rule is needed.) -/
def isMinimal (rs : Array RuleRec) (claim : Claim) : Bool :=
  isMinimalWith witnessDepth rs claim

/-- The rules of one ontology near some terms (`KB.sliceIdx`). -/
def KB.slice (kb : KB) (terms : Array Nat) (limit : Nat := 400) (depth : Nat := witnessDepth) : Option (Array Rule) :=
  (kb.sliceIdx terms limit depth).map fun idx => idx.map fun i => kb.rules[i]!.rule

/-- A case as the report shows it. -/
structure CaseInfo where
  real : Bool
  id : String
  /-- (ontology, classes it is in, classes it is not in) -/
  facts : Array (String × Array Nat × Array Nat) := #[]
  /-- the case is a pair (or two) that breaks this property rule -/
  pair : Option PropRule := none
  deriving Inhabited

structure VerdictRow where
  where_ : String
  verdict : String
  scope : String
  theorem_ : String
  /-- Rule slice on which this verdict was evaluated (used for kernel proofs). -/
  rules : Array Rule := #[]
  /-- Finite countermodel when `verdict == "refuted"`. -/
  model : Option FinModel := none
  /-- Detected infinite-model-only rule pattern when `verdict == "undecided"`. -/
  infiniteModelPattern : Option InfiniteModelPattern := none
  /-- Lean confirmed nothing: the depth `judgeBudget` skipped and its cost, if any
  (`undecidedText`). Set on the primary verdict only. -/
  undecidedWhy : Option (Option (Nat × Nat)) := none
  deriving Inhabited

/-! ## Minimality, proved by countermodels -/

def theoremMinimal := "MetaOntology.minimal_of_witnesses"

/-- The longest countermodel (`FinModel.toLean` characters) an item keeps as a
minimality witness. The kernel compares a model's strings character by
character, so a model with long literals is left out and its rule unchecked
(as `maxModelText` does for conversions). -/
def maxWitnessText : Nat := 3000

/-- Why a rule of an item's set has no countermodel. -/
inductive NeedWhy where
  /-- the judge's own model and the SAT search (up to 5 elements, at most 80
  rules) found no model of the other rules that breaks the claim, and neither the
  judge at every depth within `judgeBudget` nor the certificate search proved
  the claim without the rule -/
  | noModel
  /-- a countermodel was found, but its text is longer than `maxWitnessText` -/
  | tooLong (n : Nat)
  deriving Inhabited, BEq, Repr

def NeedWhy.text (l : Lang) : NeedWhy → String
  | .noModel => match l with
    | .en => "no countermodel of the other rules was found (finite models up to 5 elements), and Lean did not prove the claim without this rule either"
    | .ko => "나머지 규칙의 반례 모델을 찾지 못했고(원소 5개까지의 유한 모델), 이 규칙 없이 주장을 증명하지도 못했다"
  | .tooLong n => match l with
    | .en => s!"the countermodel found is {n} characters long, above the bound of {maxWitnessText} the report keeps"
    | .ko => s!"찾은 반례 모델이 {n}자로, 보고서가 싣는 한도 {maxWitnessText}자를 넘는다"

/-- How the minimality of an item's rule set was shown. -/
structure Minimality where
  /-- one entry per rule of the item, in order: a model of the other rules that
  breaks the claim, or why there is none -/
  witnesses : Array (Except NeedWhy FinModel) := #[]
  /-- rules the depth-bounded minimization kept that `sharpen` removed -/
  dropped : Array RuleRec := #[]
  /-- the claim is not proved, so there is no minimal set to show -/
  notProved : Bool := true
  deriving Inhabited

/-- Every rule has a countermodel: minimal by `minimal_of_witnesses`. -/
def Minimality.proved (m : Minimality) : Bool :=
  !m.notProved && m.witnesses.all fun w => match w with | .ok _ => true | .error _ => false

/-- The models, when every rule has one. -/
def Minimality.models? (m : Minimality) : Option (List FinModel) :=
  if m.notProved then none else
  m.witnesses.toList.mapM fun w => match w with | .ok x => some x | .error _ => none

structure Item where
  id : String
  kind : FKind
  status : Status
  concepts : Array Nat := #[]
  ontos : Array String := #[]
  claim : Claim
  mapping : Option (Nat × Nat × Rel) := none
  chosen : Option Rel := none
  case_ : CaseInfo
  verdicts : Array VerdictRow := #[]
  rules : Array RuleRec := #[]
  declaredBy : Array String := #[]
  sources : Array String := #[]
  action : String := ""
  /-- concepts grouped under this item (same cause) -/
  also : Array (Nat × Nat) := #[]
  dataWeight : Nat := 0
  /-- a person's decision kept although it adds a rule -/
  kept : Bool := false
  level : String := "execution check"
  /-- Witness depth at which the primary claim was proved (default `witnessDepth`). -/
  proofDepth : Nat := witnessDepth
  /-- Explicit proof certificate for `checkProof_sound` kernel verification. -/
  proof : Option Proof := none
  /-- How every rule of `rules` was shown to be needed (`minimal_of_witnesses`). -/
  minimality : Minimality := {}
  deriving Inhabited

def theoremProved := "MetaOntology.proved_sound"
def theoremPropProved := "MetaOntology.prop_proved_sound"
def theoremPropRefuted := "MetaOntology.prop_refuted_sound"
def theoremProvedWith := "MetaOntology.proved_sound_with"
def theoremCheckProof := "MetaOntology.checkProof_sound"
def theoremRefuted := "MetaOntology.refuted_sound"
def theoremWitness := "MetaOntology.witness_consistent"

def scopeCwa : String :=
  "closed-world assumption (CWA: a key absent from that ontology's data is treated as not a member)"

def Finding.usesCwa (f : Finding) : Bool :=
  f.kind == .data && f.rules.any fun r =>
    match r.rule with
    | .notA .. => r.src.startsWith "data of "
    | _ => false

/-- Element 0's classes in a model: the virtual case. -/
def witnessClasses (m : FinModel) : Array Nat :=
  ((m.cls.filter fun (_, e) => e == .node 0).map (·.1)).toArray.qsort (· < ·)

def Ctx.caseVirtual (c : Ctx) (l : Lang) (inC : Array Nat) (notIn : Array Nat) : String :=
  let insEn := match inC.toList with
    | [a, b] => s!"both {c.disp a} and {c.disp b}"
    | xs => ", ".intercalate (xs.map c.disp)
  let insKo := match inC.toList with
    | [a, b] => s!"{q (c.disp a)}, {q (c.disp b)} 둘 다"
    | xs => ", ".intercalate (xs.map (q ∘ c.disp))
  let notsEn := ", ".intercalate (notIn.toList.map c.disp)
  let notsKo := ", ".intercalate (notIn.toList.map (q ∘ c.disp))
  match l with
  | .en => if notIn.isEmpty then s!"something that is a member of {insEn}" else s!"something that is a member of {insEn} and not of {notsEn}"
  | .ko => if notIn.isEmpty then s!"{insKo}에 속하는 어떤 것" else s!"{insKo}에 속하지만 {notsKo}에는 속하지 않는 어떤 것"

/-- A case that breaks a property rule, as the report shows it. -/
def Ctx.casePair (c : Ctx) (l : Lang) (r : PropRule) : String :=
  let d := c.disp
  match l, r with
  | .en, .dom p a => s!"something with a {d p} value that is not a member of {d a}"
  | .ko, .dom p a => s!"{q (d p)} 값을 가지지만 {q (d a)}에는 속하지 않는 어떤 것"
  | .en, .rng p a => s!"a {d p} value that is not a member of {d a}"
  | .ko, .rng p a => s!"{q (d p)}의 값이지만 {q (d a)}에는 속하지 않는 어떤 것"
  | .en, .subProp p q' => s!"a pair linked by {d p} and not by {d q'}"
  | .ko, .subProp p q' => s!"{q (d p)} 관계는 맺지만 {q (d q')} 관계는 맺지 않는 쌍"
  | .en, .func p => s!"something with two different {d p} values"
  | .ko, .func p => s!"서로 다른 {q (d p)} 값을 둘 가진 어떤 것"
  | .en, .invFunc p => s!"two different things with the same {d p} value"
  | .ko, .invFunc p => s!"{q (d p)} 값이 같은 서로 다른 두 대상"
  | .en, .symm p => s!"a pair linked by {d p} in one direction only"
  | .ko, .symm p => s!"{q (d p)} 관계가 한쪽 방향으로만 성립하는 쌍"
  | .en, .trans p => s!"two {d p} links in a row whose ends are not linked by {d p}"
  | .ko, .trans p => s!"{q (d p)} 관계가 두 번 이어지지만 처음과 끝은 {q (d p)} 관계가 아닌 경우"
  | .en, .irrefl p => s!"something that has itself as its {d p}"
  | .ko, .irrefl p => s!"자기 자신을 {q (d p)} 값으로 가진 어떤 것"
  | .en, .disjProp p q' => s!"a pair linked by both {d p} and {d q'}"
  | .ko, .disjProp p q' => s!"{q (d p)} 관계와 {q (d q')} 관계를 함께 맺는 쌍"
  | .en, .unusable p => s!"a pair linked by {d p}"
  | .ko, .unusable p => s!"{q (d p)} 관계로 이어지는 쌍"

/-- The ontology's own verdict on a claim, from the rules near its terms.
Retries with increasing depths (`progressiveDepths`) when the default depth
returns `unknown`. -/
def ownVerdict (c : Ctx) (o : String) (cl : Claim) : Option (Verdict × Bool × Array Rule) :=
  match c.alone.get? o with
  | none => none
  | some kb => Id.run do
    let mut last : Option (Verdict × Bool × Array Rule) := none
    for d in progressiveDepths do
      match (kb.sliceClaim cl (depth := d)).map (·.map fun i => kb.rules[i]!.rule) with
      | none => return last
      | some rs =>
        let v := judgeWith d rs.toList cl
        last := some (v, rs.all Rule.isCore && cl.isClass, rs)
        match v with
        | .proved | .refuted _ => return last
        | .unknown => pure ()
    -- Fallback to SAT-based finite model finder when `extModel` returned `unknown`
    if let some (.unknown, core, rs) := last then
      if let some m := findCountermodel rs.toList cl then
        return some (.refuted m, core, rs)
    return last

def verdictName (v : Verdict) : String :=
  match v with | .proved => "proved" | .refuted _ => "refuted" | .unknown => "undecided"

def Ctx.itemTitle (c : Ctx) (l : Lang) (f : Finding) : String :=
  match f.kind, l with
  | .publicRule, .en => match f.claim with
    | .sub y u => s!"{(c.term y).onto}'s {(c.term y).name} gets a new rule: every member of {c.disp y} would be a member of {c.disp u}."
    | _ => c.claimText l f.claim
  | .publicRule, .ko => match f.claim with
    | .sub y u => s!"{(c.term y).onto}의 {(c.term y).name}에 새 규칙이 생긴다: {q (c.disp y)}에 속하는 것이 모두 {q (c.disp u)}에도 속하게 된다."
    | _ => c.claimText l f.claim
  | .newProp, .en => s!"New rule in {f.onto}: {c.claimText l f.claim}"
  | .newProp, .ko => s!"{f.onto}에 새 규칙이 생긴다: {c.claimText l f.claim}"
  | .unusable, .en => s!"The merge makes a relation or attribute unusable: {c.claimText l f.claim}"
  | .unusable, .ko => s!"병합하면 {c.claimText l f.claim}"
  | .newSub, .en | .newDisj, .en => s!"New rule in {f.onto}: {c.claimText l f.claim}"
  | .newSub, .ko | .newDisj, .ko => s!"{f.onto}에 새 규칙이 생긴다: {c.claimText l f.claim}"
  | .unsat, .en => s!"The merge empties a class: {c.claimText l f.claim}"
  | .unsat, .ko => s!"병합하면 클래스가 빈다: {c.claimText l f.claim}"
  | .data, .en => s!"The data disagrees: a case of one side is not a member of the other side's class."
  | .data, .ko => s!"데이터가 엇갈린다: 한쪽 사례가 다른 쪽 클래스에 없다."
  | .selfContra, .en => s!"{f.onto} contradicts itself."
  | .selfContra, .ko => s!"{f.onto}는 스스로 모순이다."
  | .unsatAlone, .en => s!"In {f.onto} alone: {c.claimText l f.claim}"
  | .unsatAlone, .ko => s!"{f.onto}만으로도: {c.claimText l f.claim}"
  | .incons, .en => "The merge is contradictory."
  | .incons, .ko => "병합하면 모순이 생긴다."
  | .heldFact, .en => s!"A fact the extractor held back contradicts a rule of {f.onto}'s schema."
  | .heldFact, .ko => s!"추출기가 보류한 사실이 {f.onto} 스키마 규칙과 모순이다."

def claimTerms : Claim → Array Nat := Claim.termArr

/-- How Lean confirmed a claim of the search: the minimal rule set, the depth the
judge proved it at, and a `checkProof`-checked certificate when one was found. -/
structure Confirmation where
  rules : Array RuleRec
  depth : Nat
  proof : Option Proof := none
  /-- the judge did not prove it; only a certificate accepted by `checkProof` did -/
  byProver : Bool := false
  deriving Inhabited

/-- Confirm from one rule set, cheapest first: the judge at depth 1, 2 and 3, the
certificate search (each certificate checked by `checkProof`; its search over every
rule costs far more than the judge at depth 3 on most claims), then the judge at
depth 5 and 8. Every depth runs only where `judgeBudget` allows. -/
def confirmFrom (rules : Array RuleRec) (claim : Claim) : Option Confirmation :=
  match minimizeWithDepth rules claim beforeProverDepths with
  | some (rs, d) => some { rules := rs, depth := d, proof := prove (rs.map (·.rule)).toList claim }
  | none =>
    match minimizeWithProver rules claim with
    | some (rs, pf) => some { rules := rs, depth := witnessDepth, proof := some pf, byProver := true }
    | none =>
      match minimizeWithDepth rules claim deepDepths with
      | some (rs, d) => some { rules := rs, depth := d, proof := prove (rs.map (·.rule)).toList claim }
      | none => none

/-- The one confirmation step of the report (`mkItem`) and of the benchmark
(`bench-tool confirm`). The rules the search names come first; when Lean does not
confirm the claim from them, the wider rule set (`Finding.wider`: the rules near
the claim's terms) is tried, and minimization keeps only the rules the proof
needs. `none` means Lean confirmed nothing: the claim is reported as undecided. -/
def confirmClaim (rules0 : Array RuleRec) (claim : Claim)
    (wider : Thunk (Array RuleRec) := Thunk.pure #[]) : Option Confirmation :=
  match confirmFrom rules0 claim with
  | some k => some k
  | none =>
    let w := wider.get
    if w.isEmpty then none else confirmFrom (rules0 ++ w) claim

/-- A model of `rules` that breaks `c`: the judge's own model first, then the SAT
search. Each is checked by `FinModel.checkAll` and `FinModel.violates`. -/
def countermodelOf (rules : List Rule) (c : Claim) : Option FinModel :=
  let m0 := if rules.all Rule.isCore && c.isClass then coreModel rules c else extModel rules c
  if m0.checkAll rules && m0.violates c then some m0 else findCountermodel rules c

/-- Show that every rule of a confirmed set is needed, with a countermodel for
each (`minimal_of_witnesses`). A rule without a countermodel whose removal Lean
still proves (`confirmFrom`: the judge at every depth within `judgeBudget`, and
the certificate search) is dropped and the smaller set checked again; a rule with
neither stays, named as unchecked. -/
def sharpen (k : Confirmation) (claim : Claim) : Confirmation × Minimality := Id.run do
  let mut cur := k
  -- each round that does not finish removes a rule, so `size + 1` rounds suffice
  for _ in [0 : k.rules.size + 1] do
    let rs := cur.rules
    let mut ws : Array (Except NeedWhy FinModel) := #[]
    let mut next : Option Confirmation := none
    for i in [0:rs.size] do
      let without := rs.eraseIdx! i
      match countermodelOf (without.map (·.rule)).toList claim with
      | some m =>
        let n := m.toLean.length
        ws := ws.push (if n ≤ maxWitnessText then .ok m else .error (.tooLong n))
      | none =>
        match confirmFrom without claim with
        | some k' => next := some k'; break
        | none => ws := ws.push (.error .noModel)
    match next with
    | some k' => cur := k'
    | none =>
      let dropped := k.rules.filter fun r => !rs.any (·.rule == r.rule)
      return (cur, { witnesses := ws, dropped, notProved := false })
  return (cur, { witnesses := cur.rules.map fun _ => .error .noModel, notProved := false })

/-- The confirmation of an item (`mkItem`): `confirmClaim`, then `sharpen`, so the
rule set the report names has a countermodel for each rule, or names the rule
that has none. -/
def confirmMinimal (rules0 : Array RuleRec) (claim : Claim)
    (wider : Thunk (Array RuleRec) := Thunk.pure #[]) : Option (Confirmation × Minimality) :=
  (confirmClaim rules0 claim wider).map (sharpen · claim)

/-- The first depth of `progressiveDepths` that `judgeBudget` skips for these
rules, with its estimated cost, or none when every depth runs. -/
def skippedDepth (rules : Array RuleRec) : Option (Nat × Nat) :=
  let rs := (rules.map (·.rule)).toList
  (progressiveDepths.find? (fun d => confirmCost rs d > judgeBudget)).map fun d => (d, confirmCost rs d)

/-- Why Lean left a claim undecided, as the report says it. -/
def undecidedText (l : Lang) : Option (Nat × Nat) → String
  | some (d, n) => match l with
    | .en => s!"Lean found no proof: the judge at depth {d} and deeper was skipped (about {n} steps of case splits, above the bound of {judgeBudget}), and the certificate search found none within {proveBudget} steps."
    | .ko => s!"Lean이 증명을 찾지 못했다: 깊이 {d} 이상은 경우 나누기가 약 {n}단계로 한도 {judgeBudget}를 넘어 건너뛰었고, 증명서 탐색도 {proveBudget}단계 안에 찾지 못했다."
  | none => match l with
    | .en => s!"Lean found no proof: neither the judge at depths 1, 2, 3, 5 and 8 nor the certificate search (at most {proveBudget} steps) proved it from these rules."
    | .ko => s!"Lean이 증명을 찾지 못했다: 판정기(깊이 1, 2, 3, 5, 8)와 증명서 탐색({proveBudget}단계까지) 모두 이 규칙들로 증명하지 못했다."

/-- Build the item for a finding. -/
def mkItem (c : Ctx) (sig : Sig) (f : Finding) (st : Status) (d? : Option Decision) : Item := Id.run do
  let rules0 := f.rules
  let (rules, proofDepth, proved, proofCert, provedByProverOnly, minimality) :
      Array RuleRec × Nat × Bool × Option Proof × Bool × Minimality :=
    match confirmMinimal rules0 f.claim f.wider with
    | some (k, mn) => (k.rules, k.depth, true, k.proof, k.byProver, mn)
    | none => (rules0, witnessDepth, false, none, false, {})
  let mut verdicts : Array VerdictRow := #[]
  let mut case_ : CaseInfo := { real := false, id := "" }
  let usesCwa := f.kind == .data && rules.any fun r =>
    match r.rule with
    | .notA .. => r.src.startsWith "data of "
    | _ => false
  let mergedScope := if usesCwa then scopeCwa else if f.kind == .data then "this data" else "all cases"
  let mergedWhere := if f.kind == .selfContra || f.kind == .unsatAlone then f.onto else "merged"
  let primaryScope :=
    if usesCwa then scopeCwa
    else if (rules.any fun r => match r.rule with | .isA .. | .notA .. | .edge .. | .attr .. => true | _ => false)
      then "this data" else mergedScope
  let primaryInfPat := if proved then none
    else detectInfiniteModelPattern (rules.map (·.rule)).toList f.claim
  verdicts := verdicts.push {
    where_ := mergedWhere, verdict := if proved then "proved" else "undecided",
    scope := primaryScope,
    theorem_ := if proved then
      (if provedByProverOnly then theoremCheckProof
       else if !f.claim.isClass then theoremPropProved
       else if proofDepth == witnessDepth then theoremProved else theoremProvedWith) else "",
    infiniteModelPattern := primaryInfPat,
    undecidedWhy := if proved then none else some (skippedDepth rules0) }
  -- the ontologies' own verdicts, and the virtual case from a countermodel
  match f.kind with
  | .newSub | .newDisj | .publicRule | .unsat | .newProp | .unusable =>
    let o := f.onto
    match ownVerdict c o f.claim with
    | some (v, core, rs) =>
      let ownInfPat := match v with
        | .unknown => detectInfiniteModelPattern rs.toList f.claim
        | _ => none
      verdicts := verdicts.push { where_ := o, verdict := verdictName v, scope := "rules near these terms",
                                  theorem_ := if v.isRefuted then (if f.claim.isClass then theoremRefuted else theoremPropRefuted) else if core then "MetaOntology.core_decided" else "",
                                  rules := rs,
                                  model := v.model?,
                                  infiniteModelPattern := ownInfPat }
      match v, f.claim with
      | .refuted m, .sub a b =>
        let w := witnessClasses m
        let ws := (w.filter fun x => (c.term x).onto == o && x != b)
        let ws := if ws.contains a then #[a] else ws.extract 0 1
        case_ := { real := false, id := shortHash s!"virtual|{sig.label a}|{sig.label b}",
                   facts := #[(o, (if ws.isEmpty then #[a] else ws), #[b])] }
      | .refuted _, .disj a b =>
        case_ := { real := false, id := shortHash s!"virtual|{sig.label a}|{sig.label b}",
                   facts := #[(o, #[a, b], #[])] }
      | .refuted _, .empty a =>
        case_ := { real := false, id := shortHash s!"virtual|{sig.label a}", facts := #[(o, #[a], #[])] }
      | _, _ => pure ()
    | none => verdicts := verdicts.push { where_ := o, verdict := "not checked (too many rules near these terms)", scope := "", theorem_ := "" }
    if let .prop r := f.claim then
      case_ := { real := false, id := shortHash s!"virtual|{r.form.1}|{r.terms.map sig.label}",
                 facts := #[(o, #[], match r with | .dom _ a | .rng _ a => #[a] | _ => #[])], pair := some r }
    if case_.id == "" then
      let ts := claimTerms f.claim
      case_ := { real := false, id := shortHash s!"virtual|{ts.map sig.label}",
                 facts := #[(o, ts.extract 0 1, ts.extract 1 2)] }
  | .data =>
    let key := f.caseKey.getD ""
    let ii := (sig.inds.get? s!"key:{key}").getD 0
    let mut facts : Array (String × Array Nat × Array Nat) := #[]
    for r in rules do
      match r.rule with
      | .isA j a => if j == ii then facts := facts.push ((c.term a).onto, #[a], #[])
      | .notA j a => if j == ii then facts := facts.push ((c.term a).onto, #[], #[a])
      | _ => pure ()
    case_ := { real := true, id := shortHash key, facts := facts }
    for (o, ins, nots) in facts do
      let factScope := if !nots.isEmpty && usesCwa then scopeCwa else "this data"
      verdicts := verdicts.push { where_ := o, verdict := if nots.isEmpty then "case in class" else "case not in class",
                                  scope := factScope, theorem_ := "" }
      let _ := ins
  | .selfContra =>
    let inds := rules.filterMap fun r => match r.rule with
      | .isA j _ | .notA j _ | .edge _ j _ | .attr _ j _ => some j | _ => none
    case_ := match inds[0]? with
      | some j => { real := true, id := shortHash (sig.indNames.getD j ""), facts := #[(f.onto, #[], #[])] }
      | none => { real := false, id := shortHash s!"virtual|{f.onto}", facts := #[(f.onto, #[], #[])] }
  | _ =>
    let ts := claimTerms f.claim
    -- facts in the rules make the case real
    let facts := rules.filterMap fun r => match r.rule with
      | .isA j a => some (j, (c.term a).onto, #[a], (#[] : Array Nat))
      | .notA j a => some (j, (c.term a).onto, (#[] : Array Nat), #[a])
      | _ => none
    if let some (j, _, _, _) := facts[0]? then
      case_ := { real := true, id := shortHash ((sig.indNames.getD j "").replace "key:" ""),
                 facts := (facts.filter (·.1 == j)).map fun (_, o, i, n) => (o, i, n) }
    else
    case_ := { real := false, id := shortHash s!"virtual|{f.onto}|{ts.map sig.label}",
               facts := #[(f.onto, ts, #[])] }
  let concepts := match d? with
    | some d => #[d.cand.src, d.cand.dst] ++ claimTerms f.claim
    | none => claimTerms f.claim
  -- a contradiction names the terms of its rules
  let concepts := if concepts.isEmpty then
      (rules.toList.flatMap fun r => ruleTerms r.rule).toArray.filter fun t => (c.term t).onto != ""
    else concepts
  let ontos := (concepts.map fun t => (c.term t).onto) ++ #[f.onto] |>.filter (· != "")
  let ontos := (ontos.qsort (· < ·)).foldl (fun acc o => if acc.back? == some o then acc else acc.push o) #[]
  let key := ("\n".intercalate (rules.map fun r => c.ruleText .en r.rule).toList) ++ f.kind.name
  return { id := shortHash key, kind := f.kind, status := st, concepts := concepts, ontos := ontos,
           claim := f.claim, case_ := case_, verdicts := verdicts, rules := rules,
           mapping := d?.map fun d => (d.cand.src, d.cand.dst, d.cand.rel),
           chosen := d?.bind (·.rel),
           kept := (d?.map (·.reason == "kept_decision_new_rule")).getD false,
           declaredBy := (d?.map (·.cand.declaredBy)).getD #[],
           sources := (d?.map (·.cand.sources)).getD #[],
           dataWeight := match d? with | some d => d.cand.data.both + d.cand.data.onlyX + d.cand.data.onlyY | none => 0,
           proofDepth := proofDepth,
           proof := proofCert,
           minimality := minimality }

/-- The action the tool took, as a sentence. -/
def Ctx.actionText (c : Ctx) (l : Lang) (it : Item) : String :=
  match it.mapping, it.status, l with
  | some _, .difference, .en =>
    if it.kept then "Kept, because a person decided it; the decision adds the rule above."
    else match it.mapping, it.chosen with
    | some (x, y, r), some r2 => s!"Dropped '{r.name}' and linked: {c.relText .en x y r2}."
    | some (_, _, r), _ => s!"Dropped '{r.name}'; every weaker relation also adds a rule, so the pair stays unlinked."
    | none, _ => "Reported."
  | some _, .difference, .ko =>
    if it.kept then "사람이 정한 관계라 그대로 두었다. 이 결정으로 위 규칙이 새로 생긴다."
    else match it.mapping, it.chosen with
    | some (x, y, r), some r2 => s!"'{r.nameKo}'를 버리고 이렇게 이었다: {c.relText .ko x y r2}."
    | some (_, _, r), _ => s!"'{r.nameKo}'를 버렸다. 더 약한 관계도 모두 새 규칙을 만들어 잇지 않았다."
    | none, _ => "보고만 했다."
  | some _, .conflict, .en => "Kept out of the merge. The declared relation is refuted: change the declaration or one of the rules below."
  | some _, .conflict, .ko => "병합에서 뺐다. 선언된 관계가 반증됐다. 선언이나 아래 규칙 하나를 고쳐야 한다."
  | some _, .discarded, .en => "Dropped the candidate; it was not declared, so this is not a conflict."
  | some _, .discarded, .ko => "후보를 버렸다. 선언된 관계가 아니므로 충돌로 세지 않는다."
  | some _, .unconfirmed, .en => "Left unlinked."
  | some _, .unconfirmed, .ko => "잇지 않고 두었다."
  | _, _, .en => match it.kind with
    | .selfContra => s!"Stopped every check that involves {it.ontos.toList.head?.getD ""}. Remove one of the rules below."
    | .unsatAlone => "Mappings to this class are not counted as passed."
    | .heldFact => "Counted against the schema rule in the schema review."
    | _ => "Reported."
  | _, _, .ko => match it.kind with
    | .selfContra => s!"{it.ontos.toList.head?.getD ""}가 낀 검사를 모두 멈췄다. 아래 규칙 하나를 빼면 풀린다."
    | .unsatAlone => "이 클래스로 가는 매핑은 통과로 치지 않는다."
    | .heldFact => "스키마 점검에서 이 규칙을 깨는 사실로 셌다."
    | _ => "보고만 했다."

/-- All items of an analysis, grouped by cause. -/
def buildItems (a : Analysis) : Array Item := Id.run do
  let c := a.ctx
  let sig := c.ws.sig
  let mut jobs : Array (Finding × Status × Option Decision) := #[]
  for f in a.issues do
    jobs := jobs.push (f, if f.kind == .selfContra then .conflict else .unconfirmed, none)
  for d in a.decisions do
    if d.findings.isEmpty then continue
    let st := d.status
    let st := if st == .matched then .difference else st
    for f in d.findings.extract 0 1 do
      let st' := if d.reason == "kept_decision_new_rule" then Status.difference
        else if d.rel.isSome && d.rel != some d.cand.rel then Status.difference
        else if d.rel.isNone && st == .unconfirmed && !d.residual then Status.difference else st
      jobs := jobs.push (f, st', some d)
  -- each item is confirmed on its own (pure), so a large check confirms them in parallel
  let mk := fun ((f, st, d?) : Finding × Status × Option Decision) => mkItem c sig f st d?
  let items := if c.par then parMap jobs mk (chunk := 1) else jobs.map mk
  -- group by cause: same kind and same rule sentences
  let mut byId : Std.HashMap String Nat := {}
  let mut out : Array Item := #[]
  for it in items do
    match byId.get? it.id with
    | some k =>
      out := out.modify k fun o => match it.mapping with
        | some (x, y, _) => { o with also := o.also.push (x, y), dataWeight := o.dataWeight + it.dataWeight }
        | none => o
    | none =>
      byId := byId.insert it.id out.size
      out := out.push it
  let rank (s : Status) : Nat := match s with
    | .conflict => 0 | .difference => 1 | .discarded => 2 | .unconfirmed => 3 | .matched => 4
  return out.qsort fun x y =>
    if rank x.status != rank y.status then rank x.status < rank y.status
    else if x.also.size != y.also.size then x.also.size > y.also.size
    else if x.dataWeight != y.dataWeight then x.dataWeight > y.dataWeight
    else x.id < y.id

end MetaOntology
