import MetaOntology.Logic.Proof
import Std.Data.HashMap
import Std.Data.HashSet

/-!
# Unverified Tableau prover generating `Proof` certificates

Searches at arbitrary depth using saturation, witness introduction, equality
congruence (`func`, `maxCard ≤ 1`, `key`, individuals), transitivity, reverse
restriction subproofs (`allValRev`, `minCardRev`), and multi-way branching
(`union`, `oneOf`, `domAny`, `rngAny`, `comp`).

Every certificate returned by `prove` is double-checked by `checkProof` before
being returned; soundness rests solely on `checkProof_sound`.
-/

namespace MetaOntology

namespace Prover

/-- BFS for a directed property chain from `(p, false)` to `(q, false)`. -/
def findPropUpChain (rules : List Rule) (p q : Nat) : Option (List PropStep) := Id.run do
  if p == q then return some []
  let mut adj : Std.HashMap (Nat × Bool) (Array (Nat × Bool × PropStep)) := {}
  let addEdge (m : Std.HashMap (Nat × Bool) (Array (Nat × Bool × PropStep)))
      (k : Nat × Bool) (v : Nat × Bool × PropStep) :=
    m.insert k ((m.getD k #[]).push v)
  for r in rules do
    match r with
    | .subProp a b =>
      adj := addEdge adj (a, false) (b, false, .subProp a b false)
      adj := addEdge adj (a, true) (b, true, .subProp a b true)
    | .inv a b =>
      adj := addEdge adj (a, false) (b, true, .invL a b false)
      adj := addEdge adj (a, true) (b, false, .invL a b true)
      adj := addEdge adj (b, false) (a, true, .invR a b false)
      adj := addEdge adj (b, true) (a, false, .invR a b true)
    | .symm a =>
      adj := addEdge adj (a, false) (a, true, .symm a false)
      adj := addEdge adj (a, true) (a, false, .symm a true)
    | _ => pure ()
  let start := (p, false)
  let goal := (q, false)
  let mut parent : Std.HashMap (Nat × Bool) ((Nat × Bool) × PropStep) := {}
  let mut visited : Std.HashSet (Nat × Bool) := ({} : Std.HashSet (Nat × Bool)).insert start
  let mut queue : Array (Nat × Bool) := #[start]
  let mut qi := 0
  let mut found := false
  while qi < queue.size do
    let cur := queue[qi]!
    qi := qi + 1
    if cur == goal then
      found := true
      break
    for (nxtP, nxtD, st) in adj.getD cur #[] do
      let nxt := (nxtP, nxtD)
      if !visited.contains nxt then
        visited := visited.insert nxt
        parent := parent.insert nxt (cur, st)
        queue := queue.push nxt
  if !found then return none
  let mut revSteps : Array PropStep := #[]
  let mut cur := goal
  let mut fuel := visited.size + 1
  while cur != start && fuel > 0 do
    fuel := fuel - 1
    match parent.get? cur with
    | some (prev, st) =>
      revSteps := revSteps.push st
      cur := prev
    | none => return none
  if cur != start then return none
  return some revSteps.toList.reverse

/-- BFS for a `sameUnit` chain from `p` to `q`. -/
def findUnitChain (rules : List Rule) (p q : Nat) : Option (List UnitStep) := Id.run do
  if p == q then return some []
  let mut adj : Std.HashMap Nat (Array (Nat × UnitStep)) := {}
  for r in rules do
    match r with
    | .sameUnit a b =>
      adj := adj.insert a ((adj.getD a #[]).push (b, { p := a, q := b, rev := false }))
      adj := adj.insert b ((adj.getD b #[]).push (a, { p := a, q := b, rev := true }))
    | _ => pure ()
  let mut parent : Std.HashMap Nat (Nat × UnitStep) := {}
  let mut visited : Std.HashSet Nat := ({} : Std.HashSet Nat).insert p
  let mut queue : Array Nat := #[p]
  let mut qi := 0
  let mut found := false
  while qi < queue.size do
    let cur := queue[qi]!
    qi := qi + 1
    if cur == q then
      found := true
      break
    for (nxt, st) in adj.getD cur #[] do
      if !visited.contains nxt then
        visited := visited.insert nxt
        parent := parent.insert nxt (cur, st)
        queue := queue.push nxt
  if !found then return none
  let mut revSteps : Array UnitStep := #[]
  let mut cur := q
  let mut fuel := visited.size + 1
  while cur != p && fuel > 0 do
    fuel := fuel - 1
    match parent.get? cur with
    | some (prev, st) =>
      revSteps := revSteps.push st
      cur := prev
    | none => return none
  if cur != p then return none
  return some revSteps.toList.reverse

/-- Check for a global unit clash independent of any node. -/
def findUnitClash (rules : List Rule) : Option Proof := Id.run do
  let mut units : Array (Nat × String) := #[]
  for r in rules do
    if let .unit p u := r then units := units.push (p, u)
  for (p, u1) in units do
    for (q, u2) in units do
      if u1 != u2 then
        if let some ch := findUnitChain rules p q then
          return some (.clashUnit p q u1 u2 ch)
  return none

/-- Mutable-style state of one Tableau branch. -/
structure TState where
  nextNode : Nat
  facts : Array Fact := #[]
  factSet : Std.HashSet Fact := {}
  /-- Witnessed `(u, kind, arg1, arg2)` to avoid duplicate existential nodes. -/
  witnessed : Std.HashSet (Nat × Nat × Nat × Nat) := {}
  /-- Branched `(u, ruleIdx)` to avoid re-branching on the same rule/node. -/
  branched : Std.HashSet (Nat × Nat) := {}
  /-- Individuals already introduced as nodes: `ind -> node`. -/
  indNode : Std.HashMap Nat Nat := {}
  /-- `(u, a, p, d)` already tried for `allValRevIntro`. -/
  allValRevTried : Std.HashSet (Nat × Nat × Nat × Nat) := {}
  /-- `(u, v)` already tried for `neqIntro`. -/
  neqTried : Std.HashSet (Nat × Nat) := {}
  deriving Inhabited

def TState.addRaw (st : TState) (f : Fact) : TState :=
  if st.factSet.contains f then st
  else
    let st := { st with facts := st.facts.push f, factSet := st.factSet.insert f }
    match f with
    | .eqInd u i =>
      if st.indNode.contains i then st else { st with indNode := st.indNode.insert i u }
    | _ => st

/-- Facts directly referenced by a `Step` (for proof certificate pruning). -/
def stepPremises : Step → List Fact
  | .sub u a _ => [.cls u a]
  | .subPropRel p _ u v => [.rel p u v]
  | .subPropOut p _ u => [.hasOut p u]
  | .subPropIn p _ u => [.hasIn p u]
  | .subPropLit p _ u s => [.litRel p u s]
  | .domRel p _ u v => [.rel p u v]
  | .domOut p _ u => [.hasOut p u]
  | .domLit p _ u s => [.litRel p u s]
  | .rngRel p _ u v => [.rel p u v]
  | .rngIn p _ v => [.hasIn p v]
  | .relOut p u v => [.rel p u v]
  | .relIn p u v => [.rel p u v]
  | .litOut p u s => [.litRel p u s]
  | .inter u _ bs => bs.map (Fact.cls u)
  | .invRel p q u v rev => [if !rev then .rel p u v else .rel q u v]
  | .invOutIn p q u rev => [if !rev then .hasOut p u else .hasOut q u]
  | .invInOut p q u rev => [if !rev then .hasIn p u else .hasIn q u]
  | .symmRel p u v => [.rel p u v]
  | .symmOutIn p u => [.hasOut p u]
  | .symmInOut p u => [.hasIn p u]
  | .trans p u v w => [.rel p u v, .rel p v w]
  | .allVal a p _ u v => [.cls u a, .rel p u v]
  | .hasLit a _ u _ => [.cls u a]
  | .defnCls a _ _ u _ => [.cls u a]
  | .defnLit a _ _ u _ => [.cls u a]
  | .defnRev _ b p u s => [.cls u b, .litRel p u s]
  | .someValOut a _ _ u => [.cls u a]
  | .minCardOut a _ _ u => [.cls u a]
  | .someValRev _ p d u v => [.rel p u v, .cls v d]
  | .hasValRev _ p i u v => [.rel p u v, .eqInd v i]
  | .hasLitRev _ p u s => [.litRel p u s]
  | .minCardRevZero .. => []
  | .minCardRevOne _ p u => [.hasOut p u]
  | .minCardRevSub _ _ _ c _ _ u _ => [.cls u c]
  | .minCardRevWitnesses _ p _ u vs =>
    vs.map (Fact.rel p u) ++
    (let rec pairs : List Nat → List Fact
      | [] => []
      | x :: xs => xs.flatMap (fun y => [.neq x y, .neq y x]) ++ pairs xs
     pairs vs)
  | .maxCardRevSub _ _ _ c _ _ u _ => [.cls u c]
  | .maxCardRevFunc .. => []
  | .funcEq p u v w => [.rel p u v, .rel p u w]
  | .maxCard1Eq a p _ u v w => [.cls u a, .rel p u v, .rel p u w]
  | .keyEq a p u v w => [.cls u a, .cls v a, .rel p u w, .rel p v w]
  | .indEq u v i => [.eqInd u i, .eqInd v i]
  | .eqSymm u v => [.eq u v]
  | .eqSubstCls u v a => [.eq u v, .cls u a]
  | .eqSubstNegCls u v a => [.eq u v, .negCls u a]
  | .eqSubstRelL p u v w => [.eq u v, .rel p u w]
  | .eqSubstRelR p u v w => [.eq u v, .rel p w u]
  | .eqSubstLit p u v s => [.eq u v, .litRel p u s]
  | .eqSubstInd u v i => [.eq u v, .eqInd u i]
  | .isA u i _ => [.eqInd u i]
  | .notA u i _ => [.eqInd u i]
  | .edge _ i j u v => [.eqInd u i, .eqInd v j]
  | .attr _ i u _ => [.eqInd u i]
  | .oneOfRev _ u i _ => [.eqInd u i]
  | .compNeg a b u rev => [if !rev then .cls u a else .cls u b]
  | .compPos a b u rev => [if !rev then .negCls u b else .negCls u a]
  | .diffInd i j u v => [.eqInd u i, .eqInd v j]
  | .chain p q _ u v w => [.rel p u v, .rel q v w]

/-- Collect all facts referenced anywhere in a `Proof` tree. -/
partial def proofUsedFacts (pf : Proof) (acc : Std.HashSet Fact := {}) : Std.HashSet Fact :=
  match pf with
  | .step st rest =>
    let acc := proofUsedFacts rest acc
    (stepPremises st).foldl (fun s f => s.insert f) acc
  | .someValIntro a _ _ u rest => (proofUsedFacts rest acc).insert (.cls u a)
  | .minCardIntro a _ _ u rest => (proofUsedFacts rest acc).insert (.cls u a)
  | .hasValIntro a _ _ u rest => (proofUsedFacts rest acc).insert (.cls u a)
  | .indIntro _ rest => proofUsedFacts rest acc
  | .overlapIntro _ _ rest => proofUsedFacts rest acc
  | .allValRevIntro _ _ _ _ sub rest => proofUsedFacts sub (proofUsedFacts rest acc)
  | .neqIntro _ _ sub rest => proofUsedFacts sub (proofUsedFacts rest acc)
  | .unionBranch a u _ brs =>
    let acc := brs.foldl (fun s p => proofUsedFacts p s) acc
    acc.insert (.cls u a)
  | .oneOfBranch a u _ brs =>
    let acc := brs.foldl (fun s p => proofUsedFacts p s) acc
    acc.insert (.cls u a)
  | .domAnyBranch p u _ brs =>
    let acc := brs.foldl (fun s p => proofUsedFacts p s) acc
    acc.insert (.hasOut p u)
  | .rngAnyBranch p v _ brs =>
    let acc := brs.foldl (fun s p => proofUsedFacts p s) acc
    acc.insert (.hasIn p v)
  | .compBranch _ _ _ pfA pfB => proofUsedFacts pfA (proofUsedFacts pfB acc)
  | .clashNeg u a => (acc.insert (.cls u a)).insert (.negCls u a)
  | .clashDisj a b u => (acc.insert (.cls u a)).insert (.cls u b)
  | .clashComp a b u => (acc.insert (.cls u a)).insert (.cls u b)
  | .clashNeq u v => (acc.insert (.eq u v)).insert (.neq u v)
  | .clashNegRel p u v => (acc.insert (.rel p u v)).insert (.negRel p u v)
  | .clashIrrefl p u => acc.insert (.rel p u u)
  | .clashDisjProp p q u v => acc.insert (.rel p u v) |>.insert (.rel q u v)
  | .clashMaxCardZero a p u => (acc.insert (.cls u a)).insert (.hasOut p u)
  | .clashCard a _ _ b _ _ u _ => (acc.insert (.cls u a)).insert (.cls u b)
  | .clashCardFunc a _ _ _ u _ => acc.insert (.cls u a)
  | .clashEnum p u s _ => acc.insert (.litRel p u s)
  | .clashUnit .. => acc
  | .clashFuncLit p1 p2 _ u s1 s2 _ _ => (acc.insert (.litRel p1 u s1)).insert (.litRel p2 u s2)
  | .clashMaxCardLit a p1 p2 _ _ u s1 s2 _ _ => ((acc.insert (.cls u a)).insert (.litRel p1 u s1)).insert (.litRel p2 u s2)

/-- Wrap a continuation `Proof` with only the saturation steps actually used by it. -/
def wrapPruned (steps : Array (Step × Fact)) (tail : Proof) : Proof := Id.run do
  let mut needed := proofUsedFacts tail
  let mut out := tail
  let mut i := steps.size
  while i > 0 do
    i := i - 1
    let (st, produced) := steps[i]!
    if needed.contains produced then
      out := .step st out
      for prem in stepPremises st do
        needed := needed.insert prem
  return out

/-- Check for an immediate contradiction in `st`. -/
def findClash (rules : List Rule) (st : TState) : Option Proof := Id.run do
  -- 1. Direct negation clash: cls u a & negCls u a
  for f in st.facts do
    if let .cls u a := f then
      if st.factSet.contains (.negCls u a) then
        return some (.clashNeg u a)
    if let .eq u v := f then
      if st.factSet.contains (.neq u v) then
        return some (.clashNeq u v)
    if let .negRel p u v := f then
      if st.factSet.contains (.rel p u v) then
        return some (.clashNegRel p u v)
  -- 2. Rule-based clashes
  for r in rules do
    match r with
    | .disj a b =>
      for f in st.facts do
        if let .cls u c := f then
          if c == a && st.factSet.contains (.cls u b) then
            return some (.clashDisj a b u)
    | .comp a b =>
      for f in st.facts do
        if let .cls u c := f then
          if c == a && st.factSet.contains (.cls u b) then
            return some (.clashComp a b u)
    | .irrefl p =>
      for f in st.facts do
        if let .rel q u v := f then
          if q == p && u == v then
            return some (.clashIrrefl p u)
    | .disjProp p q =>
      for f in st.facts do
        if let .rel p' u v := f then
          if p' == p && st.factSet.contains (.rel q u v) then
            return some (.clashDisjProp p q u v)
    | .maxCard a p 0 =>
      for f in st.facts do
        if let .cls u c := f then
          if c == a && st.factSet.contains (.hasOut p u) then
            return some (.clashMaxCardZero a p u)
    | .enum p vals =>
      for f in st.facts do
        if let .litRel q u s := f then
          if q == p && !vals.contains s then
            return some (.clashEnum p u s vals)
    | .union a [] =>
      for f in st.facts do
        if let .cls u c := f then
          if c == a then return some (.unionBranch a u [] [])
    | .oneOf a [] =>
      for f in st.facts do
        if let .cls u c := f then
          if c == a then return some (.oneOfBranch a u [] [])
    | .domAny p [] =>
      for f in st.facts do
        if let .hasOut q u := f then
          if q == p then return some (.domAnyBranch p u [] [])
    | .rngAny p [] =>
      for f in st.facts do
        if let .hasIn q v := f then
          if q == p then return some (.rngAnyBranch p v [] [])
    | .minCard a p n =>
      for f in st.facts do
        if let .cls u c := f then
          if c == a then
            for r' in rules do
              match r' with
              | .maxCard b q m =>
                if m < n && st.factSet.contains (.cls u b) then
                  if let some ch := findPropUpChain rules p q then
                    return some (.clashCard a p n b q m u ch)
              | .func q =>
                if 1 < n then
                  if let some ch := findPropUpChain rules p q then
                    return some (.clashCardFunc a p n q u ch)
              | _ => pure ()
    | .func q =>
      for i in [0:st.facts.size] do
        if let .litRel p1 u s1 := st.facts[i]! then
          if let some ch1 := findPropUpChain rules p1 q then
            for j in [i + 1 : st.facts.size] do
              if let .litRel p2 u' s2 := st.facts[j]! then
                if u' == u && s1 != s2 then
                  if let some ch2 := findPropUpChain rules p2 q then
                    return some (.clashFuncLit p1 p2 q u s1 s2 ch1 ch2)
    | .maxCard a q m =>
      if m ≤ 1 then
        for i in [0:st.facts.size] do
          if let .litRel p1 u s1 := st.facts[i]! then
            if st.factSet.contains (.cls u a) then
              if let some ch1 := findPropUpChain rules p1 q then
                for j in [i + 1 : st.facts.size] do
                  if let .litRel p2 u' s2 := st.facts[j]! then
                    if u' == u && s1 != s2 then
                      if let some ch2 := findPropUpChain rules p2 q then
                        return some (.clashMaxCardLit a p1 p2 q m u s1 s2 ch1 ch2)
    | _ => pure ()
  return none

/-- Saturate non-branching steps until fixpoint (or step limit), returning
the updated state, recorded `(Step, Fact)` list, and an optional immediate clash. -/
def saturate (rules : List Rule) (st0 : TState) (maxSteps : Nat := 4000) :
    TState × Array (Step × Fact) × Option Proof := Id.run do
  let mut st := st0
  let mut steps : Array (Step × Fact) := #[]
  let emit (st : TState) (steps : Array (Step × Fact)) (s : Step) (f : Fact) :
      TState × Array (Step × Fact) :=
    if st.factSet.contains f then (st, steps)
    else (st.addRaw f, steps.push (s, f))
  if let some cl := findClash rules st then
    return (st, steps, some cl)
  let mut changed := true
  while changed && steps.size < maxSteps do
    changed := false
    let prevSize := st.facts.size
    let curFacts := st.facts
    -- A. Derived hasOut / hasIn from rel / litRel
    for f in curFacts do
      match f with
      | .rel p u v =>
        let (st1, s1) := emit st steps (.relOut p u v) (.hasOut p u)
        let (st2, s2) := emit st1 s1 (.relIn p u v) (.hasIn p v)
        st := st2; steps := s2
      | .litRel p u s =>
        let (st1, s1) := emit st steps (.litOut p u s) (.hasOut p u)
        st := st1; steps := s1
      | .eq u v =>
        if u != v then
          let (st1, s1) := emit st steps (.eqSymm u v) (.eq v u)
          st := st1; steps := s1
      | _ => pure ()
    -- B. Equality from shared individual
    for i in [0:curFacts.size] do
      if let .eqInd u ind := curFacts[i]! then
        for j in [i + 1 : curFacts.size] do
          if let .eqInd v ind' := curFacts[j]! then
            if ind == ind' && u != v then
              let (st1, s1) := emit st steps (.indEq u v ind) (.eq u v)
              let (st2, s2) := emit st1 s1 (.indEq v u ind) (.eq v u)
              st := st2; steps := s2
    -- C. Equality congruence (substitute across eq u v)
    let eqPairs : Array (Nat × Nat) := curFacts.filterMap fun f =>
      match f with | .eq u v => if u != v then some (u, v) else none | _ => none
    if !eqPairs.isEmpty then
      for (u, v) in eqPairs do
        for f in curFacts do
          match f with
          | .cls x a =>
            if x == u then
              let (st1, s1) := emit st steps (.eqSubstCls u v a) (.cls v a)
              st := st1; steps := s1
          | .negCls x a =>
            if x == u then
              let (st1, s1) := emit st steps (.eqSubstNegCls u v a) (.negCls v a)
              st := st1; steps := s1
          | .rel p x w =>
            if x == u then
              let (st1, s1) := emit st steps (.eqSubstRelL p u v w) (.rel p v w)
              st := st1; steps := s1
            if w == u then
              let (st1, s1) := emit st steps (.eqSubstRelR p u v x) (.rel p x v)
              st := st1; steps := s1
          | .litRel p x s =>
            if x == u then
              let (st1, s1) := emit st steps (.eqSubstLit p u v s) (.litRel p v s)
              st := st1; steps := s1
          | .eqInd x ind =>
            if x == u then
              let (st1, s1) := emit st steps (.eqSubstInd u v ind) (.eqInd v ind)
              st := st1; steps := s1
          | _ => pure ()
    -- D. Rule-driven steps
    for r in rules do
      match r with
      | .sub a b =>
        for f in curFacts do
          if let .cls u c := f then
            if c == a then
              let (st1, s1) := emit st steps (.sub u a b) (.cls u b)
              st := st1; steps := s1
      | .subProp p q =>
        for f in curFacts do
          match f with
          | .rel r' u v =>
            if r' == p then
              let (st1, s1) := emit st steps (.subPropRel p q u v) (.rel q u v)
              st := st1; steps := s1
          | .hasOut r' u =>
            if r' == p then
              let (st1, s1) := emit st steps (.subPropOut p q u) (.hasOut q u)
              st := st1; steps := s1
          | .hasIn r' u =>
            if r' == p then
              let (st1, s1) := emit st steps (.subPropIn p q u) (.hasIn q u)
              st := st1; steps := s1
          | .litRel r' u s =>
            if r' == p then
              let (st1, s1) := emit st steps (.subPropLit p q u s) (.litRel q u s)
              st := st1; steps := s1
          | _ => pure ()
      | .dom p a =>
        for f in curFacts do
          match f with
          | .rel r' u v =>
            if r' == p then
              let (st1, s1) := emit st steps (.domRel p a u v) (.cls u a)
              st := st1; steps := s1
          | .hasOut r' u =>
            if r' == p then
              let (st1, s1) := emit st steps (.domOut p a u) (.cls u a)
              st := st1; steps := s1
          | .litRel r' u s =>
            if r' == p then
              let (st1, s1) := emit st steps (.domLit p a u s) (.cls u a)
              st := st1; steps := s1
          | _ => pure ()
      | .rng p a =>
        for f in curFacts do
          match f with
          | .rel r' u v =>
            if r' == p then
              let (st1, s1) := emit st steps (.rngRel p a u v) (.cls v a)
              st := st1; steps := s1
          | .hasIn r' v =>
            if r' == p then
              let (st1, s1) := emit st steps (.rngIn p a v) (.cls v a)
              st := st1; steps := s1
          | _ => pure ()
      | .inter a bs =>
        for u in [0:st.nextNode] do
          if !st.factSet.contains (.cls u a) && bs.all (fun b => st.factSet.contains (.cls u b)) then
            let (st1, s1) := emit st steps (.inter u a bs) (.cls u a)
            st := st1; steps := s1
      | .inv p q =>
        for f in curFacts do
          match f with
          | .rel r' u v =>
            if r' == p then
              let (st1, s1) := emit st steps (.invRel p q u v false) (.rel q v u)
              st := st1; steps := s1
            if r' == q then
              let (st1, s1) := emit st steps (.invRel p q u v true) (.rel p v u)
              st := st1; steps := s1
          | .hasOut r' u =>
            if r' == p then
              let (st1, s1) := emit st steps (.invOutIn p q u false) (.hasIn q u)
              st := st1; steps := s1
            if r' == q then
              let (st1, s1) := emit st steps (.invOutIn p q u true) (.hasIn p u)
              st := st1; steps := s1
          | .hasIn r' u =>
            if r' == p then
              let (st1, s1) := emit st steps (.invInOut p q u false) (.hasOut q u)
              st := st1; steps := s1
            if r' == q then
              let (st1, s1) := emit st steps (.invInOut p q u true) (.hasOut p u)
              st := st1; steps := s1
          | _ => pure ()
      | .symm p =>
        for f in curFacts do
          match f with
          | .rel r' u v =>
            if r' == p then
              let (st1, s1) := emit st steps (.symmRel p u v) (.rel p v u)
              st := st1; steps := s1
          | .hasOut r' u =>
            if r' == p then
              let (st1, s1) := emit st steps (.symmOutIn p u) (.hasIn p u)
              st := st1; steps := s1
          | .hasIn r' u =>
            if r' == p then
              let (st1, s1) := emit st steps (.symmInOut p u) (.hasOut p u)
              st := st1; steps := s1
          | _ => pure ()
      | .trans p =>
        for f1 in curFacts do
          if let .rel r1 u v := f1 then
            if r1 == p then
              for f2 in curFacts do
                if let .rel r2 v' w := f2 then
                  if r2 == p && v' == v then
                    let (st1, s1) := emit st steps (.trans p u v w) (.rel p u w)
                    st := st1; steps := s1
      | .chain p q r =>
        for f1 in curFacts do
          if let .rel r1 u v := f1 then
            if r1 == p then
              for f2 in curFacts do
                if let .rel r2 v' w := f2 then
                  if r2 == q && v' == v then
                    let (st1, s1) := emit st steps (.chain p q r u v w) (.rel r u w)
                    st := st1; steps := s1
      | .allVal a p d =>
        for f1 in curFacts do
          if let .cls u c := f1 then
            if c == a then
              for f2 in curFacts do
                if let .rel r' u' v := f2 then
                  if r' == p && u' == u then
                    let (st1, s1) := emit st steps (.allVal a p d u v) (.cls v d)
                    st := st1; steps := s1
      | .hasLit a p s =>
        for f in curFacts do
          if let .cls u c := f then
            if c == a then
              let (st1, s1) := emit st steps (.hasLit a p u s) (.litRel p u s)
              st := st1; steps := s1
      | .defn a b p s =>
        for f in curFacts do
          if let .cls u c := f then
            if c == a then
              let (st1, s1) := emit st steps (.defnCls a b p u s) (.cls u b)
              let (st2, s2) := emit st1 s1 (.defnLit a b p u s) (.litRel p u s)
              st := st2; steps := s2
            if c == b && st.factSet.contains (.litRel p u s) then
              let (st1, s1) := emit st steps (.defnRev a b p u s) (.cls u a)
              st := st1; steps := s1
      | .someVal a p d =>
        for f in curFacts do
          if let .cls u c := f then
            if c == a then
              let (st1, s1) := emit st steps (.someValOut a p d u) (.hasOut p u)
              st := st1; steps := s1
      | .minCard a p n =>
        if n > 0 then
          for f in curFacts do
            if let .cls u c := f then
              if c == a then
                let (st1, s1) := emit st steps (.minCardOut a p n u) (.hasOut p u)
                st := st1; steps := s1
      | .someValRev a p d =>
        for f in curFacts do
          if let .rel r' u v := f then
            if r' == p && st.factSet.contains (.cls v d) then
              let (st1, s1) := emit st steps (.someValRev a p d u v) (.cls u a)
              st := st1; steps := s1
      | .hasValRev a p ind =>
        for f in curFacts do
          if let .rel r' u v := f then
            if r' == p && st.factSet.contains (.eqInd v ind) then
              let (st1, s1) := emit st steps (.hasValRev a p ind u v) (.cls u a)
              st := st1; steps := s1
      | .hasLitRev a p s =>
        for f in curFacts do
          if let .litRel r' u s' := f then
            if r' == p && s' == s then
              let (st1, s1) := emit st steps (.hasLitRev a p u s) (.cls u a)
              st := st1; steps := s1
      | .minCardRev a p n =>
        if n == 0 then
          for u in [0:st.nextNode] do
            let (st1, s1) := emit st steps (.minCardRevZero a p u) (.cls u a)
            st := st1; steps := s1
        else if n == 1 then
          for f in curFacts do
            if let .hasOut r' u := f then
              if r' == p then
                let (st1, s1) := emit st steps (.minCardRevOne a p u) (.cls u a)
                st := st1; steps := s1
        for r' in rules do
          if let .minCard c q m := r' then
            if n ≤ m then
              if let some ch := findPropUpChain rules q p then
                for f in curFacts do
                  if let .cls u c' := f then
                    if c' == c then
                      let (st1, s1) := emit st steps (.minCardRevSub a p n c q m u ch) (.cls u a)
                      st := st1; steps := s1
      | .maxCardRev a p n =>
        for r' in rules do
          match r' with
          | .maxCard c q m =>
            if m ≤ n then
              if let some ch := findPropUpChain rules p q then
                for f in curFacts do
                  if let .cls u c' := f then
                    if c' == c then
                      let (st1, s1) := emit st steps (.maxCardRevSub a p n c q m u ch) (.cls u a)
                      st := st1; steps := s1
          | .func q =>
            if 1 ≤ n then
              if let some ch := findPropUpChain rules p q then
                for u in [0:st.nextNode] do
                  let (st1, s1) := emit st steps (.maxCardRevFunc a p n q u ch) (.cls u a)
                  st := st1; steps := s1
          | _ => pure ()
      | .func p =>
        for i in [0:curFacts.size] do
          if let .rel r1 u v := curFacts[i]! then
            if r1 == p then
              for j in [i + 1 : curFacts.size] do
                if let .rel r2 u' w := curFacts[j]! then
                  if r2 == p && u' == u && v != w then
                    let (st1, s1) := emit st steps (.funcEq p u v w) (.eq v w)
                    st := st1; steps := s1
      | .maxCard a p m =>
        if m ≤ 1 then
          for i in [0:curFacts.size] do
            if let .rel r1 u v := curFacts[i]! then
              if r1 == p && st.factSet.contains (.cls u a) then
                for j in [i + 1 : curFacts.size] do
                  if let .rel r2 u' w := curFacts[j]! then
                    if r2 == p && u' == u && v != w then
                      let (st1, s1) := emit st steps (.maxCard1Eq a p m u v w) (.eq v w)
                      st := st1; steps := s1
      | .key a p =>
        for i in [0:curFacts.size] do
          if let .rel r1 u w := curFacts[i]! then
            if r1 == p && st.factSet.contains (.cls u a) then
              for j in [i + 1 : curFacts.size] do
                if let .rel r2 v w' := curFacts[j]! then
                  if r2 == p && w' == w && u != v && st.factSet.contains (.cls v a) then
                    let (st1, s1) := emit st steps (.keyEq a p u v w) (.eq u v)
                    st := st1; steps := s1
      | .isA ind a =>
        for f in curFacts do
          if let .eqInd u ind' := f then
            if ind' == ind then
              let (st1, s1) := emit st steps (.isA u ind a) (.cls u a)
              st := st1; steps := s1
      | .notA ind a =>
        for f in curFacts do
          if let .eqInd u ind' := f then
            if ind' == ind then
              let (st1, s1) := emit st steps (.notA u ind a) (.negCls u a)
              st := st1; steps := s1
      | .edge p ind1 ind2 =>
        for f1 in curFacts do
          if let .eqInd u i1 := f1 then
            if i1 == ind1 then
              for f2 in curFacts do
                if let .eqInd v i2 := f2 then
                  if i2 == ind2 then
                    let (st1, s1) := emit st steps (.edge p ind1 ind2 u v) (.rel p u v)
                    st := st1; steps := s1
      | .attr p ind s =>
        for f in curFacts do
          if let .eqInd u ind' := f then
            if ind' == ind then
              let (st1, s1) := emit st steps (.attr p ind u s) (.litRel p u s)
              st := st1; steps := s1
      | .oneOf a is =>
        for f in curFacts do
          if let .eqInd u ind := f then
            if is.contains ind then
              let (st1, s1) := emit st steps (.oneOfRev a u ind is) (.cls u a)
              st := st1; steps := s1
      | .comp a b =>
        for f in curFacts do
          match f with
          | .cls u c =>
            if c == a then
              let (st1, s1) := emit st steps (.compNeg a b u false) (.negCls u b)
              st := st1; steps := s1
            if c == b then
              let (st1, s1) := emit st steps (.compNeg a b u true) (.negCls u a)
              st := st1; steps := s1
          | .negCls u c =>
            if c == b then
              let (st1, s1) := emit st steps (.compPos a b u false) (.cls u a)
              st := st1; steps := s1
            if c == a then
              let (st1, s1) := emit st steps (.compPos a b u true) (.cls u b)
              st := st1; steps := s1
          | _ => pure ()
      | .diffInd ind1 ind2 =>
        for f1 in curFacts do
          if let .eqInd u i1 := f1 then
            if i1 == ind1 then
              for f2 in curFacts do
                if let .eqInd v i2 := f2 then
                  if i2 == ind2 then
                    let (st1, s1) := emit st steps (.diffInd ind1 ind2 u v) (.neq u v)
                    if u == v then
                      let (st2, s2) := emit st1 s1 (.indEq u u ind1) (.eq u u)
                      st := st2; steps := s2
                    else
                      st := st1; steps := s1
      | _ => pure ()
    if st.facts.size > prevSize then
      changed := true
      if let some cl := findClash rules st then
        return (st, steps, some cl)
  return (st, steps, findClash rules st)

/-- Recursive Tableau search with fuel (depth), a node cap and a budget of search
calls shared by the whole search: a failing search tries every branch, so without
the budget its work grows exponentially. Returns the proof and the budget left. -/
partial def search (rules : List Rule) (st0 : TState) (fuel : Nat) (maxNodes : Nat) (budget : Nat) :
    Option Proof × Nat := Id.run do
  if budget == 0 then return (none, 0)
  let mut bud := budget - 1
  let (st, steps, clash?) := saturate rules st0
  if let some cl := clash? then
    return (some (wrapPruned steps cl), bud)
  if fuel == 0 then
    return (none, bud)

  -- 1. Introduce connected individual nodes for `.edge p i j` or `.diffInd i j` when one endpoint is present
  if st.nextNode < maxNodes then
    for r in rules do
      match r with
      | .edge _ i j | .diffInd i j =>
        if st.indNode.contains i && !st.indNode.contains j then
          let st' := ({ st with nextNode := st.nextNode + 1 }).addRaw (.eqInd st.nextNode j)
          let (r, bud') := search rules st' (fuel - 1) maxNodes bud
          bud := bud'
          if let some pf := r then
            return (some (wrapPruned steps (.indIntro j pf)), bud)
        if st.indNode.contains j && !st.indNode.contains i then
          let st' := ({ st with nextNode := st.nextNode + 1 }).addRaw (.eqInd st.nextNode i)
          let (r, bud') := search rules st' (fuel - 1) maxNodes bud
          bud := bud'
          if let some pf := r then
            return (some (wrapPruned steps (.indIntro i pf)), bud)
      | _ => pure ()

  -- 2. Branching on `union`, `oneOf`, `domAny`, `rngAny` BEFORE spawning deep witnesses
  --    (keeps node count small and handles multi-branching cleanly)
  for rIdx in [0:rules.length] do
    let r := rules[rIdx]!
    match r with
    | .union a bs =>
      if !bs.isEmpty then
        for u in [0:st.nextNode] do
          if st.factSet.contains (.cls u a) && !st.branched.contains (u, rIdx) then
            if !bs.any (fun b => st.factSet.contains (.cls u b)) then
              let stBase := { st with branched := st.branched.insert (u, rIdx) }
              let mut pfs : Array Proof := #[]
              let mut ok := true
              for b in bs do
                let (r, bud') := search rules (stBase.addRaw (.cls u b)) (fuel - 1) maxNodes bud
                bud := bud'
                match r with
                | some pf => pfs := pfs.push pf
                | none => ok := false; break
              if ok then
                return (some (wrapPruned steps (.unionBranch a u bs pfs.toList)), bud)
    | .oneOf a is =>
      if !is.isEmpty then
        for u in [0:st.nextNode] do
          if st.factSet.contains (.cls u a) && !st.branched.contains (u, rIdx) then
            if !is.any (fun i => st.factSet.contains (.eqInd u i)) then
              let stBase := { st with branched := st.branched.insert (u, rIdx) }
              let mut pfs : Array Proof := #[]
              let mut ok := true
              for ind in is do
                let (r, bud') := search rules (stBase.addRaw (.eqInd u ind)) (fuel - 1) maxNodes bud
                bud := bud'
                match r with
                | some pf => pfs := pfs.push pf
                | none => ok := false; break
              if ok then
                return (some (wrapPruned steps (.oneOfBranch a u is pfs.toList)), bud)
    | .domAny p as =>
      if !as.isEmpty then
        for u in [0:st.nextNode] do
          if st.factSet.contains (.hasOut p u) && !st.branched.contains (u, rIdx) then
            if !as.any (fun a => st.factSet.contains (.cls u a)) then
              let stBase := { st with branched := st.branched.insert (u, rIdx) }
              let mut pfs : Array Proof := #[]
              let mut ok := true
              for a in as do
                let (r, bud') := search rules (stBase.addRaw (.cls u a)) (fuel - 1) maxNodes bud
                bud := bud'
                match r with
                | some pf => pfs := pfs.push pf
                | none => ok := false; break
              if ok then
                return (some (wrapPruned steps (.domAnyBranch p u as pfs.toList)), bud)
    | .rngAny p as =>
      if !as.isEmpty then
        for v in [0:st.nextNode] do
          if st.factSet.contains (.hasIn p v) && !st.branched.contains (v, rIdx) then
            if !as.any (fun a => st.factSet.contains (.cls v a)) then
              let stBase := { st with branched := st.branched.insert (v, rIdx) }
              let mut pfs : Array Proof := #[]
              let mut ok := true
              for a in as do
                let (r, bud') := search rules (stBase.addRaw (.cls v a)) (fuel - 1) maxNodes bud
                bud := bud'
                match r with
                | some pf => pfs := pfs.push pf
                | none => ok := false; break
              if ok then
                return (some (wrapPruned steps (.rngAnyBranch p v as pfs.toList)), bud)
    | _ => pure ()

  -- 3. Deterministic witness introductions: hasVal, someVal, minCard (lowest node id first)
  if st.nextNode < maxNodes then
    for u in [0:st.nextNode] do
      for r in rules do
        match r with
        | .hasVal a p ind =>
          if st.factSet.contains (.cls u a) && !st.witnessed.contains (u, 0, p, ind) then
            let already := st.facts.any fun f => match f with
              | .rel q u' v => q == p && u' == u && st.factSet.contains (.eqInd v ind)
              | _ => false
            if !already then
              let v := st.nextNode
              let st' := ({ st with
                nextNode := v + 1,
                witnessed := st.witnessed.insert (u, 0, p, ind) }).addRaw (.rel p u v) |>.addRaw (.eqInd v ind)
              let (r, bud') := search rules st' (fuel - 1) maxNodes bud
              bud := bud'
              if let some pf := r then
                return (some (wrapPruned steps (.hasValIntro a p ind u pf)), bud)
        | .someVal a p d =>
          if st.factSet.contains (.cls u a) && !st.witnessed.contains (u, 1, p, d) then
            let already := st.facts.any fun f => match f with
              | .rel q u' v => q == p && u' == u && st.factSet.contains (.cls v d)
              | _ => false
            if !already then
              let v := st.nextNode
              let st' := ({ st with
                nextNode := v + 1,
                witnessed := st.witnessed.insert (u, 1, p, d) }).addRaw (.rel p u v) |>.addRaw (.cls v d)
              let (r, bud') := search rules st' (fuel - 1) maxNodes bud
              bud := bud'
              if let some pf := r then
                return (some (wrapPruned steps (.someValIntro a p d u pf)), bud)
        | .minCard a p n =>
          if n > 0 && st.factSet.contains (.cls u a) && !st.witnessed.contains (u, 2, p, 0) then
            let already := st.facts.any fun f => match f with
              | .rel q u' _ => q == p && u' == u
              | _ => false
            if !already then
              let v := st.nextNode
              let st' := ({ st with
                nextNode := v + 1,
                witnessed := st.witnessed.insert (u, 2, p, 0) }).addRaw (.rel p u v)
              let (r, bud') := search rules st' (fuel - 1) maxNodes bud
              bud := bud'
              if let some pf := r then
                return (some (wrapPruned steps (.minCardIntro a p n u pf)), bud)
        | _ => pure ()

  -- 4. Sub-proof reverse rules: `allValRevIntro`
  if st.nextNode < maxNodes then
    for u in [0:st.nextNode] do
      for r in rules do
        if let .allValRev a p d := r then
          if !st.factSet.contains (.cls u a) && !st.allValRevTried.contains (u, a, p, d) then
            let v := st.nextNode
            let stSub := ({ st with
              nextNode := v + 1,
              allValRevTried := st.allValRevTried.insert (u, a, p, d) }).addRaw (.rel p u v) |>.addRaw (.negCls v d)
            let (r, bud') := search rules stSub (fuel - 1) maxNodes bud
            bud := bud'
            if let some subPf := r then
              let stCont := ({ st with
                allValRevTried := st.allValRevTried.insert (u, a, p, d) }).addRaw (.cls u a)
              let (r, bud') := search rules stCont (fuel - 1) maxNodes bud
              bud := bud'
              if let some restPf := r then
                return (some (wrapPruned steps (.allValRevIntro a p d u subPf restPf)), bud)

  -- 5. `minCardRev` via pairwise-incompatible witnesses (`neqIntro`)
  for u in [0:st.nextNode] do
    for r in rules do
      if let .minCardRev a p n := r then
        if n ≥ 2 && !st.factSet.contains (.cls u a) then
          let succs : Array Nat := Id.run do
            let mut acc : Array Nat := #[]
            for f in st.facts do
              if let .rel q u' v := f then
                if q == p && u' == u && !acc.contains v then
                  acc := acc.push v
            return acc
          if succs.size ≥ n then
            -- Greedily build a clique of pairwise-distinct successors
            let mut clique : Array Nat := #[]
            let mut neqProofs : Array (Nat × Nat × Proof) := #[]
            let mut stCur := st
            for v in succs do
              if clique.size ≥ n then break
              let mut allDistinct := true
              let mut newNeqs : Array (Nat × Nat × Proof) := #[]
              for w in clique do
                if stCur.factSet.contains (.neq v w) || stCur.factSet.contains (.neq w v) then
                  continue
                let key := if v < w then (v, w) else (w, v)
                if stCur.neqTried.contains key then
                  allDistinct := false; break
                let stEq := ({ stCur with neqTried := stCur.neqTried.insert key }).addRaw (.eq v w)
                let (r, bud') := search rules stEq (fuel - 1) maxNodes bud
                bud := bud'
                match r with
                | some eqPf => newNeqs := newNeqs.push (v, w, eqPf)
                | none => allDistinct := false; break
              if allDistinct then
                clique := clique.push v
                for (x, y, pf) in newNeqs do
                  neqProofs := neqProofs.push (x, y, pf)
                  stCur := stCur.addRaw (.neq x y)
            if clique.size ≥ n then
              let vs := (clique.extract 0 n).toList
              let stCont := stCur.addRaw (.cls u a)
              let (r, bud') := search rules stCont (fuel - 1) maxNodes bud
              bud := bud'
              if let some restPf := r then
                let mut pf := Proof.step (.minCardRevWitnesses a p n u vs) restPf
                let mut idx := neqProofs.size
                while idx > 0 do
                  idx := idx - 1
                  let (x, y, subPf) := neqProofs[idx]!
                  pf := .neqIntro x y subPf pf
                return (some (wrapPruned steps pf), bud)

  -- 6. Classical LEM branching on `.comp a b` (lowest priority)
  for rIdx in [0:rules.length] do
    if let .comp a b := rules[rIdx]! then
      for u in [0:st.nextNode] do
        if !st.factSet.contains (.cls u a) && !st.factSet.contains (.cls u b) &&
            !st.branched.contains (u, rIdx) then
          let stBase := { st with branched := st.branched.insert (u, rIdx) }
          let (r, bud') := search rules (stBase.addRaw (.cls u a)) (fuel - 1) maxNodes bud
          bud := bud'
          if let some pfA := r then
            let (r, bud') := search rules (stBase.addRaw (.cls u b)) (fuel - 1) maxNodes bud
            bud := bud'
            if let some pfB := r then
              return (some (wrapPruned steps (.compBranch a b u pfA pfB)), bud)

  return (none, bud)

/-- Collect individuals mentioned in `rules`. -/
def collectInds (rules : List Rule) : Array Nat := Id.run do
  let mut seen : Std.HashSet Nat := {}
  let mut out : Array Nat := #[]
  let push (i : Nat) (seen : Std.HashSet Nat) (out : Array Nat) :=
    if seen.contains i then (seen, out) else (seen.insert i, out.push i)
  for r in rules do
    match r with
    | .isA i _ | .notA i _ | .attr _ i _ | .hasVal _ _ i | .hasValRev _ _ i =>
      let (s, o) := push i seen out; seen := s; out := o
    | .edge _ i j | .diffInd i j =>
      let (s, o) := push i seen out; let (s, o) := push j s o; seen := s; out := o
    | .oneOf _ is =>
      for i in is do let (s, o) := push i seen out; seen := s; out := o
    | _ => pure ()
  return out

/-- Try to prove global inconsistency of `rules` starting from `(nextNode, facts)`. -/
def proveInconsFrom (rules : List Rule) (st0 : TState) (fuel : Nat) (maxNodes : Nat) (budget : Nat) :
    Option Proof := Id.run do
  let mut bud := budget
  if let some pf := findUnitClash rules then
    return some pf
  -- Try each individual
  for ind in collectInds rules do
    let v := st0.nextNode
    let stInd := ({ st0 with nextNode := v + 1 }).addRaw (.eqInd v ind)
    let (r, bud') := search rules stInd fuel maxNodes bud
    bud := bud'
    if let some pf := r then
      return some (.indIntro ind pf)
  -- Try each overlap rule
  for r in rules do
    if let .overlap a b := r then
      let v := st0.nextNode
      let stOv := ({ st0 with nextNode := v + 1 }).addRaw (.cls v a) |>.addRaw (.cls v b)
      let (r, bud') := search rules stOv fuel maxNodes bud
      bud := bud'
      if let some pf := r then
        return some (.overlapIntro a b pf)
  return none

end Prover

/-- Search calls one `prove` may spend (each saturates a tableau state). A search
that runs out finds no certificate: the claim is left to the judge or undecided. -/
def proveBudget : Nat := 400

/-- Unverified prover: searches for a `Proof` certificate for `Entails rules c`
and validates it with `checkProof` before returning. -/
def prove (rules : List Rule) (c : Claim) (fuel : Nat := 24) (maxNodes : Nat := 24)
    (budget : Nat := proveBudget) : Option Proof := Id.run do
  -- 1. Check global unit clash first (O(1) proof!)
  if let some pf := Prover.findUnitClash rules then
    if checkProof rules c pf then return some pf
  -- 2. Claim-specific tableau search
  let (nextNode, initFacts) := initClaimState c
  let mut st0 : Prover.TState := { nextNode := nextNode }
  for f in initFacts do st0 := st0.addRaw f
  if c != .incons then
    if let some pf := (Prover.search rules st0 fuel maxNodes budget).1 then
      if checkProof rules c pf then return some pf
  -- 3. Global inconsistency fallback (for `.incons` or ex falso quodlibet)
  if let some pf := Prover.proveInconsFrom rules st0 fuel maxNodes budget then
    if checkProof rules c pf then return some pf
  return none

end MetaOntology
