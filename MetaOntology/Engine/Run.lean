import MetaOntology.Engine.Text
import MetaOntology.Logic.MatchRule
import MetaOntology.Logic.DataRule

/-!
# One run: candidates, choice, statuses

The order is fixed: decisions a person made, then mappings both ontologies
declare, then mappings with data evidence (these are the trusted ones), then
mappings one side declares, then AI proposals and same-name candidates by
confidence. A refuted candidate is dropped (a conflict when it was declared or
decided); a trusted candidate that only adds a new rule is weakened to the
strongest relation that adds none. Untrusted 'same' candidates are taken
provisionally; then the fewest of them are weakened so the merge adds no rule
among one ontology's terms (`minimalWeakening`), not whichever came later.
-/

namespace MetaOntology

inductive Status where
  | matched | difference | conflict | unconfirmed | discarded
  deriving BEq, Inhabited, Repr

def Status.name : Status → String
  | .matched => "match" | .difference => "difference" | .conflict => "conflict"
  | .unconfirmed => "unconfirmed" | .discarded => "discarded"

/-- A candidate mapping with all its evidence. -/
structure Cand where
  src : Nat
  dst : Nat
  rel : Rel
  relPrio : Nat := 0
  sources : Array String := #[]
  declaredBy : Array String := #[]
  human : Bool := false
  viaIri : Bool := false
  /-- the term whose `iri` names the other one -/
  iriFrom : Option Nat := none
  /-- an `iri` nobody marked as written by the user -/
  iriName : Bool := false
  conf : Nat := 0
  data : DataEv := {}
  dataRel : Option Rel := none
  directBoth : Nat := 0
  authority : Option Authority := none
  /-- a name or label two classes of one ontology share: not evidence for either -/
  sharedName : Bool := false
  /-- an AI proposed 'same' (`DataRule`) -/
  aiSame : Bool := false
  deriving Inhabited

structure Decision where
  cand : Cand
  status : Status := .unconfirmed
  rel : Option Rel := none
  residual : Bool := false
  reason : String := ""
  findings : Array Finding := #[]
  power : Option (Nat × Nat) := none
  /-- wrong substitutes the cases catch -/
  powerData : Nat := 0
  /-- wrong substitutes the cases do not catch and the rules do -/
  powerStructure : Nat := 0
  /-- caught of tried among the parents, children and siblings of the target -/
  powerNear : Nat × Nat := (0, 0)
  /-- of those, caught by the cases -/
  powerNearData : Nat := 0
  /-- a class every check accepts in place of one side of a 'same' mapping with
  cases: the mapping is not identified (`indistinguishable`); `true` when it
  stands in for the target, `false` for the source -/
  rival : Option (Nat × Bool) := none
  /-- the first class with the same cases that passes the checks, whatever the
  definitions say (reported only, `bench/realdata/match-rules.md`) -/
  sameCases : Option (Nat × Bool) := none
  /-- every thing both classes share is in its class only by an AI's typing on
  at least one side (`MatchRule`) -/
  casesAi : Bool := false
  /-- neighbours (parents, children, siblings) the cases refute in each side's
  place, of those tried: source side, then target side; only for AI-typed cases -/
  nbSrc : Nat × Nat := (0, 0)
  nbDst : Nat × Nat := (0, 0)
  /-- the part of `MatchRule.check` an AI-typed mapping fails (`cases_not_independent`) -/
  indep : Option MatchRule.Fail := none
  /-- what rule S of `DataRule` reads about an AI 'same' proposal -/
  dataIn : DataRule.Input := {}
  /-- what the decision made of it when the report says `ai_cases_disagree`: the
  relation the AI-typed cases suggest, `none` for a discard -/
  aiSuggest : Option (Option Rel) := none
  twin : Option Nat := none
  trusted : Bool := false
  hash : String := ""
  basis : Array String := #[]
  deriving Inhabited

/-- What the power checks of one accepted mapping found (`analyze`). -/
structure PowerOut where
  caught : Nat := 0
  tried : Nat := 0
  byData : Nat := 0
  byStructure : Nat := 0
  nearCaught : Nat := 0
  nearTried : Nat := 0
  nearData : Nat := 0
  rival : Option (Nat × Bool) := none
  sameCases : Option (Nat × Bool) := none
  /-- a class with the same cases passes the checks on the source's, the target's side -/
  sameSrc : Bool := false
  sameDst : Bool := false
  casesAi : Bool := false
  nbSrc : Nat × Nat := (0, 0)
  nbDst : Nat × Nat := (0, 0)
  deriving Inhabited

structure ConnStats where
  concepts : Nat := 0
  connected : Nat := 0
  viaSame : Nat := 0
  viaBroader : Nat := 0
  perOnto : Array (String × Nat × Nat) := #[]
  components : Array (Array String) := #[]
  deriving Inhabited

structure Analysis where
  ctx : Ctx
  decisions : Array Decision := #[]
  issues : Array Finding := #[]
  spellings : Array (String × String × String) := #[]
  external : Array (String × String × String) := #[]
  conn : ConnStats := {}
  lost : Array (String × Array String) := #[]
  kb : KB := {}
  /-- new rules among one ontology's terms that the accepted mappings still make -/
  newRulesAfter : Nat := 0
  deriving Inhabited

def Ctx.ontoOfTerm (c : Ctx) (i : Nat) : String := (c.term i).onto

def Cand.declaredBoth (c : Ctx) (k : Cand) : Bool :=
  k.declaredBy.contains (c.ontoOfTerm k.src) && k.declaredBy.contains (c.ontoOfTerm k.dst)

def Cand.trusted (c : Ctx) (k : Cand) : Bool :=
  k.human || k.declaredBoth c || k.dataRel.isSome

def relPriority (by_ : String) : Nat :=
  match by_ with
  | "human" => 6 | "declared" => 5 | "data" => 4 | "ai" => 3 | "layer" => 3
  | "name" => 1 | "label" => 1 | "iri-name" => 1 | "synonym" => 1 | _ => 2

/-- Fold a new piece of evidence into the candidate table. -/
def addCand (m : Std.HashMap (Nat × Nat) Cand) (x y : Nat) (rel : Rel) (by_ : String)
    (f : Cand → Cand := id) : Std.HashMap (Nat × Nat) Cand :=
  let key := if x ≤ y then (x, y) else (y, x)
  let pr := relPriority by_
  match m.get? key with
  | some c =>
    let rel' := if c.src == x then rel else rel.flip
    let c := if pr > c.relPrio then { c with rel := rel', relPrio := pr } else c
    let c := if c.sources.contains by_ then c else { c with sources := c.sources.push by_ }
    let c := if by_ == "ai" && rel == .same then { c with aiSame := true } else c
    m.insert key (f c)
  | none => m.insert key (f { src := x, dst := y, rel := rel, relPrio := pr, sources := #[by_],
                              aiSame := by_ == "ai" && rel == .same })

/-- What `synonymCands` made and left out, for the log and the bench. -/
structure SynonymStats where
  made : Nat := 0
  ambiguousKeys : Nat := 0
  labelFirst : Nat := 0
  notOneToOne : Nat := 0

/-- Candidates through related synonyms (`Sig.synonymKeys`): a synonym key of one
class equal to a name, label or synonym key of a class of another ontology.
Weaker than a name, so narrower than the name candidates:
(a) names first: a class that already has a candidate in the other ontology
    (by name, label, IRI or declaration) gets none through synonyms;
(b) a key two classes of one ontology share (as name, label or synonym) names
    neither of them;
(c) one to one: a class with synonym candidates to two classes of one ontology
    keeps neither.
Pairs two names or labels already join are not synonym pairs. Each candidate
comes `from` `synonym`, with a confidence below the name candidates' 600. -/
def synonymCands (sig : Sig) (ontos : Array Onto) (cands : Std.HashMap (Nat × Nat) Cand)
    (byName : Std.HashMap String (Array Nat)) : Std.HashMap (Nat × Nat) Cand × SynonymStats := Id.run do
  let mut bySyn : Std.HashMap String (Array Nat) := {}
  for o in ontos do
    if o.isLayer then continue
    for i in o.terms do
      if (sig.term i).kind.isClass then
        for k in sig.synonymKeys.getD i #[] do bySyn := pushMap bySyn k i
  if bySyn.isEmpty then return (cands, {})
  let onto (i : Nat) : String := (sig.term i).onto
  -- (class, other ontology) pairs that already have a candidate
  let mut named : Std.HashSet (Nat × String) := {}
  for ((a, b), _) in cands.toArray do
    named := (named.insert (a, onto b)).insert (b, onto a)
  let mut st : SynonymStats := {}
  let mut pairs : Std.HashSet (Nat × Nat) := {}
  for (key, syn) in bySyn.toArray.qsort (fun a b => a.1 < b.1) do
    let nm := byName.getD key #[]
    let ids := (nm ++ syn).foldl (fun (acc : Array Nat) i => if acc.contains i then acc else acc.push i) #[]
    let mut perOnto : Std.HashMap String Nat := {}
    for i in ids do perOnto := perOnto.insert (onto i) (perOnto.getD (onto i) 0 + 1)
    if perOnto.size < 2 then continue
    if perOnto.fold (fun acc _ n => acc || n > 1) false then
      st := { st with ambiguousKeys := st.ambiguousKeys + 1 }
      continue
    for i in [0:ids.size] do
      for j in [i+1:ids.size] do
        let (a, b) := (ids[i]!, ids[j]!)
        -- two names or labels: a name pair, made before
        if nm.contains a && nm.contains b then continue
        let key := if a ≤ b then (a, b) else (b, a)
        if cands.contains key then continue
        if named.contains (a, onto b) || named.contains (b, onto a) then
          st := { st with labelFirst := st.labelFirst + 1 }
          continue
        pairs := pairs.insert key
  -- (c) one to one
  let mut deg : Std.HashMap (Nat × String) Nat := {}
  for (a, b) in pairs.toArray do
    deg := deg.insert (a, onto b) (deg.getD (a, onto b) 0 + 1)
    deg := deg.insert (b, onto a) (deg.getD (b, onto a) 0 + 1)
  let mut out := cands
  for (a, b) in pairs.toArray.qsort (fun x y => x.1 < y.1 || (x.1 == y.1 && x.2 < y.2)) do
    if deg.getD (a, onto b) 0 > 1 || deg.getD (b, onto a) 0 > 1 then
      st := { st with notOneToOne := st.notOneToOne + 1 }
      continue
    out := addCand out a b .same "synonym" fun k => { k with conf := max k.conf 500 }
    st := { st with made := st.made + 1 }
  return (out, st)

/-- Direct parents of a class in a KB (sub rules only). -/
def KB.parents (kb : KB) (c : Nat) : Array Nat :=
  ((kb.adj.getD (3 * c) #[]).filterMap fun (b, _) => if b % 3 == 0 && b / 3 != c then some (b / 3) else none)

def KB.children (kb : KB) (c : Nat) : Array Nat :=
  ((kb.radj.getD (3 * c) #[]).filterMap fun (b, _) => if b % 3 == 0 && b / 3 != c then some (b / 3) else none)

/-- Swap two terms everywhere. -/
def swapId (a b : Nat) (i : Nat) : Nat := if i == a then b else if i == b then a else i

def renameRule (f : Nat → Nat) : Rule → Rule
  | .sub a b => .sub (f a) (f b)
  | .disj a b => .disj (f a) (f b)
  | .subProp p q => .subProp (f p) (f q)
  | .dom p a => .dom (f p) (f a)
  | .rng p a => .rng (f p) (f a)
  | .domAny p as => .domAny (f p) (as.map f)
  | .rngAny p as => .rngAny (f p) (as.map f)
  | .minCard a p n => .minCard (f a) (f p) n
  | .maxCard a p n => .maxCard (f a) (f p) n
  | .enum p vals => .enum (f p) vals
  | .key a p => .key (f a) (f p)
  | .irrefl p => .irrefl (f p)
  | .defn a b p v => .defn (f a) (f b) (f p) v
  | .unit p u => .unit (f p) u
  | .sameUnit p q => .sameUnit (f p) (f q)
  | .overlap a b => .overlap (f a) (f b)
  | .isA i a => .isA i (f a)
  | .notA i a => .notA i (f a)
  | .edge p i j => .edge (f p) i j
  | .attr p i v => .attr (f p) i v
  | .someVal a p d => .someVal (f a) (f p) (f d)
  | .allVal a p d => .allVal (f a) (f p) (f d)
  | .inter a bs => .inter (f a) (bs.map f)
  | .hasVal a p i => .hasVal (f a) (f p) i
  | .hasLit a p v => .hasLit (f a) (f p) v
  | .union a bs => .union (f a) (bs.map f)
  | .comp a b => .comp (f a) (f b)
  | .inv p q => .inv (f p) (f q)
  | .trans p => .trans (f p)
  | .symm p => .symm (f p)
  | .someValRev a p d => .someValRev (f a) (f p) (f d)
  | .allValRev a p d => .allValRev (f a) (f p) (f d)
  | .hasValRev a p i => .hasValRev (f a) (f p) i
  | .hasLitRev a p v => .hasLitRev (f a) (f p) v
  | .minCardRev a p n => .minCardRev (f a) (f p) n
  | .func p => .func (f p)
  | .maxCardRev a p n => .maxCardRev (f a) (f p) n
  | .oneOf a is => .oneOf (f a) is
  | .diffInd i j => .diffInd i j
  | .chain p q r => .chain (f p) (f q) (f r)
  | .disjProp p q => .disjProp (f p) (f q)
  | .self a p => .self (f a) (f p)
  | .selfRev a p => .selfRev (f a) (f p)
  | .refl p => .refl (f p)

def ruleTerms : Rule → List Nat := Rule.terms

/-- Is swapping `a` and `b` (with properties paired as needed) a symmetry of
these rules? Returns the swap when it keeps every rule. -/
def normRule : Rule → Rule
  | .disj a b => .disj (min a b) (max a b)
  | .overlap a b => .overlap (min a b) (max a b)
  | .sameUnit a b => .sameUnit (min a b) (max a b)
  | .comp a b => .comp (min a b) (max a b)
  | .inv a b => .inv (min a b) (max a b)
  | .diffInd i j => .diffInd (min i j) (max i j)
  | .disjProp p q => .disjProp (min p q) (max p q)
  | r => r

def findSymmetry (rules0 : Array Rule) (a b : Nat) : Option (List (Nat × Nat)) := Id.run do
  let rules := rules0.map normRule
  let set : Std.HashSet Rule := rules.foldl (·.insert ·) {}
  let mut pairs : List (Nat × Nat) := [(a, b)]
  for _ in [0:8] do
    let f : Nat → Nat := fun i => pairs.foldl (fun acc (x, y) => if acc != i then acc else swapId x y i) i
    let bad := rules.filter fun r => !set.contains (normRule (renameRule f r))
    if bad.isEmpty then return some pairs
    -- try to pair one more property: a rule that fails because of a fixed property
    let mut extended := false
    for r in bad do
      if extended then break
      for p in ruleTerms r do
        if extended then break
        if f p != p then continue
        if pairs.any (fun (x, y) => x == p || y == p) then continue
        -- candidate partners: terms q such that renaming p to q makes the rule exist
        for r2 in rules do
          if extended then break
          for q in ruleTerms r2 do
            if q == p || pairs.any (fun (x, y) => x == q || y == q) then continue
            let g : Nat → Nat := fun i => if i == p then q else if i == q then p else f i
            if set.contains (normRule (renameRule g r)) then
              pairs := pairs ++ [(p, q)]
              extended := true
              break
    if !extended then return none
  return none

/-- Build the context: per-ontology rules, data, contradictions. -/
def buildCtx (ws0 : Workspace) : Ctx × Array Finding := Id.run do
  let mut ws := ws0
  -- decisions about cases become facts of the ontology of their class
  let mut ontos := ws.ontos
  let mut sig := ws.sig
  for hc in ws.humanCases do
    let (g, ii) := sig.indId s!"key:{hc.key}"
    sig := g
    let r : Rule := if hc.negated then .notA ii hc.cls else .isA ii hc.cls
    ontos := ontos.map fun o => if o.name == hc.onto then { o with rules := o.rules.push ⟨r, "decisions"⟩ } else o
  ws := { ws with ontos := ontos, sig := sig }
  let mut c : Ctx := { ws := ws }
  let mut data : Data := {}
  for o in ws.ontos do
    c := { c with alone := c.alone.insert o.name (KB.ofRules o.rules) }
    let cls := o.terms.filter fun i => (ws.sig.term i).kind.isClass
    c := { c with classesOf := c.classesOf.insert o.name (cls.foldl (·.insert ·) {}) }
    for i in o.terms do c := { c with ontoOf := c.ontoOf.insert i o.name }
    for k in o.cases do
      data := { data with direct := pushMap data.direct k.cls k.key,
                          factDirect := if k.byAi then data.factDirect else pushMap data.factDirect k.cls k.key,
                          anyAi := data.anyAi || k.byAi,
                          keySpace := data.keySpace.insert o.name ((data.keySpace.getD o.name {}).insert k.key) }
      if !k.byAi then
        data := { data with factKeySpace := data.factKeySpace.insert o.name ((data.factKeySpace.getD o.name {}).insert k.key) }
  for hc in ws.humanCases do
    if hc.negated then
      data := { data with negDirect := pushMap data.negDirect hc.cls hc.key,
                          factNegDirect := if hc.human then pushMap data.factNegDirect hc.cls hc.key else data.factNegDirect }
    else data := { data with direct := pushMap data.direct hc.cls hc.key,
                             factDirect := if hc.human then pushMap data.factDirect hc.cls hc.key else data.factDirect,
                             anyAi := data.anyAi || !hc.human }
    data := { data with keySpace := data.keySpace.insert hc.onto ((data.keySpace.getD hc.onto {}).insert hc.key) }
    if hc.human then
      data := { data with factKeySpace := data.factKeySpace.insert hc.onto ((data.factKeySpace.getD hc.onto {}).insert hc.key) }
  c := { c with data := data }
  for o in ws.ontos do
    c := { c with propsOf := c.propsOf.insert o.name ((o.terms.filter fun i => (ws.sig.term i).kind.isProp).qsort (· < ·)) }
  -- ontologies that contradict themselves, and classes empty on their own
  let mut issues : Array Finding := #[]
  for o in ws.ontos do
    let kb := c.alone.getD o.name {}
    if let some rs := kb.incons then
      c := { c with broken := c.broken.insert o.name }
      issues := issues.push { kind := .selfContra, onto := o.name, claim := .incons, support := rs,
                              rules := rs.map (kb.rules[·]!),
                              wider := Thunk.mk fun _ => (kb.widerSupport .incons).filterMap (kb.rules[·]?) }
    else
      let mut n := 0
      let cls := (c.classesOf.getD o.name {}).toArray.qsort (· < ·)
      let closed := parMap cls fun cl => kb.closeAndClash (hyp [3 * cl])
      for i in [0:cls.size] do
        let cl := cls[i]!
        let (S, clash?) := closed[i]!
        c := { c with aloneClose := c.aloneClose.insert cl S,
                      aloneUnsat := c.aloneUnsat.insert cl clash?.isSome }
        if let some rs := clash? then
          n := n + 1
          if n ≤ 50 then
            issues := issues.push { kind := .unsatAlone, onto := o.name, claim := .empty cl, support := rs,
                                    rules := rs.map (kb.rules[·]!),
                                    wider := Thunk.mk fun _ => (kb.widerSupport (.empty cl)).filterMap (kb.rules[·]?) }
      let props := c.propsOf.getD o.name #[]
      let infos := parMap props kb.propInfo
      c := { c with aloneProp := (props.zip infos).foldl (fun m (p, i) => m.insert p i) c.aloneProp }
      let own := c.classesOf.getD o.name {}
      let closeOf (d : Nat) : Option Atoms := if own.contains d then c.aloneClose.get? d else none
      let plain := (props.zip infos).filter fun (_, i) => kb.plainEnds i closeOf
      c := { c with plainProp := plain.foldl (fun s (p, _) => s.insert p) c.plainProp }
  return (c, issues)

/-- Fill the rules of a finding made in `kb` (the merged rules plus the mapping). -/
def resolveFinding (kb : KB) (extra : Array RuleRec) (f : Finding) : Finding :=
  let all := kb.rules ++ extra
  { f with rules := f.support.filterMap (all[·]?),
           wider := Thunk.mk fun _ => (kb.widerSupport f.claim).filterMap (kb.rules[·]?) ++ extra }

/-- The merge rebuilt from the ontologies' rules and the rules of the accepted
mappings, in decision order; `owner[i]` is the decision whose mapping added rule `i`. -/
def rebuildMerge (baseOntos : KB) (n : Nat) (ruleOf : Std.HashMap Nat (Array RuleRec)) :
    KB × Array (Option Nat) := Id.run do
  let mut kb := baseOntos
  let mut owner : Array (Option Nat) := Array.replicate baseOntos.rules.size none
  for i in [0:n] do
    if let some rs := ruleOf.get? i then
      kb := rs.foldl KB.add kb
      owner := owner ++ Array.replicate rs.size (some i)
  return (kb.refresh, owner)

/-- Atoms of `kb` at or below the terms of the accepted mappings. -/
def mappedAtoms (c : Ctx) (kb : KB) (decisions : Array Decision) : Array Nat := Id.run do
  let mut seeds : Array Nat := #[]
  for d in decisions do
    if d.rel.isNone then continue
    let x := d.cand.src
    let y := d.cand.dst
    seeds := seeds ++ (if c.isProp x || c.isProp y then #[3 * x + 1, 3 * x + 2, 3 * y + 1, 3 * y + 2] else #[3 * x, 3 * y])
  return kb.belowOrdered seeds

/-- Classes of `kb` at or below the terms of the accepted mappings, in id order. -/
def mappedClasses (c : Ctx) (kb : KB) (decisions : Array Decision) : Array Nat :=
  let cls := (mappedAtoms c kb decisions).filterMap fun a => if a % 3 == 0 then some (a / 3) else none
  (cls.qsort (· < ·)).foldl (fun acc t => if acc.back? == some t then acc else acc.push t) #[]

/-- What the accepted mappings do to the properties they touch: the relations and
attributes that can have no pair any more, and the new rules about the others, each
list in id order and at most `perProp` new rules a property. -/
def propFindings (c : Ctx) (kb : KB) (decisions : Array Decision) (perProp : Nat) :
    Array Finding × Array Finding :=
  let atoms := mappedAtoms c kb decisions
  let props := c.ownProps kb atoms
  let found := searchProps c kb props perProp (par := true)
  let dead := (props.zip found).filterMap fun (p, cl, _) => cl.map fun rs =>
    ({ kind := .unusable, onto := (c.term p).onto, claim := .prop (.unusable p), support := rs } : Finding)
  (dead, found.flatMap (·.2))

/-- New rules among one ontology's terms that the accepted mappings make together. -/
def newRulesOfMerge (c : Ctx) (kb : KB) (decisions : Array Decision) (perClass : Nat)
    (memo : DisjMemo := {}) : Array Finding :=
  (findNewRulesM c kb (mappedClasses c kb decisions) 1000000 perClass (memo0 := memo) (par := true)).1
    ++ (propFindings c kb decisions perClass).2

/-- What the accepted mappings break together: classes that become empty, a
contradiction among the individuals below them, relations and attributes that can
have no pair any more, and new rules. -/
def conflictsOfMerge (c : Ctx) (kb : KB) (decisions : Array Decision) (perClass : Nat)
    (memo : DisjMemo := {}) : IO (Array Finding × DisjMemo) := do
  let t0 ← IO.monoMsNow
  let affected := mappedClasses c kb decisions
  let mut out : Array Finding := #[]
  let mut closeMap : Std.HashMap Nat Atoms := {}
  let mut unsatMap : Std.HashMap Nat Bool := {}
  let closed := if c.par then parSlices affected c.tasks (fun part =>
      let k := c.own kb
      part.map fun cl => k.closeAndClash (hyp [3 * cl]))
    else affected.map fun cl => kb.closeAndClash (hyp [3 * cl])
  for i in [0:affected.size] do
    let cl := affected[i]!
    let (S, clash?) := closed[i]!
    closeMap := closeMap.insert cl S
    unsatMap := unsatMap.insert cl clash?.isSome
    if let some rs := clash? then
      if !c.aloneIsUnsat cl then
        out := out.push { kind := .unsat, onto := (c.term cl).onto, claim := .empty cl, support := rs }
  let t1 ← logTime "merge closures" t0 s!"{affected.size} classes"
  let below := kb.below (affected.map (3 * ·))
  let inds := kb.individuals.filter fun i => (kb.indSeeds.getD i #[]).any fun (a, _) => below.contains a
  if !inds.isEmpty then
    if let some rs := (if c.par then kb.inconsPar c.tasks (some inds) (copy := c.copies) else kb.incons (some inds)) then
      out := out.push { kind := .incons, onto := "", claim := .incons, support := rs }
  let t2 ← logTime "merge individuals" t1 s!"{inds.size} individuals"
  let (fs, memo) := findNewRulesM c kb affected 1000000 perClass closeMap unsatMap memo (par := true)
  let t3 ← logTime "merge new rules" t2 s!"{fs.size} new rules"
  let (dead, ps) := propFindings c kb decisions perClass
  let _ ← logTime "merge property rules" t3 s!"{dead.size} unusable properties, {ps.size} new property rules"
  return (out ++ fs ++ dead ++ ps, memo)

/-- The next weaker relation of a mapping that adds no new rule to `kb` (which
holds every other accepted mapping): `same` goes to the one clean direction,
to `overlaps` when both or neither are clean; a direction goes to `overlaps`;
`overlaps` to none. Two properties have no `overlaps` (`Ctx.statesRule`). The flag
marks a `same` whose two directions are clean while `overlaps` is not (left to a
person, as before). -/
def weakenOnce (c : Ctx) (kb : KB) (k : Cand) (cur : Rel) : Option Rel × Bool :=
  -- only whether a check rejects is read, so each stops at its first finding
  let ok (r : Rel) := c.statesRule k.src k.dst r && !(checkCandidate c kb k.src k.dst r (iriFrom := k.iriFrom) (maxNew := 1) (par := true) (rejectOnly := true)).rejected
  match cur with
  | .same =>
    -- both directions at once; `overlaps` only when they agree (7 of 167 on the
    -- 7 Conference ontologies together), so it is not checked ahead
    let tB := if c.par then Task.spawn fun _ => ok .broader else .pure (ok .broader)
    let okN := ok .narrower
    let okB := tB.get
    if okB && !okN then (some .broader, false)
    else if okN && !okB then (some .narrower, false)
    else if ok .overlaps then (some .overlaps, false)
    else (none, okB && okN)
  | .narrower | .broader => (if ok .overlaps then some .overlaps else none, false)
  | _ => (none, false)

/-- Does `f` follow from the more general new rule `g` through the ontology's own
subclasses (disj Conference Org from disj Event Org)? -/
def Ctx.moreGeneral (c : Ctx) (f g : Finding) : Bool :=
  let above (x y : Nat) : Bool := x == y || (c.aloneCloseOf x).contains (3 * y)
  f.onto == g.onto && f.claim != g.claim &&
    match f.claim, g.claim with
    | .disj a b, .disj a' b' => (above a a' && above b b') || (above a b' && above b a')
    | .sub a b, .sub a' b' => above a a' && above b' b
    | .empty a, .empty a' => above a a'
    | _, _ => false

/-- The property findings of `sets` that the others do not give, `classes` being the
new rules about classes (each with the provisional mappings it rests on).

`f` is left out when its ontology alone, with rules found here that rest on no
mapping `f` does not rest on, already has `f`: every subject of `writes` is an agent,
from every subject of `writes` is a person. Setting aside a mapping of one of those
rules then settles `f` too, so nothing is lost. First the rules about classes are
tried, all that fit at once, then the rules about properties one at a time; of
findings that give each other, the last is kept. -/
def propRoots (c : Ctx) (classes sets : Array (Finding × Array Nat)) : Array (Finding × Array Nat) := Id.run do
  let ruleOf (f : Finding) : PropRule := match f.claim with | .prop r => r | _ => default
  let fresh := c.ws.sig.terms.size
  let with_ (o : String) (gs : Array Finding) : KB :=
    (c.alone.getD o {}).addAll (gs.flatMap fun g => (g.claim.asRules fresh).map fun r => ⟨r, ""⟩)
  -- which of `fs` the rules `kb` give
  let given (kb : KB) (fs : Array Nat) : Array Nat := Id.run do
    let mut infos : Std.HashMap Nat PropInfo := {}
    let mut out := #[]
    for j in fs do
      let r := ruleOf sets[j]!.1
      let info ← match infos.get? r.prop with
        | some i => pure i
        | none =>
          let i := kb.propInfo r.prop
          infos := infos.insert r.prop i
          pure i
      if (kb.propJust info r).isSome then out := out.push j
    return out
  let mut gone : Std.HashSet Nat := {}
  let mut groups : Std.HashMap (String × Array Nat) (Array Nat) := {}
  for i in [0:sets.size] do groups := pushMap groups (sets[i]!.1.onto, sets[i]!.2) i
  for ((o, ms), fs) in groups.toArray do
    let gs := classes.filter fun (g, gms) => g.onto == o && gms.all ms.contains
    if gs.isEmpty then continue
    for j in given (with_ o (gs.map (·.1))) fs do gone := gone.insert j
  for i in [0:sets.size] do
    let (g, gms) := sets[i]!
    if gone.contains i then continue
    let fs := (Array.range sets.size).filter fun j =>
      j != i && !gone.contains j && sets[j]!.1.onto == g.onto && gms.all sets[j]!.2.contains
    if fs.isEmpty then continue
    for j in given (with_ g.onto #[g]) fs do gone := gone.insert j
  return (Array.range sets.size).filterMap fun i => if gone.contains i then none else some sets[i]!

/-- The entries of `sets` whose finding no other finding is more general than
(`Ctx.moreGeneral`, for rules about a property `propRoots`), in order, the rules
about classes first. A more general finding names a class at or above
the first class of the finding (either class, for disjointness), so findings are
indexed by the classes their claim names and each is compared only with the
findings filed under its first class or one of that class's ancestors. -/
def generalRoots (c : Ctx) (sets0 : Array (Finding × Array Nat)) : Array (Finding × Array Nat) := Id.run do
  let isProp (f : Finding) : Bool := match f.claim with | .prop _ => true | _ => false
  let sets := sets0.filter fun (f, _) => !isProp f
  let mut byCls : Std.HashMap Nat (Array Nat) := {}
  for i in [0:sets.size] do
    match sets[i]!.1.claim with
    | .sub a _ => byCls := pushMap byCls a i
    | .empty a => byCls := pushMap byCls a i
    | .disj a b =>
      byCls := pushMap byCls a i
      if b != a then byCls := pushMap byCls b i
    | .incons | .prop _ => pure ()
  let lead (f : Finding) : Option Nat := match f.claim with
    | .sub a _ => some a | .disj a _ => some a | .empty a => some a
    | .incons | .prop _ => none
  let roots := sets.filter fun (f, _) =>
    match lead f with
    | none => true
    | some a =>
      let ups := #[a] ++ (c.aloneCloseOf a).toArray.filterMap fun (x, _) =>
        if x % 3 == 0 && x / 3 != a then some (x / 3) else none
      !(ups.any fun u => (byCls.getD u #[]).any fun j => c.moreGeneral f sets[j]!.1)
  return roots ++ propRoots c sets (sets0.filter fun (f, _) => isProp f)

/-- What a baseline run hands to the next run: only what an unchanged folder hands on
again, so two runs of an unchanged folder have equal inputs and equal verdicts.
`known`: every mapping row of the baseline report (`source|target`, any status);
`same`: the rows the baseline left 'same'. A mapping the baseline weakened is
known, not held, so it never outranks one the baseline kept 'same' (MOL-161). -/
structure Prior where
  known : Std.HashSet String := {}
  same : Std.HashSet String := {}

/-- The prior of a baseline `report.json`. -/
def Prior.ofReport (j : Lean.Json) : Prior :=
  (jArr j "mappings").foldl (fun p m =>
    let k := s!"{(jStr m "source").getD ""}|{(jStr m "target").getD ""}"
    { known := p.known.insert k,
      -- an unconfirmed 'same' of `DataRule` was weakened or discarded in the decision
      same := if jStr m "relation" == some "same" && jStr m "reason" != some "ai_cases_disagree" then p.same.insert k else p.same }) {}

/-- The prior as key text, for the key of a whole run. -/
def Prior.keyLines (p : Prior) : Array String :=
  (p.known.toArray.map fun k => if p.same.contains k then s!"{k}|same" else k).qsort (· < ·)

/-- Weaken the fewest provisional 'same' mappings (`pool`, decision indices) so
the merge adds no rule among one ontology's terms.

1. Each new rule, emptied class or contradiction of the merge names in its
   support the provisional mappings it rests on: its conflict set. A rule that
   follows from a more general one through the ontology's own subclasses is
   counted once, under the general one.
2. A greedy hitting set of the conflict sets is set aside: the mapping in the
   most sets first; ties go to the weaker evidence (`weakRank`, lower first: no
   person, declaration or shared cases, then a mapping of two properties before one
   of two classes, then lower confidence, then a fixed hash). The merge is checked again, until no conflict rests on a provisional
   mapping. A mapping the baseline left 'same' (`held`) is taken out of every
   conflict set that has another mapping in it: it is set aside only when no other
   choice is left, so a rerun of an unchanged folder weakens the same mappings.
3. Each mapping set aside is tried again as 'same', strongest evidence first:
   kept when it adds no rule (no mapping is weakened without need), refuted
   when it contradicts the mappings kept.
4. The rest drop to the strongest relation that adds no rule, in the same order.

Nothing depends on the order of the input. -/
def minimalWeakening (c : Ctx) (baseOntos : KB) (decisions0 : Array Decision)
    (ruleOf0 : Std.HashMap Nat (Array RuleRec)) (pool0 : Array Nat)
    (weakRank : Cand → Nat × Nat × Nat × String) (held : Cand → Bool := fun _ => false) :
    IO (Array Decision × Std.HashMap Nat (Array RuleRec)) := do
  let sig := c.ws.sig
  let mut decisions := decisions0
  let mut ruleOf := ruleOf0
  let mut kept : Std.HashSet Nat := pool0.foldl (·.insert ·) {}
  let n := decisions.size
  let weaker (m b : Nat) : Bool :=
    let (t1, k1, c1, h1) := weakRank decisions0[m]!.cand
    let (t2, k2, c2, h2) := weakRank decisions0[b]!.cand
    t1 < t2 || (t1 == t2 && (k1 < k2 || (k1 == k2 && (c1 < c2 || (c1 == c2 && h1 < h2)))))
  let mut aside : Array Nat := #[]
  let mut why : Std.HashMap Nat (Array Finding) := {}
  let mut round := 0
  let mut memo : DisjMemo := {}
  while round < pool0.size do
    round := round + 1
    let t0 ← IO.monoMsNow
    let (kb, owner) := rebuildMerge baseOntos n ruleOf
    let (found, memo') ← conflictsOfMerge c kb decisions 16 memo
    let _ ← logTime s!"minimal weakening round {round}" t0 s!"{kb.rules.size} rules, {found.size} conflicts, \
      {memo'.mergedChecks - memo.mergedChecks} pair checks in the merge"
    memo := memo'
    let mut sets : Array (Finding × Array Nat) := #[]
    for f in found do
      let ms := (f.support.filterMap fun ri => (owner[ri]?).join).filter kept.contains
      let ms := (ms.qsort (· < ·)).foldl (fun acc t => if acc.back? == some t then acc else acc.push t) #[]
      if !ms.isEmpty then sets := sets.push ({ f with rules := f.support.filterMap (kb.rules[·]?) }, ms)
    let roots := generalRoots c sets
    if !roots.isEmpty then sets := roots
    -- a mapping the baseline left 'same' stays while another mapping of the set can go
    sets := sets.map fun (f, ms) =>
      let free := ms.filter fun m => !held decisions0[m]!.cand
      (f, if free.isEmpty then ms else free)
    if sets.isEmpty then break
    -- greedy hitting set of this round's conflict sets
    let mut left := sets.map (·.2)
    let mut picked : Array Nat := #[]
    while !left.isEmpty do
      let mut cnt : Std.HashMap Nat Nat := {}
      for ms in left do
        for m in ms do cnt := cnt.insert m (cnt.getD m 0 + 1)
      let mut best : Option Nat := none
      for (m, k) in cnt.toArray do
        match best with
        | none => best := some m
        | some b =>
          let kb' := cnt.getD b 0
          if k > kb' || (k == kb' && weaker m b) then best := some m
      let some b := best | break
      picked := picked.push b
      left := left.filter fun ms => !ms.contains b
    logLine s!"minimal weakening: round {round}, {sets.size} conflicts on provisional mappings; set aside {picked.size}: {picked.map fun b => sig.label decisions[b]!.cand.src}"
    for b in picked do
      kept := kept.erase b
      aside := aside.push b
      ruleOf := ruleOf.erase b
      why := why.insert b ((sets.filter fun (_, ms) => ms.contains b).map (·.1) |>.extract 0 4)
  -- strongest evidence first
  let tAside ← IO.monoMsNow
  let order := aside.qsort fun a b => weaker b a
  let (kb0, _) := rebuildMerge baseOntos n ruleOf
  let mut kb := kb0
  let mut weakened : Array Nat := #[]
  -- Checks run ahead in parallel tasks against the merge as it is; a mapping kept
  -- after all changes the merge, so the tasks past it are dropped and made again.
  let mut pending : Array (Task CheckResult) := #[]
  let mut pendingAt := 0
  for j in [0:order.size] do
    let m := order[j]!
    let d := decisions[m]!
    let k := d.cand
    if j - pendingAt ≥ pending.size then
      let kbNow := kb
      let cands := (order.extract j (if c.par then order.size else j + 1)).map fun m' => decisions[m']!.cand
      -- refutation comes before new rules, and of new rules only whether there is one is read
      pending := cands.map fun k' =>
        if c.par then Task.spawn fun _ =>
          checkCandidate c (c.own kbNow) k'.src k'.dst .same (iriFrom := k'.iriFrom) (maxNew := 1)
        else .pure (checkCandidate c kbNow k'.src k'.dst .same (iriFrom := k'.iriFrom) (maxNew := 1))
      pendingAt := j
    -- the next result still runs: check it again with every core first and keep
    -- whichever is done first; both give the same result
    let t := pending[j - pendingAt]!
    let res ← if !c.par || (← IO.hasFinished t) then pure t.get else
      let fast := Task.spawn (prio := .max) fun _ =>
        checkCandidate c kb k.src k.dst .same (iriFrom := k.iriFrom) (maxNew := 1) (par := true) (prio := .max)
      IO.waitAny [t, fast]
    if let some f := res.refuted then
      -- 'same' contradicts the mappings kept: refuted, as a candidate checked against them is
      let extra := mappingRules c k.src k.dst .same "the candidate mapping"
      let fs := #[resolveFinding kb extra f]
      decisions := decisions.set! m { d with rel := none, reason := "refuted", findings := fs }
      logLine s!"minimal weakening: {sig.label k.src} same {sig.label k.dst} refuted by the mappings kept"
    else if !res.rejected then
      let rs := mappingRules c k.src k.dst .same s!"mapping {sig.label k.src} same {sig.label k.dst}"
      kb := kb.addAll rs
      ruleOf := ruleOf.insert m rs
      pending := #[]
      logLine s!"minimal weakening: {sig.label k.src} same {sig.label k.dst} kept after all"
    else weakened := weakened.push m
  let tWeak ← logTime "minimal weakening retry" tAside s!"{order.size} set aside"
  for m in weakened do
    let d := decisions[m]!
    let k := d.cand
    let (next, ambiguous) := weakenOnce c kb k .same
    let findings := if d.findings.isEmpty then why.getD m #[] else d.findings
    match next with
    | some r =>
      let rs := mappingRules c k.src k.dst r s!"mapping {sig.label k.src} {r.name} {sig.label k.dst}"
      kb := kb.addAll rs
      ruleOf := ruleOf.insert m rs
      decisions := decisions.set! m { d with rel := some r, reason := "weakened_new_rule", findings := findings }
      logLine s!"minimal weakening: {sig.label k.src} same {sig.label k.dst} -> {r.name}"
    | none =>
      let reason := if ambiguous then "ambiguous_weakening_direction" else "new_rule_every_relation"
      decisions := decisions.set! m { d with rel := none, findings := findings, residual := ambiguous, reason := reason }
      logLine s!"minimal weakening: {sig.label k.src} same {sig.label k.dst} -> none"
  let _ ← logTime "minimal weakening relations" tWeak s!"{weakened.size} weakened"
  logLine s!"minimal weakening: {pool0.size} provisional, {weakened.size} weakened in {round} rounds"
  return (decisions, ruleOf)

/-- The rules (of all ontologies) from which checks split into parallel tasks
(`META_ONTOLOGY_PAR_MIN_RULES` overrides it, so a test can run the parallel path on a
small workspace and compare it with the expected report). -/
def parMinRules : Nat := 4000

/-- Run every check on a workspace. `aloneSeed` gives pair checks of an
ontology alone (`Ctx.aloneDisj`) already known for this context, from a cache
whose key is the ontology's rules (`Cache.lean`); they fill the run's memo. -/
def analyze (ws : Workspace) (prior : Prior := {})
    (aloneSeed : Ctx → Array (Nat × Nat × Bool) := fun _ => #[]) : IO Analysis := do
  let tCtx ← IO.monoMsNow
  let (c, issues) := buildCtx ws
  -- checks split into parallel tasks only on large rule sets: on small ones the
  -- copies and the waiting cost more than they save (the results are the same)
  let nRules := c.ws.ontos.foldl (fun a o => a + o.rules.size) 0
  let parMin := ((← IO.getEnv "META_ONTOLOGY_PAR_MIN_RULES").bind String.toNat?).getD parMinRules
  let memo ← AloneDisjMemo.new
  let seed := aloneSeed c
  for (cl, d, b) in seed do
    if let some ref := memo[(cl * 31 + d) % memo.size]? then ref.modify (·.insert (cl, d) b)
  if !seed.isEmpty then logLine s!"alone pair checks reused from the baseline: {seed.size}"
  let c := { c with aloneDisjMemo := some memo,
                    par := (← IO.getEnv "META_ONTOLOGY_THREADS") != some "1" && nRules ≥ parMin,
                    tasks := ((← IO.getEnv "META_ONTOLOGY_TASKS").bind String.toNat?).getD 16,
                    copies := (← IO.getEnv "META_ONTOLOGY_COPIES") != some "0" }
  let tCand ← logTime "context" tCtx s!"{c.alone.size} ontologies alone, {c.aloneClose.size} class closures, {nRules} rules, {if c.par then s!"{c.tasks} tasks a step" else "one task"}"
  for f in issues do
    if f.kind == .selfContra then
      logLine s!"ontology {f.onto} contradicts itself ({f.rules.size} rules); its checks are stopped"
  let ws := c.ws
  let sig := ws.sig
  -- the merged rules of the ontologies that do not contradict themselves
  let mut base : KB := {}
  for o in ws.ontos do
    if !c.broken.contains o.name then base := base.addAll o.rules
  if c.ontosApart then base := { base with ownRules := base.rules.size }
  let baseOntos := base
  -- candidates
  let mut cands : Std.HashMap (Nat × Nat) Cand := {}
  let mut spellings : Array (String × String × String) := #[]
  let mut external : Array (String × String × String) := #[]
  for o in ws.ontos do
    for d in o.decls do
      match sig.lookup d.dstIri with
      | some t =>
        let owner := (sig.term t).onto
        if owner == "" || owner == o.name then
          external := external.push (sig.label d.src, d.dstIri, o.name)
          continue
        if d.dstIri != (sig.term t).iri then
          spellings := spellings.push (d.dstIri, (sig.term t).iri, o.name)
        let by_ := if d.declared then "declared" else "iri-name"
        cands := addCand cands d.src t d.rel by_ fun k =>
          let k := if d.declared && !k.declaredBy.contains o.name then { k with declaredBy := k.declaredBy.push o.name } else k
          { k with viaIri := k.viaIri || d.viaIri, iriName := k.iriName || (!d.declared),
                   iriFrom := if d.viaIri then some d.src else k.iriFrom }
      | none => external := external.push (sig.label d.src, d.dstIri, o.name)
  -- same names across ontologies (classes): the IRI name or a label
  -- (`rdfs:label`, `skos:prefLabel`, `oboInOwl:hasExactSynonym`) of one class
  -- has the name key of the other. A key that two classes of one ontology share
  -- names neither of them: its pairs are left to a person, never chosen.
  let mut byName : Std.HashMap String (Array Nat) := {}
  for o in ws.ontos do
    if o.isLayer then continue
    for i in o.terms do
      if (sig.term i).kind.isClass then
        byName := pushMap byName (nameKey (sig.term i).name) i
        for k in sig.labelKeys.getD i #[] do byName := pushMap byName k i
  -- pair -> named by a key no ontology shares among its own classes
  let mut namePairs : Std.HashMap (Nat × Nat) Bool := {}
  let mut ambiguousKeys := 0
  for (_, ids) in byName.toArray.qsort (fun a b => a.1 < b.1) do
    if ids.size < 2 then continue
    let mut perOnto : Std.HashMap String Nat := {}
    for i in ids do perOnto := perOnto.insert (sig.term i).onto (perOnto.getD (sig.term i).onto 0 + 1)
    if perOnto.size < 2 then continue
    let shared := perOnto.fold (fun acc _ n => acc || n > 1) false
    if shared then ambiguousKeys := ambiguousKeys + 1
    for i in [0:ids.size] do
      for j in [i+1:ids.size] do
        let a := ids[i]!
        let b := ids[j]!
        let oa := (sig.term a).onto
        let ob := (sig.term b).onto
        if oa != ob then
          let clear := perOnto.getD oa 0 == 1 && perOnto.getD ob 0 == 1
          let key := if a ≤ b then (a, b) else (b, a)
          namePairs := namePairs.insert key (namePairs.getD key false || clear)
  let mut nLabel := 0
  for ((a, b), clear) in namePairs.toArray.qsort (fun x y => x.1.1 < y.1.1 || (x.1.1 == y.1.1 && x.1.2 < y.1.2)) do
    let by_ := if nameKey (sig.term a).name == nameKey (sig.term b).name then "name" else "label"
    if by_ == "label" then nLabel := nLabel + 1
    cands := addCand cands a b .same by_ fun k => { k with conf := max k.conf 600, sharedName := k.sharedName || !clear }
  logLine s!"same-name candidates: {namePairs.size} ({nLabel} through labels, {ambiguousKeys} names shared within one ontology)"
  let (cands', synStats) := synonymCands sig ws.ontos cands byName
  cands := cands'
  logLine s!"synonym candidates: {synStats.made} (keys shared within one ontology {synStats.ambiguousKeys}, \
    pairs left to a name or label {synStats.labelFirst}, pairs not one to one {synStats.notOneToOne})"
  -- proposals by agents and layers, decisions by people
  for p in ws.proposals do
    cands := addCand cands p.src p.dst p.rel (if p.by_ == "human" then "human" else if p.by_ == "layer" then "layer" else "ai")
      fun k => { k with conf := max k.conf p.conf, human := k.human || p.by_ == "human", authority := k.authority <|> p.authority }
  for p in ws.decisions do
    cands := addCand cands p.src p.dst p.rel "human" fun k => { k with human := true, conf := max k.conf 1000 }
  -- data: classes of different ontologies that share key values
  let mut keyIdx : Std.HashMap String (Array Nat) := {}
  for o in ws.ontos do
    if (c.data.keySpace.getD o.name {}).isEmpty then continue
    for cl in (c.classesOf.getD o.name {}).toArray.qsort (· < ·) do
      for k in (c.keysOf cl).toArray.qsort (· < ·) do
        keyIdx := pushMap keyIdx k cl
  let mut pairSet : Std.HashSet (Nat × Nat) := {}
  for (_, cls) in keyIdx.toArray do
    for i in [0:cls.size] do
      for j in [i+1:cls.size] do
        let a := cls[i]!
        let b := cls[j]!
        if (sig.term a).onto != (sig.term b).onto then
          pairSet := pairSet.insert (if a ≤ b then (a, b) else (b, a))
  for (a, b) in pairSet.toArray.qsort (fun x y => x.1 < y.1 || (x.1 == y.1 && x.2 < y.2)) do
    let ev := c.dataEv a b
    if let some r := ev.rel? then
      cands := addCand cands a b r "data"
  -- attach data evidence to every candidate
  let mut list : Array Cand := #[]
  for (_, k) in cands.toArray do
    let ev := c.dataEv k.src k.dst
    let dx := (c.data.direct.getD k.src #[]).foldl (fun (s : Std.HashSet String) x => s.insert x) {}
    let db := (c.data.direct.getD k.dst #[]).filter dx.contains |>.size
    list := list.push { k with data := ev, dataRel := ev.rel?, directBoth := db }
  -- mappings of an earlier run keep their place, in that run's order, before new ones
  let keyOf (k : Cand) : String := s!"{sig.label k.src}|{sig.label k.dst}"
  let isHeld (k : Cand) : Bool := prior.same.contains (keyOf k)
  let tier (k : Cand) : Nat := if k.human then 0 else if prior.known.contains (keyOf k) then 1 else 2
  let group (k : Cand) : Nat :=
    if k.human then 0 else if k.declaredBoth c then 2 else if k.dataRel.isSome then 3
    else if !k.declaredBy.isEmpty then 4 else 5
  let relRank (r : Option Rel) : Nat := match r with
    | some .same => 0 | some .narrower | some .broader => 1 | _ => 2
  list := list.qsort fun a b =>
    let ga := group a
    let gb := group b
    if tier a != tier b then tier a < tier b
    else if ga != gb then ga < gb
    else if ga == 3 && relRank a.dataRel != relRank b.dataRel then relRank a.dataRel < relRank b.dataRel
    else if ga == 3 && a.data.both != b.data.both then a.data.both > b.data.both
    else if ga == 3 && a.directBoth != b.directBoth then a.directBoth > b.directBoth
    else if a.conf != b.conf then a.conf > b.conf
    else keyOf a < keyOf b
  logLine s!"{list.size} candidate mappings"
  let tSel ← logTime "candidates" tCand s!"{list.size} candidates"
  -- choose
  let mut decisions : Array Decision := #[]
  let mut residualOf : Std.HashMap (Nat × Nat) Nat := {}
  let mut acceptedRules : Array (Array RuleRec) := #[]
  let mut ruleOf : Std.HashMap Nat (Array RuleRec) := {}
  -- untrusted 'same' candidates taken provisionally; `minimalWeakening` settles them
  let mut pool : Array Nat := #[]
  let mut sameOf : Std.HashSet Nat := {}
  let mut baseUnsat : Std.HashMap Nat Bool := c.aloneUnsat
  -- `DataRule` (rule S, `bench/realdata/match-rules.md` Part 4): the rules of mappings
  -- whose relation came from AI-typed cases alone. Read only, to tell whether a
  -- downgrade rests on AI-typed cases alone; the choice below never reads it
  let mut aiSrcs : Std.HashSet String := {}
  let aiCase (rr : RuleRec) : Bool := match rr.rule with
    | .isA i cls =>
      let key := ((sig.indNames.getD i "").drop 4).toString
      (c.data.direct.getD cls #[]).contains key && !(c.data.factDirect.getD cls #[]).contains key
    | _ => false
  -- `base` without AI-backed rules, made again only when `base` grew
  let mut noAi : Nat × KB := (0, {})
  for k in list do
    -- a narrower or broader pair seen only in the data follows from 'same' mappings already made
    if k.sources == #["data"] && (k.dataRel == some .narrower || k.dataRel == some .broader) &&
        sameOf.contains k.src && sameOf.contains k.dst then continue
    let trusted := k.trusted c
    let ox := c.ontoOfTerm k.src
    let oy := c.ontoOfTerm k.dst
    let mut d : Decision := { cand := k, trusted := trusted }
    if ox == oy then continue
    if c.broken.contains ox || c.broken.contains oy then
      decisions := decisions.push { d with reason := "ontology_contradicts_itself" }
      continue
    -- only a name two classes of one ontology share: no ground to pick one
    if k.sharedName && k.sources.all (fun s => s == "name" || s == "label") then
      decisions := decisions.push { d with residual := true, reason := "name_shared_in_one_ontology" }
      continue
    if let some t := residualOf.get? (k.src, k.dst) then
      decisions := decisions.push { d with residual := true, reason := "symmetric", twin := some t }
      continue
    let srcUnsat ←
      if (sig.term k.src).kind.isClass then
        match baseUnsat.get? k.src with
        | some b => pure b
        | none =>
          let b := base.isUnsat k.src
          baseUnsat := baseUnsat.insert k.src b
          pure b
      else pure false
    let dstUnsat ←
      if !srcUnsat && (sig.term k.dst).kind.isClass then
        match baseUnsat.get? k.dst with
        | some b => pure b
        | none =>
          let b := base.isUnsat k.dst
          baseUnsat := baseUnsat.insert k.dst b
          pure b
      else pure false
    if srcUnsat || dstUnsat then
      decisions := decisions.push { d with reason := "empty_class" }
      continue
    let declared := !k.declaredBy.isEmpty
    let r0 := if k.human || declared then k.rel else (k.dataRel.getD k.rel)
    -- nothing to check, so nothing to confirm: not 'difference' either
    if !c.statesRule k.src k.dst r0 then
      logLine s!"{sig.label k.src} {r0.name} {sig.label k.dst}: left out, no rule says that two properties share a pair"
      decisions := decisions.push { d with reason := "relation_states_no_rule" }
      continue
    let tries : List Rel := if k.human then [r0] else match r0 with
      | .same =>
        let nb := if k.data.onlyY > 0 && k.data.onlyX == 0 then [Rel.narrower, .broader] else [Rel.broader, .narrower]
        [.same] ++ (if k.dataRel.isSome then nb.filter (fun r => k.data.against r |>.isNone) else nb) ++ [.overlaps]
      | .narrower => [.narrower, .overlaps]
      | .broader => [.broader, .overlaps]
      | r => [r]
    let tries := tries.filter (c.statesRule k.src k.dst)
    -- symmetric twins: another candidate for the same term whose swap is a symmetry
    if !trusted && r0 == .same && !(sig.term k.dst).kind.isProp then
      let mut twinFound : Option Nat := none
      for k2 in list do
        if twinFound.isSome then break
        if k2.src != k.src || k2.dst == k.dst then continue
        if c.ontoOfTerm k2.dst != oy then continue
        if k2.trusted c then continue
        let rulesY := ((c.alone.getD oy {}).rules.map (·.rule)) ++
          (acceptedRules.flatMap id |>.map (·.rule) |>.filter fun r => (ruleTerms r).any fun t => c.ontoOfTerm t == oy)
        if let some _ := findSymmetry rulesY k.dst k2.dst then
          let sameEvidence := k.dataRel == k2.dataRel && (if k.conf ≥ k2.conf then k.conf - k2.conf else k2.conf - k.conf) < 150
          if sameEvidence then twinFound := some k2.dst
      if let some t := twinFound then
        residualOf := residualOf.insert (k.src, t) k.dst
        decisions := decisions.push { d with residual := true, reason := "symmetric", twin := some t }
        continue
    let mut accepted : Option Rel := none
    let hasDirData := k.dataRel == some .narrower || k.dataRel == some .broader
    if !k.human && r0 == .same && !hasDirData then
      -- the new rules of an untrusted 'same' are read only with a public rule; the
      -- first check leaves them out and the rare one with a public rule is made in full
      let res0 := checkCandidate c base k.src k.dst .same (iriFrom := k.iriFrom) (baseUnsat := baseUnsat)
        (withNew := trusted) (par := true)
      let res0 := if !trusted && !res0.publicRules.isEmpty && res0.refuted.isNone && res0.dataAgainst.isNone then
          checkCandidate c base k.src k.dst .same (iriFrom := k.iriFrom) (baseUnsat := baseUnsat) (par := true)
        else res0
      let extra0 := mappingRules c k.src k.dst .same "the candidate mapping"
      if let some f := res0.refuted then
        d := { d with findings := d.findings.push (resolveFinding base extra0 f), reason := "refuted" }
      else if let some df := res0.dataAgainst then
        d := { d with findings := d.findings.push df, reason := "data_disagrees" }
      else if !res0.publicRules.isEmpty || (trusted && !res0.newRules.isEmpty) then
        if d.findings.isEmpty then
          d := { d with findings := (res0.publicRules ++ res0.newRules).map (resolveFinding base extra0) }
        -- No directional data evidence: evaluate both broader and narrower symmetrically
        -- so we never fabricate a direction when both weakenings pass cleanly.
        let resB := checkCandidate c base k.src k.dst .broader (iriFrom := k.iriFrom) (baseUnsat := baseUnsat) (maxNew := 1) (par := true)
        let resN := checkCandidate c base k.src k.dst .narrower (iriFrom := k.iriFrom) (baseUnsat := baseUnsat) (maxNew := 1) (par := true)
        let okB := !resB.rejected
        let okN := !resN.rejected
        let okO (_ : Unit) : Bool := c.statesRule k.src k.dst .overlaps &&
          !(checkCandidate c base k.src k.dst .overlaps (iriFrom := k.iriFrom) (baseUnsat := baseUnsat) (maxNew := 1) (par := true)).rejected
        if okB && !okN then
          accepted := some .broader
        else if okN && !okB then
          accepted := some .narrower
        else if okB && okN then
          if okO () then
            accepted := some .overlaps
          else
            accepted := none
            d := { d with residual := true, reason := "ambiguous_weakening_direction" }
        else
          if okO () then
            accepted := some .overlaps
      else
        accepted := some .same
        if !trusted then pool := pool.push decisions.size
    else
      let mut stop := false
      for r in tries do
        if stop || accepted.isSome then continue
        let res := checkCandidate c base k.src k.dst r (iriFrom := k.iriFrom) (baseUnsat := baseUnsat) (par := true)
        let extra := mappingRules c k.src k.dst r "the candidate mapping"
        if let some f := res.refuted then
          if r == r0 then d := { d with findings := d.findings.push (resolveFinding base extra f), reason := "refuted" }
          stop := true
        else if let some df := res.dataAgainst then
          if r == r0 then
            d := { d with findings := d.findings.push df, reason := "data_disagrees" }
            stop := true
        else if (!res.newRules.isEmpty || !res.publicRules.isEmpty) && !k.human then
          if d.findings.isEmpty then
            d := { d with findings := (res.publicRules ++ res.newRules).map (resolveFinding base extra) }
        else
          if k.human && (!res.newRules.isEmpty || !res.publicRules.isEmpty) then
            d := { d with findings := (res.publicRules ++ res.newRules).map (resolveFinding base extra), reason := "kept_decision_new_rule" }
          accepted := some r
    -- `DataRule`: an AI 'same' proposal between classes whose cases refute 'same' only
    -- in AI typings. Is there a ground without AI-typed cases: 'same' checked with the
    -- data left out against the same mappings without any AI-backed rule (a case only
    -- an AI put in its class, a rule of a mapping such cases alone gave), refuted or
    -- giving a public term a rule?
    let mut dIn : DataRule.Input := {}
    if c.data.anyAi && k.aiSame && !k.human && k.declaredBy.isEmpty &&
        (sig.term k.src).kind.isClass && (sig.term k.dst).kind.isClass then
      let fev := c.factDataEv k.src k.dst
      dIn := { aiSame := true, all := ⟨k.data.both, k.data.onlyX, k.data.onlyY⟩,
               fact := ⟨fev.both, fev.onlyX, fev.onlyY⟩ }
      if DataRule.disagreeAiOnly dIn then
        if noAi.1 != base.rules.size then
          noAi := (base.rules.size, KB.ofRules (base.rules.filter fun rr => !(aiSrcs.contains rr.src || aiCase rr)))
        let resS := checkCandidate c noAi.2 k.src k.dst .same (iriFrom := k.iriFrom)
          (withData := false) (withNew := false) (par := true)
        dIn := { dIn with otherGround := resS.refuted.isSome || !resS.publicRules.isEmpty }
    d := { d with dataIn := dIn }
    match accepted with
    | some r =>
      let rs := mappingRules c k.src k.dst r s!"mapping {sig.label k.src} {r.name} {sig.label k.dst}"
      -- a relation only AI-typed cases gave: a mapping only the engine's data
      -- candidates propose that the facts give no relation, or one `DataRule` marks
      if c.data.anyAi && (DataRule.aiOnly dIn || (k.sources.all (· == "data") && (c.factDataEv k.src k.dst).rel?.isNone)) then
        for rr in rs do aiSrcs := aiSrcs.insert rr.src
      -- a provisional mapping stays out of `base`: the next candidates are not
      -- weakened or refuted by a mapping that may itself be weakened later
      if pool.back? != some decisions.size then
        base := base.addAll rs
        baseUnsat := {}
        acceptedRules := acceptedRules.push rs
      ruleOf := ruleOf.insert decisions.size rs
      if r == .same then sameOf := (sameOf.insert k.src).insert k.dst
      d := { d with rel := some r, reason := if r == r0 then d.reason else "weakened_new_rule" }
    | none =>
      if d.reason == "" then d := { d with reason := "new_rule_every_relation" }
    decisions := decisions.push d
  let tWeak ← logTime "selection" tSel s!"{decisions.size} decisions"
  -- weaken the fewest provisional 'same' mappings so the merge adds no rule
  let weakRank (k : Cand) : Nat × Nat × Nat × String :=
    let tier := (if isHeld k then 4 else 0) + (if !k.declaredBy.isEmpty then 2 else 0) +
      (if k.directBoth > 0 || k.data.both > 0 then 1 else 0)
    -- a wrong direction is a property's own error, and a class mapping carries the
    -- checks of every property on it, so of equal evidence the property goes first
    (tier, if c.isProp k.src || c.isProp k.dst then 0 else 1, k.conf, shortHash (keyOf k))
  let (decisions', ruleOf') ← minimalWeakening c baseOntos decisions ruleOf pool weakRank isHeld
  decisions := decisions'
  ruleOf := ruleOf'
  let tFinal ← IO.monoMsNow
  let (finalKb, _) := rebuildMerge baseOntos decisions.size ruleOf
  base := finalKb
  let newAfter := (newRulesOfMerge c base decisions 1000000).size
  let _ ← logTime "minimal weakening final merge" tFinal s!"{newAfter} new rules"
  logLine s!"new rules after selection: {newAfter} ({pool.size} provisional 'same' mappings)"
  let tPow ← logTime "minimal weakening" tWeak s!"{pool.size} provisional"
  -- power of each accepted mapping, against the trusted ones only
  let trustedRules : Array (Nat × Array RuleRec) := Id.run do
    let mut out := #[]
    for i in [0:decisions.size] do
      let d := decisions[i]!
      if d.rel.isSome && d.trusted then
        if let some rs := ruleOf.get? i then out := out.push (i, rs)
    return out
  -- the sorted cases of each class of an ontology with data: two classes of one
  -- ontology with the same cases are the candidates for a rival (`powerOf`)
  let casesSig : Std.HashMap Nat (Array String) := Id.run do
    let mut m := {}
    for (o, cls) in c.classesOf.toList do
      if (c.data.keySpace.getD o {}).isEmpty then continue
      for t in cls.toArray do
        let ks := c.keysOf t
        if !ks.isEmpty then m := m.insert t (ks.toArray.qsort (· < ·))
    return m
  let hasCases (o : String) : Bool := !(c.data.keySpace.getD o {}).isEmpty
  -- definition evidence of a pair, the second ground for choosing between passing
  -- candidates (after data): a person or a declaration 1000, an AI proposal its
  -- confidence, a shared name or label 600 (`conf`), and also 600 when one class's
  -- name is the name at the end of an IRI the other declares itself the same as
  -- (a property graph's `iri`, `same_as`) outside the workspace
  let candOf : Std.HashMap (Nat × Nat) Cand := list.foldl (fun m k =>
    m.insert (if k.src ≤ k.dst then (k.src, k.dst) else (k.dst, k.src)) k) {}
  let iriNames : Std.HashMap Nat (Array String) := Id.run do
    let mut m := {}
    for o in ws.ontos do
      for d in o.decls do
        if d.rel != .same then continue
        let inWs := match sig.lookup d.dstIri with
          | some t => let ow := (sig.term t).onto; ow != "" && ow != o.name
          | none => false
        if inWs then continue
        let tail := ((d.dstIri.splitOn "#").getLast!.splitOn "/").getLast!
        let key := nameKey tail
        if !key.isEmpty then m := m.insert d.src ((m.getD d.src #[]).push key)
    return m
  let defScore (x y : Nat) : Nat :=
    let k? := candOf.get? (if x ≤ y then (x, y) else (y, x))
    let fromCand := match k? with
      | some k => if k.human || !k.declaredBy.isEmpty then 1000 else k.conf
      | none => 0
    let named := (iriNames.getD y #[]).contains (nameKey (sig.term x).name) ||
      (iriNames.getD x #[]).contains (nameKey (sig.term y).name)
    max fromCand (if named then 600 else 0)
  -- check power of each accepted mapping: wrong substitutes its checks catch,
  -- split by what caught them, and for a 'same' mapping between classes with
  -- cases, a rival: a class of either side's ontology with the same cases that no
  -- check rejects in that side's place, so the evidence does not single out the
  -- target (bench/realdata/match-rules.md, rule `identifiable`).
  -- Each is pure and independent of the others, so they run in parallel.
  let powerOf (i : Nat) : PowerOut := Id.run do
    let d := decisions[i]!
    let k := d.cand
    let r := d.rel.getD .same
    -- built afresh in the task from the rule list (the same KB as adding them to
    -- `baseOntos`): a task reading only its own maps never waits on another's counts
    let mut ctxRules := baseOntos.rules
    let mut hasOtherTrusted := false
    for (j, rs) in trustedRules do
      if j != i then
        ctxRules := ctxRules ++ rs
        hasOtherTrusted := true
    let ctxKb := { KB.ofRules ctxRules with ownRules := baseOntos.ownRules }
    let ctxBaseUnsat := if hasOtherTrusted then {} else c.aloneUnsat
    let oy := c.ontoOfTerm k.dst
    let aloneY := c.alone.getD oy {}
    let mut subs : Array Nat := #[]
    let mut nearN := 0
    if (sig.term k.dst).kind.isClass then
      let ps := aloneY.parents k.dst
      let ch := aloneY.children k.dst
      let sib := ps.flatMap aloneY.children
      subs := (ps ++ ch ++ sib).filter (· != k.dst)
      -- each hash computed once (the order is the one comparing hashes gives)
      let others := (((c.classesOf.getD oy {}).toArray.filter (fun t => t != k.dst && !subs.contains t)).map
        (fun t => (shortHash s!"{sig.label k.src}|{sig.label t}", t))).qsort (fun a b => a.1 < b.1) |>.map (·.2)
      subs := (subs.foldl (fun (acc : Array Nat) t => if acc.contains t then acc else acc.push t) #[]).extract 0 8
      nearN := subs.size
      subs := subs ++ others.extract 0 (12 - subs.size)
    else
      -- properties: other properties of the same ontology, in a fixed hash order
      let props := ((c.alone.getD oy {}).rules.flatMap fun rr => (ruleTerms rr.rule).toArray).filter fun t =>
        t != k.dst && (sig.term t).kind.isProp && c.ontoOfTerm t == oy
      let props := (props.qsort (· < ·)).foldl (fun (acc : Array Nat) t => if acc.back? == some t then acc else acc.push t) #[]
      subs := ((props.map fun t => (shortHash s!"{sig.label k.src}|{sig.label t}", t)).qsort (fun a b => a.1 < b.1)
        |>.map (·.2)).extract 0 8
    let mut out : PowerOut := { tried := subs.size, nearTried := nearN }
    for j in [0:subs.size] do
      let t := subs[j]!
      -- the data check `checkCandidate` makes first decides alone: a substitute the
      -- cases refute is caught without the closures (the same count, far fewer steps)
      let byData := ((c.dataEv k.src t).against r).isSome
      let caught := byData ||
        (checkCandidate c ctxKb k.src t r (maxNew := 1) (baseUnsat := ctxBaseUnsat) (rejectOnly := true)).rejected
      if caught then
        out := { out with caught := out.caught + 1,
                          byData := out.byData + (if byData then 1 else 0),
                          byStructure := out.byStructure + (if byData then 0 else 1),
                          nearCaught := out.nearCaught + (if j < nearN then 1 else 0),
                          nearData := out.nearData + (if j < nearN && byData then 1 else 0) }
    -- rivals: only a 'same' mapping between classes whose two ontologies have cases
    let ox := c.ontoOfTerm k.src
    if r == .same && out.caught > 0 && (sig.term k.src).kind.isClass && (sig.term k.dst).kind.isClass &&
        hasCases ox && hasCases oy then
      let equiv (a b : Nat) : Bool := (c.aloneCloseOf a).contains (3 * b) && (c.aloneCloseOf b).contains (3 * a)
      -- the classes of `o` other than `t` holding exactly `t`'s cases, in label order;
      -- a class the ontology itself makes equivalent to `t` is the same concept
      let sameCases (o : String) (t : Nat) : Array Nat :=
        match casesSig.get? t with
        | none => #[]
        | some ks => (((c.classesOf.getD o {}).toArray.filter fun u =>
            u != t && casesSig.get? u == some ks && !equiv u t).qsort fun a b => sig.label a < sig.label b)
      let passes (x y : Nat) : Bool :=
        ((c.dataEv x y).against .same).isNone &&
        !(checkCandidate c ctxKb x y .same (maxNew := 1) (baseUnsat := ctxBaseUnsat) (rejectOnly := true)).rejected
      -- the target's side first, then the source's: every class with the same cases
      -- that passes the checks in that side's place
      let onTarget := ((sameCases oy k.dst).filter fun u => passes k.src u).map fun u => ((u, true), defScore k.src u)
      let onSource := ((sameCases ox k.src).filter fun u => passes u k.dst).map fun u => ((u, false), defScore u k.dst)
      let found := onTarget ++ onSource
      -- a class counts as a rival unless the definitions favour the mapping over it
      let here := defScore k.src k.dst
      let rival := (found.find? fun (_, s) => s ≥ here).map (·.1)
      out := { out with rival := rival, sameCases := found[0]?.map (·.1),
                        sameSrc := !onSource.isEmpty, sameDst := !onTarget.isEmpty }
      -- AI-typed cases (`MatchRule`): every shared thing is in its class only by an
      -- AI's typing on at least one side. Then the neighbours of each side (parents,
      -- children, siblings in its ontology alone, all of them) the cases refute in
      -- that side's place
      if c.data.anyAi then
        let fx := c.factKeysOf k.src
        let fy := c.factKeysOf k.dst
        let ky := c.keysOf k.dst
        let shared := (c.keysOf k.src).toArray.filter ky.contains
        let aiTyped := !shared.isEmpty && shared.all fun key => !(fx.contains key && fy.contains key)
        if aiTyped then
          let neighbours (o : String) (t : Nat) : Array Nat :=
            let kb := c.alone.getD o {}
            let ps := kb.parents t
            let all := ps ++ kb.children t ++ ps.flatMap kb.children
            (all.foldl (fun (acc : Array Nat) u => if u == t || acc.contains u || equiv u t then acc else acc.push u) #[])
          let refutedOf (ns : Array Nat) (other : Nat → Bool) : Nat × Nat :=
            ((ns.filter other).size, ns.size)
          let nx := neighbours ox k.src
          let ny := neighbours oy k.dst
          out := { out with casesAi := true,
                            nbSrc := refutedOf nx fun u => ((c.dataEv u k.dst).against .same).isSome,
                            nbDst := refutedOf ny fun u => ((c.dataEv k.src u).against .same).isSome }
    return out
  let powIdx := (Array.range decisions.size).filter fun i => decisions[i]!.rel.isSome
  let powVals := parMap powIdx powerOf (chunk := 1)
  let powers : Std.HashMap Nat PowerOut := (powIdx.zip powVals).foldl (fun m (i, p) => m.insert i p) {}
  let tHash ← logTime "power checks" tPow s!"{powIdx.size} accepted, {powVals.foldl (fun a p => a + p.tried) 0} substitutes, {(powVals.filter (·.rival.isSome)).size} with a rival"
  -- rule S of `DataRule`: only the reported status changes, never the decision
  let statusS (d : Decision) (st : Status) : Status × Bool :=
    let s : DataRule.Status := match st with
      | .matched => .matched | .difference => .difference | .conflict => .conflict
      | .unconfirmed => .unconfirmed | .discarded => .discarded
    match DataRule.status d.dataIn s with
    | (.matched, b) => (.matched, b) | (.difference, b) => (.difference, b) | (.conflict, b) => (.conflict, b)
    | (.unconfirmed, b) => (.unconfirmed, b) | (.discarded, b) => (.discarded, b)
  let mut out : Array Decision := #[]
  for i in [0:decisions.size] do
    let d := decisions[i]!
    let k := d.cand
    match d.rel with
    | none =>
      let st : Status := if d.residual then .unconfirmed
        else if d.reason == "refuted" || d.reason == "data_disagrees" then
          (if k.human || !k.declaredBy.isEmpty then .conflict else .discarded)
        else .unconfirmed
      -- data and definition disagree: a confident AI proposal refuted only by data
      let rivals := list.filter fun k2 => (k2.src == k.src || k2.dst == k.dst) && !(k2.src == k.src && k2.dst == k.dst) &&
        c.ontoOfTerm k2.dst == c.ontoOfTerm k.dst && c.ontoOfTerm k2.src == c.ontoOfTerm k.src
      let singled := rivals.all fun k2 => k2.conf < k.conf
      let resid := d.residual || (d.reason == "data_disagrees" && st == .discarded && k.conf ≥ 800 &&
        k.sources.contains "ai" && singled)
      let st := if resid && st == .discarded then .unconfirmed else st
      let reason := if resid && d.reason == "data_disagrees" then "data_and_definition_disagree" else d.reason
      -- a discard that rests on AI-typed cases alone: an unconfirmed 'same' (`DataRule`)
      let (st, aiDis) := statusS d st
      out := out.push { d with status := st, residual := resid && !aiDis,
                               reason := if aiDis then "ai_cases_disagree" else reason,
                               rel := if aiDis then some .same else none,
                               aiSuggest := if aiDis then some none else none }
    | some r =>
      let oy := c.ontoOfTerm k.dst
      let p := powers.getD i {}
      let rej := p.caught
      let bothData := !(c.data.keySpace.getD (c.ontoOfTerm k.src) {}).isEmpty && !(c.data.keySpace.getD oy {}).isEmpty
      let noCases := bothData && (sig.term k.src).kind.isClass &&
        ((c.keysOf k.src).isEmpty || (c.keysOf k.dst).isEmpty)
      let rival := if r == .same && !noCases then p.rival else none
      -- AI-typed cases test a 'same' mapping, they never ground it (`MatchRule`)
      let mi : MatchRule.Input := {
        aiTyped := r == .same && !noCases && p.casesAi,
        vouched := k.human || !k.declaredBy.isEmpty,
        otherGround := k.sources.any (· != "data"),
        src := { rival := p.sameSrc, neighbourRefuted := p.nbSrc.1 > 0 },
        dst := { rival := p.sameDst, neighbourRefuted := p.nbDst.1 > 0 } }
      let why := MatchRule.sameReason noCases rej rival.isSome mi
      let st : Status :=
        if r != .same then .difference
        else if why.isNone then .matched
        else .unconfirmed
      let reason := if r == .same then why.getD d.reason else d.reason
      let indep := if reason == "cases_not_independent" then MatchRule.check mi else none
      -- a difference that rests on AI-typed cases alone: an unconfirmed 'same' (`DataRule`)
      let (st, aiDis) := statusS d st
      let reason := if aiDis then "ai_cases_disagree" else reason
      out := out.push { d with status := st, power := some (p.caught, p.tried), reason := reason,
                               rel := if aiDis then some .same else some r,
                               aiSuggest := if aiDis then some (some r) else none,
                               powerData := p.byData, powerStructure := p.byStructure,
                               powerNear := (p.nearCaught, p.nearTried), powerNearData := p.nearData, rival := rival,
                               sameCases := if r == .same && !noCases then p.sameCases else none,
                               casesAi := mi.aiTyped, nbSrc := p.nbSrc, nbDst := p.nbDst, indep := indep }
  -- evidence hash: the rules each mapping rests on, its cases, the trusted context
  let mut hashed : Array Decision := #[]
  for d in out do
    let k := d.cand
    let mut basis : Array String := #[]
    for t in [k.src, k.dst] do
      let kb := c.alone.getD (c.ontoOfTerm t) {}
      let S := c.aloneCloseOf t
      for (a, _) in S.toArray do
        for ri in pathRules kb S a do
          basis := basis.push (c.ruleText .en (kb.rules[ri]!).rule)
        if a % 3 == 0 then
          for (_, ri) in kb.disj.getD (a / 3) #[] do basis := basis.push (c.ruleText .en (kb.rules[ri]!).rule)
      for key in (c.keysOf t).toArray do basis := basis.push s!"case {shortHash key} in {sig.label t}"
    basis := (basis.qsort (· < ·)).foldl (fun acc s => if acc.back? == some s then acc else acc.push s) #[]
    hashed := hashed.push { d with basis := basis, hash := shortHash ("\n".intercalate basis.toList ++ s!"|{k.rel.name}") }
  let tConn ← logTime "evidence hash" tHash s!"{hashed.size} decisions"
  -- connection
  let mut conn : ConnStats := {}
  let mut sameSet : Std.HashSet Nat := {}
  let mut broadSet : Std.HashSet Nat := {}
  for d in hashed do
    if d.status == .matched || d.status == .difference then
      let isSame := d.rel == some .same
      for t in [d.cand.src, d.cand.dst] do
        if isSame then sameSet := sameSet.insert t else broadSet := broadSet.insert t
  let mut perOnto : Array (String × Nat × Nat) := #[]
  let mut total := 0
  let mut conTotal := 0
  let mut sameTotal := 0
  let mut broadTotal := 0
  for o in ws.ontos do
    if o.isLayer then continue
    let ts := o.terms.filter fun i => (sig.term i).kind.isClass || (sig.term i).kind.isProp
    let con := ts.filter fun i => sameSet.contains i || broadSet.contains i
    perOnto := perOnto.push (o.name, con.size, ts.size)
    total := total + ts.size
    conTotal := conTotal + con.size
    sameTotal := sameTotal + (ts.filter sameSet.contains).size
    broadTotal := broadTotal + (ts.filter fun i => broadSet.contains i && !sameSet.contains i).size
  -- which ontologies reach each other
  let names := ws.ontos.map (·.name)
  let mut comp : Std.HashMap String String := names.foldl (fun m n => m.insert n n) {}
  let find (m : Std.HashMap String String) (x : String) : String := Id.run do
    let mut cur := x
    for _ in [0:1000] do
      let p := m.getD cur cur
      if p == cur then break
      cur := p
    return cur
  for d in hashed do
    if d.status == .matched || d.status == .difference then
      let a := find comp (c.ontoOfTerm d.cand.src)
      let b := find comp (c.ontoOfTerm d.cand.dst)
      if a != b then comp := comp.insert (max a b) (min a b)
  let mut groups : Std.HashMap String (Array String) := {}
  for n in names do groups := pushMap groups (find comp n) n
  conn := { concepts := total, connected := conTotal, viaSame := sameTotal, viaBroader := broadTotal,
            perOnto := perOnto, components := (groups.toArray.map (·.2.qsort (· < ·))).qsort (fun a b => a[0]! < b[0]!) }
  -- distinctions lost on the way up: several concepts of one ontology placed under one concept
  let mut under : Std.HashMap (Nat × String) (Array Nat) := {}
  for d in hashed do
    if d.status == .difference then
      match d.rel with
      | some .narrower => under := pushMap under (d.cand.dst, c.ontoOfTerm d.cand.src) d.cand.src
      | some .broader => under := pushMap under (d.cand.src, c.ontoOfTerm d.cand.dst) d.cand.dst
      | _ => pure ()
  let lost := (under.toArray.filter (·.2.size ≥ 2) |>.map fun ((z, _), xs) =>
    (c.disp z, (xs.map c.disp).qsort (· < ·))).qsort (fun a b => a.1 < b.1)
  let ext := (external.qsort fun a b => a.1 < b.1 || (a.1 == b.1 && a.2.1 < b.2.1))
  let _ ← logTime "power" tPow s!"{hashed.size} decisions, {conn.connected} connected"
  let _ ← logTime "connection" tConn
  return { ctx := c, decisions := hashed, issues := issues,
           spellings := spellings.qsort (fun a b => a.1 < b.1 || (a.1 == b.1 && a.2.2 < b.2.2)),
           external := ext, conn := conn, lost := lost, kb := base, newRulesAfter := newAfter }

end MetaOntology
