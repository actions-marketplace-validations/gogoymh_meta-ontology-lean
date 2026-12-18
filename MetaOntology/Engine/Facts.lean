import MetaOntology.Engine.Items
import Std.Time

/-!
# Cross-source instance fact conflict detection

Detects ABox-level conflicts when multiple `property_graph` sources describe
the same entity (matched by its key values) with different values for a
single-valued (`functional`, `one_to_one`, `many_to_one`, or schema `func`/
`maxCard ≤ 1`) attribute or relation, and verifies every conflict via Lean
derivation (`minimizeWithProver` / `minimizeWithDepth`) for `Proofs.lean`
kernel verification.

Property comparison never performs global union-find on bare local names:
only verified property mappings (`same`, `narrower`, `broader`, preserving
`subProp` direction), intra-ontology `subProp` chains, or same-named properties
on aligned entity types (same type name or verified non-trivial class mapping)
are compared.

Temporal facts carrying `valid_from` or `valid_until` whose validity intervals
do not overlap are treated as temporal differences rather than conflicts.
-/

namespace MetaOntology

private def recordInstant (raw : String) : Option (Int × String) := do
  let chars := raw.toUpper.toList
  let tail := chars.drop 19
  let fraction := if tail.head? == some '.' then (tail.drop 1).takeWhile Char.isDigit else []
  guard (tail.head? != some '.' || !fraction.isEmpty)
  let zone := tail.drop (if fraction.isEmpty then 0 else fraction.length + 1)
  guard (zone == ['Z'] || ((zone.head? == some '+' || zone.head? == some '-') && zone.length == 6))
  let date ← (Std.Time.DateTime.fromISO8601String (String.ofList (chars.take 19 ++ zone))).toOption
  return (date.toTimestamp.toSecondsSinceUnixEpoch.val, (String.ofList fraction).dropEndWhile (· == '0') |>.toString)

private def recordPeriodsDisjoint (a b : FactRec) : Bool := Id.run do
  let earlier (x y : Int × String) := x.1 < y.1 || (x.1 == y.1 && x.2 < y.2)
  let bounds (f : FactRec) := do
    let start ← f.recordedAt.bind recordInstant
    let stop ← f.supersededAt.mapM recordInstant
    guard (stop.all (fun t => earlier start t))
    return (start, stop)
  let some (sa, ea) := bounds a | return false
  let some (sb, eb) := bounds b | return false
  return ea.any (fun t => !earlier sb t) || eb.any (fun t => !earlier sa t)

def scopeUna : String :=
  "unique-name assumption (UNA: distinct entity keys denote distinct entities)"

/-- One detected cross-source conflict on a single-valued attribute or relation,
backed by a minimal Lean-verified rule set and proof certificate. -/
structure FactConflict where
  id : String
  /-- `"attribute"` or `"relation"` -/
  kind : String
  entityKey : String
  property : String
  cardinality : String
  left : FactRec
  right : FactRec
  scope : String := "this data"
  rules : Array RuleRec := #[]
  proofDepth : Nat := witnessDepth
  proof : Option Proof := none
  theorem_ : String := theoremProved
  deriving Inhabited

def FactConflict.leanName (fc : FactConflict) : String :=
  s!"fact_conflict_{fc.id}"

private def normFullwidthChar (c : Char) : Char :=
  let n := c.toNat
  if 0xFF10 ≤ n && n ≤ 0xFF19 then Char.ofNat (n - 0xFF10 + 0x30)
  else if n == 0xFF0D then '-'
  else if n == 0xFF0F then '/'
  else if n == 0xFF0E then '.'
  else if n == 0x3000 then ' '
  else if n == 0xFF34 || n == 0xFF54 then 'T'
  else c

private def padDatePart (s : String) (lo hi : Nat) : Option String :=
  if (s.length == 1 || s.length == 2) && s.all Char.isDigit then
    match s.toNat? with
    | some n =>
      if lo ≤ n && n ≤ hi then
        some (if s.length == 1 then "0" ++ s else s)
      else none
    | none => none
  else none

/-- Normalize an ISO-8601 date or timestamp (including fullwidth digits/separators,
`/` or `.` separators, and single-digit month/day) to a lexicographically comparable
`YYYY-MM-DD` bound (`isEnd = false` fills missing month/day with `01-01`,
`isEnd = true` fills with `12-31`). Non-ISO strings are returned trimmed. -/
def normDateBound (s : String) (isEnd : Bool) : String :=
  let t := trimWs (s.map normFullwidthChar)
  let datePart := ((t.splitOn "T").head!.splitOn " ").head!
  let normSep := datePart.map fun c => if c == '/' || c == '.' then '-' else c
  match normSep.splitOn "-" with
  | [y] =>
    if y.length == 4 && y.all Char.isDigit then
      if isEnd then s!"{y}-12-31" else s!"{y}-01-01"
    else t
  | [y, m] =>
    if y.length == 4 && y.all Char.isDigit then
      match padDatePart m 1 12 with
      | some m2 => if isEnd then s!"{y}-{m2}-31" else s!"{y}-{m2}-01"
      | none => t
    else t
  | y :: m :: d :: _ =>
    if y.length == 4 && y.all Char.isDigit then
      let dDigits := String.ofList (d.toList.takeWhile Char.isDigit)
      match padDatePart m 1 12, padDatePart dDigits 1 31 with
      | some m2, some d2 => s!"{y}-{m2}-{d2}"
      | _, _ => t
    else t
  | _ => t

/-- True when two validity intervals `[f1, u1]` and `[f2, u2]` may overlap.
Non-overlapping intervals (for example a past fact ending before a later fact
begins, or a handoff where `valid_until == valid_from`) return `false`. -/
def intervalsOverlap (f1 u1 f2 u2 : Option String) : Bool :=
  let s1 := f1.map (normDateBound · false)
  let e1 := u1.map (normDateBound · true)
  let s2 := f2.map (normDateBound · false)
  let e2 := u2.map (normDateBound · true)
  let samePoint := match s1, e1, s2, e2 with
    | some a, some b, some c, some d => a == b && b == c && c == d
    | _, _, _, _ => false
  if samePoint then true
  else
    let disjoint12 := match e1, s2 with
      | some e, some s => e ≤ s
      | _, _ => false
    let disjoint21 := match e2, s1 with
      | some e, some s => e ≤ s
      | _, _ => false
    !(disjoint12 || disjoint21)

def FactRec.sourceId (f : FactRec) : String :=
  if f.file.isEmpty then f.onto else s!"{f.onto}/{f.file}"

/-- Reachable superproperties from `start` along directed `subProp` edges,
recording the list of `RuleRec`s along a shortest path to each target. -/
private def propReach (adj : Std.HashMap Nat (Array (Nat × RuleRec))) (start : Nat) :
    Std.HashMap Nat (Array RuleRec) := Id.run do
  let mut seen : Std.HashMap Nat (Array RuleRec) := ({} : Std.HashMap Nat (Array RuleRec)).insert start #[]
  let mut queue : Array Nat := #[start]
  let mut qi := 0
  while qi < queue.size do
    let u := queue[qi]!
    qi := qi + 1
    let path := seen.getD u #[]
    for (v, rr) in adj.getD u #[] do
      if !seen.contains v then
        seen := seen.insert v (path.push rr)
        queue := queue.push v
  return seen

/-- Resolve a property term id for a `FactRec` if `propId` is absent. -/
private def resolveFactPropId (c : Ctx) (f : FactRec) : Option Nat :=
  match f.propId with
  | some pid => some pid
  | none =>
    let base := s!"urn:meta-ontology:{f.onto}/"
    let byUrn :=
      if f.kind == "attribute" then
        c.ws.sig.lookup (base ++ f.entityType ++ "." ++ f.prop)
      else
        c.ws.sig.lookup (base ++ f.prop)
    byUrn <|>
      (c.ws.ontos.find? (·.name == f.onto)).bind fun o =>
        o.terms.find? (fun i => nameKey (c.term i).name == nameKey (f.entityType ++ "." ++ f.prop) && (c.term i).kind.isProp) <|>
        o.terms.find? (fun i => nameKey (c.term i).name == nameKey f.prop && (c.term i).kind.isProp)

/-- Resolve the class term id for `(onto, entityType)`. -/
private def resolveClassId (c : Ctx) (onto entityType : String) : Option Nat :=
  c.ws.sig.lookup s!"urn:meta-ontology:{onto}/{entityType}" <|>
    (c.classesOf.getD onto {}).toArray.find? fun i =>
      nameKey (c.term i).name == nameKey entityType

/-- Check if two entity types `(o1, t1)` and `(o2, t2)` are aligned:
same ontology & type, same normalized type name across ontologies, connected by
a verified class mapping, or related by subclass inheritance (`c1 ⊑ c2` or `c2 ⊑ c1`). -/
private def entityTypesAligned (a : Analysis)
    (alignedPairs : Std.HashSet (String × String × String × String))
    (o1 t1 o2 t2 : String) (c1? c2? : Option Nat) : Bool :=
  let k1 := nameKey t1
  let k2 := nameKey t2
  if k1 == k2 then true
  else if alignedPairs.contains (o1, k1, o2, k2) || alignedPairs.contains (o2, k2, o1, k1) then true
  else if o1 == o2 then
    match c1?, c2? with
    | some c1, some c2 =>
      (a.ctx.aloneCloseOf c1).contains (3 * c2) ||
      (a.ctx.aloneCloseOf c2).contains (3 * c1)
    | _, _ => false
  else false

/-- Find a functional or `maxCard ≤ 1` justification for superproperty `q`
acting on subject individual `subjInd` with optional known classes `subjClasses`. -/
private def funcJustFor (a : Analysis) (q : Nat) (subjInd : Nat) (subjClasses : Array (Nat × String))
    (f1 f2 : FactRec) (p1 p2 : Nat) : Option (Array RuleRec × String) := Id.run do
  -- 1. Schema `Rule.func q`
  if let some ri := a.kb.funcP.get? q then
    return some (#[a.kb.rules[ri]!], "functional")
  -- 2. Schema `Rule.maxCard cls q m` (`m ≤ 1`)
  for rr in a.kb.rules do
    if let .maxCard cls q' m := rr.rule then
      if q' == q && m ≤ 1 then
        -- Check if `dom q cls` exists in KB (automatic from edge/attr)
        let mut domRule? : Option RuleRec := none
        for dr in a.kb.rules do
          if dr.rule == .dom q cls then
            domRule? := some dr
            break
        if let some dr := domRule? then
          return some (#[rr, dr], if !f1.cardinality.isEmpty then f1.cardinality else if !f2.cardinality.isEmpty then f2.cardinality else "functional")
        -- Otherwise check if one of `subjClasses` is a subclass of `cls`
        for (sc, scOnto) in subjClasses do
          let S := a.kb.close (hyp [3 * sc])
          if S.contains (3 * cls) then
            let path := (pathRules a.kb S (3 * cls)).map (a.kb.rules[·]!)
            return some (#[rr, ⟨.isA subjInd sc, s!"data of {scOnto}"⟩] ++ path,
              if !f1.cardinality.isEmpty then f1.cardinality else if !f2.cardinality.isEmpty then f2.cardinality else "functional")
  -- 3. Fact-level `singleValued` declaration on `f1` (if `q == p1`) or `f2` (if `q == p2`)
  if q == p1 && f1.singleValued then
    let card := if !f1.cardinality.isEmpty then f1.cardinality else "functional"
    return some (#[⟨.func p1, s!"{f1.onto} schema ({card})"⟩], card)
  if q == p2 && f2.singleValued then
    let card := if !f2.cardinality.isEmpty then f2.cardinality else "functional"
    return some (#[⟨.func p2, s!"{f2.onto} schema ({card})"⟩], card)
  return none

/-- Build OWA distinctness rules for two relation target individuals `obj1`, `obj2`
if already entailed by `a.kb` (`diffInd` or `disj` classes); otherwise return `none`. -/
private def owaDistinctRules (a : Analysis) (obj1 obj2 : Nat) : Option (Array RuleRec) := Id.run do
  if let some ri := a.kb.diffIndMap.get? (obj1, obj2) then
    return some #[a.kb.rules[ri]!]
  let S1 := a.kb.close (a.kb.indSeeds.getD obj1 #[])
  let S2 := a.kb.close (a.kb.indSeeds.getD obj2 #[])
  for c1 in classAtoms S1 do
    for (c2, ri) in a.kb.disj.getD c1 #[] do
      if S2.contains (3 * c2) then
        let p1 := (pathRules a.kb S1 (3 * c1)).map (a.kb.rules[·]!)
        let p2 := (pathRules a.kb S2 (3 * c2)).map (a.kb.rules[·]!)
        return some (#[a.kb.rules[ri]!] ++ p1 ++ p2)
  return none

/-- Detect cross-source instance fact conflicts across all loaded `property_graph`
facts, respecting verified `same`/`narrower`/`broader` property mappings,
schema `func`/`maxCard 1` rules, entity-type alignment, and temporal validity.
Every reported conflict is minimized and proved in Lean (`Claim.incons`). -/
def detectFactConflicts (a : Analysis) : Array FactConflict := Id.run do
  let c := a.ctx
  -- 1. Build directed `subProp` adjacency graph from schema rules and verified property mappings.
  let mut subPropAdj : Std.HashMap Nat (Array (Nat × RuleRec)) := {}
  let addEdge (m : Std.HashMap Nat (Array (Nat × RuleRec))) (p q : Nat) (rr : RuleRec) :=
    m.insert p ((m.getD p #[]).push (q, rr))
  for rr in a.kb.rules do
    if let .subProp p q := rr.rule then
      subPropAdj := addEdge subPropAdj p q rr
  -- Collect verified class alignments and property mappings from `a.decisions`.
  let mut alignedTypes : Std.HashSet (String × String × String × String) := {}
  for d in a.decisions do
    let accepted := d.rel.isSome && d.status != .conflict && d.status != .discarded &&
      (d.status == .matched || d.status == .difference || d.cand.human || d.cand.declaredBoth c)
    if !accepted then continue
    let tx := c.term d.cand.src
    let ty := c.term d.cand.dst
    if tx.kind.isProp && ty.kind.isProp then
      let rel := d.rel.get!
      let mSrc := s!"mapping {c.label d.cand.src} {rel.name} {c.label d.cand.dst}"
      match rel with
      | .same =>
        subPropAdj := addEdge subPropAdj d.cand.src d.cand.dst ⟨.subProp d.cand.src d.cand.dst, mSrc⟩
        subPropAdj := addEdge subPropAdj d.cand.dst d.cand.src ⟨.subProp d.cand.dst d.cand.src, mSrc⟩
      | .narrower =>
        subPropAdj := addEdge subPropAdj d.cand.src d.cand.dst ⟨.subProp d.cand.src d.cand.dst, mSrc⟩
      | .broader =>
        subPropAdj := addEdge subPropAdj d.cand.dst d.cand.src ⟨.subProp d.cand.dst d.cand.src, mSrc⟩
      | _ => pure ()
    else if tx.kind.isClass && ty.kind.isClass then
      let rel := d.rel.get!
      if rel == .same || rel == .narrower || rel == .broader || rel == .overlaps then
        let nonTrivial := d.cand.human || !d.cand.declaredBy.isEmpty ||
          d.cand.sources.contains "ai" || d.cand.data.both ≥ 2
        if nonTrivial && !tx.onto.isEmpty && !ty.onto.isEmpty then
          alignedTypes := alignedTypes.insert (tx.onto, nameKey tx.name, ty.onto, nameKey ty.name)
  -- 2. Group all facts by `(entityMatch, kind)` — never by bare local property name!
  let mut groups : Std.HashMap (String × String) (Array FactRec) := {}
  for o in c.ws.ontos do
    for f in o.facts do
      if f.entityMatch.isEmpty then continue
      let gk := (f.entityMatch, f.kind)
      groups := groups.insert gk ((groups.getD gk #[]).push f)
  -- 3. Check pairs within each `(entityMatch, kind)` group.
  let mut seen : Std.HashSet String := {}
  let mut out : Array FactConflict := #[]
  let baseFreshInd := c.ws.sig.indNames.size + 1000
  for (_, fs) in groups.toArray do
    if fs.size < 2 then continue
    for i in [0:fs.size] do
      for j in [i + 1 : fs.size] do
        let f1 := fs[i]!
        let f2 := fs[j]!
        if f1.sourceId == f2.sourceId then continue
        if f1.valueMatch == f2.valueMatch || f1.value == f2.value then continue
        if recordPeriodsDisjoint f1 f2 then continue
        if !intervalsOverlap f1.validFrom f1.validUntil f2.validFrom f2.validUntil then continue
        let k1 := s!"{f1.sourceId}|{f1.prop}|{f1.value}|{f1.entityType}"
        let k2 := s!"{f2.sourceId}|{f2.prop}|{f2.value}|{f2.entityType}"
        let (left, right) := if k1 ≤ k2 then (f1, f2) else (f2, f1)
        let some p1 := resolveFactPropId c left | continue
        let some p2 := resolveFactPropId c right | continue
        -- Determine subject individual id and known subject classes
        let subjInd := (c.ws.sig.inds.get? s!"key:{left.entityKey}").orElse
          (fun _ => c.ws.sig.inds.get? s!"key:{right.entityKey}") |>.getD baseFreshInd
        let mut subjClasses : Array (Nat × String) := #[]
        let c1? := resolveClassId c left.onto left.entityType
        let c2? := resolveClassId c right.onto right.entityType
        if let some c1 := c1? then
          subjClasses := subjClasses.push (c1, left.onto)
        if let some c2 := c2? then
          subjClasses := subjClasses.push (c2, right.onto)
        -- Build effective `subProp` adjacency for this pair:
        -- include same-name alignment ONLY if the two entity types are aligned.
        let mut pairAdj := subPropAdj
        if p1 != p2 && nameKey left.prop == nameKey right.prop &&
            entityTypesAligned a alignedTypes left.onto left.entityType right.onto right.entityType c1? c2? then
          let alignSrc := s!"aligned property {left.prop} ({left.onto}, {right.onto})"
          pairAdj := addEdge pairAdj p1 p2 ⟨.subProp p1 p2, alignSrc⟩
          pairAdj := addEdge pairAdj p2 p1 ⟨.subProp p2 p1, alignSrc⟩
        let reach1 := propReach pairAdj p1
        let reach2 := propReach pairAdj p2
        -- Find a common superproperty `q ∈ reach1 ∩ reach2` that is functional / `maxCard ≤ 1`.
        let commonProps := (reach1.toArray.filterMap fun (q, _) =>
          if reach2.contains q then some q else none).qsort (· < ·)
        let mut chosen : Option (Nat × Array RuleRec × Array RuleRec × Array RuleRec × String) := none
        for q in commonProps do
          if let some (fRules, card) := funcJustFor a q subjInd subjClasses left right p1 p2 then
            chosen := some (q, reach1.getD q #[], reach2.getD q #[], fRules, card)
            break
        let some (_, path1, path2, funcRules, card) := chosen | continue
        let id := shortHash s!"{left.kind}|{left.entityMatch}|{left.sourceId}|{left.prop}|{left.value}|{right.sourceId}|{right.prop}|{right.value}"
        if seen.contains id then continue
        -- Construct the logical rule set for Lean proof of `Claim.incons`
        let mut candRules : Array RuleRec := funcRules ++ path1 ++ path2
        let mut scope := "this data"
        if left.kind == "attribute" then
          candRules := candRules.push ⟨.attr p1 subjInd left.value, s!"data of {left.sourceId}"⟩
          candRules := candRules.push ⟨.attr p2 subjInd right.value, s!"data of {right.sourceId}"⟩
        else
          let obj1 := (c.ws.sig.inds.get? s!"key:{left.value}").getD (baseFreshInd + 1)
          let obj2Raw := (c.ws.sig.inds.get? s!"key:{right.value}").getD (baseFreshInd + 2)
          let obj2 := if obj2Raw == obj1 then baseFreshInd + 3 else obj2Raw
          candRules := candRules.push ⟨.edge p1 subjInd obj1, s!"data of {left.sourceId}"⟩
          candRules := candRules.push ⟨.edge p2 subjInd obj2, s!"data of {right.sourceId}"⟩
          match owaDistinctRules a obj1 obj2 with
          | some owaRules =>
            candRules := candRules ++ owaRules
            scope := "this data"
          | none =>
            candRules := candRules.push ⟨.diffInd obj1 obj2, scopeUna⟩
            scope := scopeUna
        -- Minimize and prove `Claim.incons` using Lean prover / judge
        let proofRes : Option (Array RuleRec × Option Proof × Nat × String) :=
          match minimizeWithProver candRules .incons with
          | some (minRs, pf) => some (minRs, some pf, witnessDepth, theoremCheckProof)
          | none =>
            match minimizeWithDepth candRules .incons with
            | some (minRs, d) =>
              some (minRs, none, d, if d == witnessDepth then theoremProved else theoremProvedWith)
            | none => none
        let some (minRules, pf?, pfDepth, thm) := proofRes | continue
        seen := seen.insert id
        let propLabel := if left.prop == right.prop then left.prop else s!"{left.prop} / {right.prop}"
        out := out.push {
          id := id,
          kind := left.kind,
          entityKey := left.entityKey,
          property := propLabel,
          cardinality := card,
          left := left,
          right := right,
          scope := scope,
          rules := minRules,
          proofDepth := pfDepth,
          proof := pf?,
          theorem_ := thm }
  return out.qsort fun x y =>
    let kx := s!"{x.entityKey}|{x.kind}|{x.property}|{x.left.sourceId}|{x.right.sourceId}|{x.left.value}|{x.right.value}"
    let ky := s!"{y.entityKey}|{y.kind}|{y.property}|{y.left.sourceId}|{y.right.sourceId}|{y.left.value}|{y.right.value}"
    kx < ky

end MetaOntology
