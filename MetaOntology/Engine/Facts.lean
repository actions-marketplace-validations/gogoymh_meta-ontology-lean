import MetaOntology.Engine.Run

/-!
# Cross-source instance fact conflict detection

Detects ABox-level conflicts when multiple `property_graph` sources describe
the same entity (matched by its key values) with different values for a
single-valued (`functional`, `one_to_one`, `many_to_one`) attribute or relation.

Temporal facts carrying `valid_from` or `valid_until` whose validity intervals
do not overlap are treated as temporal differences rather than conflicts.
-/

namespace MetaOntology

/-- One detected cross-source conflict on a single-valued attribute or relation. -/
structure FactConflict where
  id : String
  /-- `"attribute"` or `"relation"` -/
  kind : String
  entityKey : String
  property : String
  cardinality : String
  left : FactRec
  right : FactRec
  deriving Inhabited, Repr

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

private def localPropName (termName : String) : String :=
  (termName.splitOn ".").getLast!

private def ufFind (m : Std.HashMap String String) (x : String) : String := Id.run do
  let mut cur := x
  for _ in [0:1000] do
    let p := m.getD cur cur
    if p == cur then break
    cur := p
  return cur

private def ufUnion (m : Std.HashMap String String) (a b : String) : Std.HashMap String String :=
  let ra := ufFind m a
  let rb := ufFind m b
  if ra == rb then m else m.insert (max ra rb) (min ra rb)

/-- Detect cross-source instance fact conflicts across all loaded `property_graph`
facts, respecting accepted `same` property/relation mappings and temporal validity. -/
def detectFactConflicts (a : Analysis) : Array FactConflict := Id.run do
  let c := a.ctx
  -- Unify predicate keys for properties/relations mapped as `same`.
  let mut uf : Std.HashMap String String := {}
  for d in a.decisions do
    let isSame := d.rel == some .same &&
      (d.status == .matched || d.status == .difference || d.cand.human || d.cand.declaredBoth c)
    if !isSame then continue
    let tx := c.term d.cand.src
    let ty := c.term d.cand.dst
    if tx.kind == .data && ty.kind == .data then
      uf := ufUnion uf s!"attribute:{nameKey (localPropName tx.name)}" s!"attribute:{nameKey (localPropName ty.name)}"
    else if tx.kind == .prop && ty.kind == .prop then
      uf := ufUnion uf s!"relation:{nameKey (localPropName tx.name)}" s!"relation:{nameKey (localPropName ty.name)}"
  -- Group all facts by (entityMatch, canonical predicate key).
  let mut groups : Std.HashMap (String × String) (Array FactRec) := {}
  for o in c.ws.ontos do
    for f in o.facts do
      if f.entityMatch.isEmpty then continue
      let pk := ufFind uf s!"{f.kind}:{nameKey f.prop}"
      let gk := (f.entityMatch, pk)
      groups := groups.insert gk ((groups.getD gk #[]).push f)
  let mut seen : Std.HashSet String := {}
  let mut out : Array FactConflict := #[]
  for (_, fs) in groups.toArray do
    if fs.size < 2 then continue
    for i in [0:fs.size] do
      for j in [i + 1:fs.size] do
        let f1 := fs[i]!
        let f2 := fs[j]!
        if !(f1.singleValued || f2.singleValued) then continue
        if f1.sourceId == f2.sourceId then continue
        if f1.valueMatch == f2.valueMatch || f1.value == f2.value then continue
        if !intervalsOverlap f1.validFrom f1.validUntil f2.validFrom f2.validUntil then continue
        let k1 := s!"{f1.sourceId}|{f1.prop}|{f1.value}|{f1.entityType}"
        let k2 := s!"{f2.sourceId}|{f2.prop}|{f2.value}|{f2.entityType}"
        let (left, right) := if k1 ≤ k2 then (f1, f2) else (f2, f1)
        let id := shortHash s!"{left.kind}|{left.entityMatch}|{left.sourceId}|{left.prop}|{left.value}|{right.sourceId}|{right.prop}|{right.value}"
        if seen.contains id then continue
        seen := seen.insert id
        let card := if !left.cardinality.isEmpty then left.cardinality
          else if !right.cardinality.isEmpty then right.cardinality
          else "functional"
        let propLabel := if left.prop == right.prop then left.prop else s!"{left.prop} / {right.prop}"
        out := out.push {
          id := id,
          kind := left.kind,
          entityKey := left.entityKey,
          property := propLabel,
          cardinality := card,
          left := left,
          right := right }
  return out.qsort fun x y =>
    let kx := s!"{x.entityKey}|{x.kind}|{x.property}|{x.left.sourceId}|{x.right.sourceId}|{x.left.value}|{x.right.value}"
    let ky := s!"{y.entityKey}|{y.kind}|{y.property}|{y.left.sourceId}|{y.right.sourceId}|{y.left.value}|{y.right.value}"
    kx < ky

end MetaOntology
