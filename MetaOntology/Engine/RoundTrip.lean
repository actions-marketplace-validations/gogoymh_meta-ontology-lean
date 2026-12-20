import MetaOntology.Engine.Conversion
import MetaOntology.Engine.Concepts
import MetaOntology.Engine.Export

/-!
# Round trip of our own exports

`meta-ontology roundtrip <folder>` runs every `export --to ...` target on a
workspace, reads each export back with our own readers, and compares the rules
that come back with the original's:

- **`ontology-anything`**: the exported schema is read back by the
  `property_graph` reader. An Ontology Anything schema names terms, not IRIs,
  so the comparison is by name: each original rule is written over the names
  the export uses. Every original rule of a kind the export carries must follow
  from what comes back (judged as in `conversion`), and every rule that comes
  back over original names must follow from the original. The export lists what
  it does not carry (`not_exported`): kinds an Ontology Anything schema has no
  place for, relations whose domains or ranges are several classes (written as
  `*`), and characteristics of properties without a relation type. A rule lost
  without being listed there is a **silent loss**, and the round trip fails.
- **`auto-ontology-mcp`**: the exported `term_relations` are read back and must
  give exactly the proved mappings of the report (same, narrower, broader,
  overlaps, disjoint), none lost, none added.
-/

namespace MetaOntology

namespace RoundTrip

open Lean Conversion

/-- One original rule that did not come back. -/
structure Lost where
  kind : String
  text : String
  declared : Option String
  deriving Inhabited

structure Result where
  target : String
  compared : Nat := 0
  carried : Nat := 0
  lost : Array Lost := #[]
  added : Array String := #[]
  notCarried : Array (String × Nat) := #[]
  undecided : Nat := 0
  note : String := ""
  deriving Inhabited

def Result.silent (r : Result) : Array Lost := r.lost.filter (·.declared.isNone)
def Result.ok (r : Result) : Bool := r.silent.isEmpty && r.added.isEmpty

def Result.toJson (r : Result) : Json := Json.mkObj [
  ("target", Json.str r.target), ("ok", Json.bool r.ok),
  ("compared", Lean.toJson r.compared), ("carried", Lean.toJson r.carried),
  ("lost_declared", Lean.toJson (r.lost.size - r.silent.size)),
  ("lost_silently", Json.arr (r.silent.map fun l => Json.mkObj [("kind", Json.str l.kind), ("rule", Json.str l.text)])),
  ("added", Json.arr (r.added.map Json.str)),
  ("undecided", Lean.toJson r.undecided),
  ("not_carried", Json.mkObj (r.notCarried.toList.map fun (k, n) => (k, Lean.toJson n))),
  ("lost", Json.arr (r.lost.map fun l => Json.mkObj ([("kind", Json.str l.kind), ("rule", Json.str l.text)] ++
    match l.declared with | some w => [("declared", Json.str w)] | none => []))),
  ("note", Json.str r.note)]

/-- The properties a rule is about (a relation's characteristics, domain, range, key). -/
def propsOf : Rule → List Nat
  | .dom p _ | .rng p _ | .irrefl p | .symm p | .trans p | .refl p | .self _ p | .selfRev _ p => [p]
  | .inv p q | .disjProp p q => [p, q]
  | .chain p q r => [p, q, r]
  | .key _ p => [p]
  | _ => []

/-- The last segment of a dotted name: `customer.email` is the column `email`. -/
def shortName (s : String) : String := (s.splitOn ".").getLast!

/-- Read the Ontology Anything export back and compare it with the original. -/
def ontologyAnything (a : Analysis) (export_ : Json) : Result := Id.run do
  let c := a.ctx
  let g0 := c.ws.sig
  let schema := export_.getObjValD "ontology_anything_schema"
  let declared := export_.getObjValD "not_exported"
  let carries := (jArr declared "carries").filterMap (·.getStr?.toOption)
  let wild := (jArr declared "written_as_any").filterMap (·.getStr?.toOption)
  let untyped := (jArr declared "without_relation_type").filterMap (·.getStr?.toOption)
  let oneSided := (jArr declared "domain_or_range_only").filterMap (·.getStr?.toOption)
  let notCarried := match declared.getObjValD "not_carried" with
    | .obj kv => kv.toArray.map fun (k, v) => (k, (v.getNat?.toOption).getD 0)
    | _ => #[]
  let rts := jArr schema "relation_types"
  let typedRels : Std.HashSet String := rts.foldl (fun s rt =>
    let n := (jStr rt "name").getD ""
    if n.isEmpty then s else s.insert n) {}
  let schemaParents : Std.HashMap String String := rts.foldl (fun m rt =>
    match jStr rt "name", jStr rt "subclass_of" with
    | some child, some parent => m.insert child parent
    | _, _ => m) {}
  -- read the export back in the same signature, as its own ontology
  let (g1, on) := readPropertyGraph g0 "export" (Json.mkObj [("schema", schema)])
  let back := on.rules.map (·.rule)
  -- the export's terms by name; an original term goes to the export term of its name
  let mut byName : Std.HashMap (String × Bool) Nat := {}
  for t in on.terms do
    let ti := g1.term t
    byName := byName.insert (nameKey ti.name, ti.kind.isClass) t
  let toExport (i : Nat) : Option Nat :=
    let ti := g1.term i
    byName.get? (nameKey ti.name, ti.kind.isClass) <|> byName.get? (nameKey (shortName ti.name), ti.kind.isClass)
  let aux := g1.isAux
  let mut relParents : Std.HashMap String (Array String) := {}
  for o in c.ws.ontos do
    for rr in o.rules do
      if let .subProp p q := rr.rule then
        if !aux p && !aux q then
          let child := (g1.term p).name.trimAscii.toString
          let parent := (g1.term q).name.trimAscii.toString
          if typedRels.contains child && typedRels.contains parent && child != parent then
            let ps := relParents.getD child #[]
            if !ps.contains parent then
              relParents := relParents.insert child (ps.push parent)
  let declaredSubProp := (notCarried.find? (·.1 == "subProp")).map (·.2) |>.getD 0
  let whyOf (onto : String) (r : Rule) : Option String :=
    let k := ruleKind r
    let propNames := (propsOf r).map fun p => (g1.term p).name.trimAscii.toString
    match r with
    | .subProp p q =>
      let child := (g1.term p).name.trimAscii.toString
      let parent := (g1.term q).name.trimAscii.toString
      if !typedRels.contains child || !typedRels.contains parent then
        some "a property of the subproperty rule has no relation type"
      else if (relParents.getD child #[]).size > 1 && schemaParents.get? child != some parent then
        some "the relation has more than one superproperty; a relation type carries at most one subclass_of"
      else none
    | _ =>
      if (k == "dom" || k == "rng") && propNames.any (fun n => oneSided.contains s!"{onto}:{n}") then
        some "its ontology gives the property a domain or a range only; a relation type needs both"
      else if (k == "dom" || k == "rng") && propNames.any wild.contains then
        some "the relation's domains or ranges are several classes, written as *"
      else if k != "key" && propNames.any untyped.contains then some "the property has no relation type"
      else none
  let mut origMapped : Array Rule := #[]
  let mut origOf : Array (Rule × Rule × Option String) := #[]
  let mut lost : Array Lost := #[]
  let mut subPropUsed := 0
  let takeDeclared (k : String) (w : Option String) (used : Nat) : Option String × Nat :=
    if k != "subProp" then (w, used)
    else match w with
      | some msg => if used < declaredSubProp then (some msg, used + 1) else (none, used)
      | none => (none, used)
  let mut compared := 0
  let mut seen : Std.HashSet Rule := {}
  for o in c.ws.ontos do
    for rr in o.rules do
      let r := rr.rule
      let k := ruleKind r
      if !carries.contains k || k == "diffInd" then continue
      if r.terms.any aux then continue
      let why := whyOf o.name r
      match r.terms.mapM toExport with
      | some ids =>
        let m := mapTerms (fun i => ids.getD (r.terms.idxOf i) i) r
        compared := compared + 1
        if !seen.contains m then
          seen := seen.insert m
          origMapped := origMapped.push m
          origOf := origOf.push (m, r, why)
      | none =>
        compared := compared + 1
        let fallback := why <|> (if k == "key" then none else some "a term of the rule has no name in the export")
        let (decl, used') := takeDeclared k fallback subPropUsed
        subPropUsed := used'
        lost := lost.push { kind := k, text := ruleSentence g1 #[] aux r, declared := decl }
  -- every original rule in scope follows from what came back
  -- a rule that comes back word for word is carried; only the others are judged
  let backSet : Std.HashSet Rule := back.foldl (·.insert ·) {}
  let same := origMapped.filter backSet.contains
  let (g2, rowsO) := compareSide g1 "original" (origMapped.filter (!backSet.contains ·)) origMapped back aux 0
  let mut carried := same.size
  let mut undecided := 0
  for row in rowsO do
    match row.status with
    | "preserved" => carried := carried + 1
    | "undecided" => undecided := undecided + 1
    | _ =>
      let (orig, why) := match origOf.find? (·.1 == row.rule) with
        | some (_, o, w) => (o, w)
        | none => (row.rule, none)
      let k := ruleKind orig
      let (decl, used') := takeDeclared k why subPropUsed
      subPropUsed := used'
      lost := lost.push { kind := k, text := ruleSentence g2 #[] aux orig, declared := decl }
  -- every rule that came back over original names follows from the original
  let origTerms : Std.HashSet Nat := origMapped.foldl (fun s r => r.terms.foldl (·.insert ·) s) {}
  let backOrig := back.filter fun r => !r.terms.isEmpty && r.terms.all origTerms.contains
  let origSet : Std.HashSet Rule := origMapped.foldl (·.insert ·) {}
  let (_, rowsB) := compareSide g2 "converted" (backOrig.filter (!origSet.contains ·)) backOrig origMapped aux 100000
  let added := rowsB.filter (·.status == "added") |>.map fun row => ruleSentence g2 #[] aux row.rule
  let _ := compared
  return { target := "ontology-anything", compared := carried + lost.size + undecided, carried, lost, added, notCarried, undecided,
           note := s!"{on.terms.size} terms and {back.size} rules read back from {(jArr schema "entity_types").size} entity types, {(jArr schema "relation_types").size} relation types, {(jArr schema "constraints").size} constraints" }

/-- The relation a proved mapping states, as `(from, verb, to)` over report labels. -/
def mappingTriple (m : Json) : Option (String × String × String) := do
  let st ← jStr m "status"
  if st != "match" && st != "difference" then none
  let src ← jStr m "source"
  let dst ← jStr m "target"
  match (← jStr m "relation") with
  | "same" => some (src, "same_as", dst)
  | "narrower" => some (src, "is_a", dst)
  | "broader" => some (dst, "is_a", src)
  | "overlaps" => some (src, "overlaps", dst)
  | "disjoint" => some (src, "disjoint_with", dst)
  | _ => none

/-- Read the Auto Ontology MCP export back: its term relations must be exactly the proved mappings. -/
def autoOntologyMcp (report export_ : Json) : Result := Id.run do
  let want := (jArr report "mappings").filterMap mappingTriple
  let labels := want.foldl (fun (s : Array String) (a, _, b) => (if s.contains a then s else s.push a) |> fun s => if s.contains b then s else s.push b) #[]
  -- a plain name is the one label of that name; a qualified one is itself
  let resolve (n : String) : String :=
    if labels.contains n then n
    else match labels.filter (fun l => plainName l == n) with
      | #[l] => l
      | _ => n
  let got := (jArr export_ "term_relations").filterMap fun t => do
    pure (resolve (← jStr t "name"), ← jStr t "relation", resolve (← jStr t "target"))
  let key (x : String × String × String) : String :=
    if x.2.1 == "same_as" || x.2.1 == "overlaps" || x.2.1 == "disjoint_with" then
      let (a, b) := if x.1 ≤ x.2.2 then (x.1, x.2.2) else (x.2.2, x.1)
      s!"{a} {x.2.1} {b}"
    else s!"{x.1} {x.2.1} {x.2.2}"
  let gotK : Std.HashSet String := got.foldl (fun s x => s.insert (key x)) {}
  let wantK : Std.HashSet String := want.foldl (fun s x => s.insert (key x)) {}
  let lost := want.filter (fun x => !gotK.contains (key x)) |>.map fun x =>
    ({ kind := x.2.1, text := key x, declared := none } : Lost)
  let added := got.filter (fun x => !wantK.contains (key x)) |>.map key
  return { target := "auto-ontology-mcp", compared := want.size, carried := want.size - lost.size, lost, added,
           note := s!"{got.size} term relations read back for {want.size} proved mappings" }

end RoundTrip

end MetaOntology
