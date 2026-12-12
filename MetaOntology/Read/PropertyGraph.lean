import MetaOntology.Read.Rdf

/-!
# Ontology Anything `property_graph` output

Reads the schema (types, properties, relations, keys, cardinality, enums,
constraints, `iri`, `same_as`) and the facts. Things are identified by the
values of their type's keys, never by the output's ids, which differ between
groups for the same thing.

An `iri` counts as the group's declaration only when the output says the user
wrote it (`"iri_source": "user"` or `"declared"`); otherwise it is a candidate
derived from the type name.
-/

namespace MetaOntology

open Lean

def jsonText (j : Json) : String :=
  match j with
  | .str s => s
  | .null => ""
  | other => other.compress

/-- How `iri` values were written. -/
def iriDeclared (t : Json) : Bool :=
  match jStr t "iri_source" <|> jStr t "iri_provenance" with
  | some s => s == "user" || s == "declared" || s == "schema"
  | none => false

/-- The auto-ontology-mcp table and columns a type entry names (contract 1.1). -/
def storeOf (t : Json) : String × List (String × String) :=
  let a := t.getObjValD "auto_ontology_mcp"
  let cols := match a.getObjValD "columns" with
    | .obj kvs => kvs.toArray.toList.filterMap fun (k, v) => match v with | .str c => some (k, c) | _ => none
    | _ => []
  ((jStr a "table").getD "", cols)

/-- A name as held facts and entities are matched: case, runs of white space,
`.,;:` at either end and a leading title (Dr, Mr, Mrs, Ms, Prof, Professor)
do not count. -/
def heldNameKey (s : String) : String := Id.run do
  let mut cs : List Char := []
  let mut space := false
  for ch in s.toList do
    if ch.isWhitespace then space := true
    else
      if space && !cs.isEmpty then cs := ' ' :: cs
      space := false
      cs := ch :: cs
  let punct (ch : Char) : Bool := ch == '.' || ch == ',' || ch == ';' || ch == ':'
  let ls := ((cs.dropWhile punct).reverse.dropWhile punct).map Char.toLower
  for t in ["professor", "prof", "mrs", "mr", "ms", "dr"] do
    let tl := t.toList
    if ls.take tl.length == tl then
      let rest := ls.drop tl.length
      let rest := if rest.head? == some '.' then rest.drop 1 else rest
      if rest.head? == some ' ' then return String.ofList (rest.drop 1)
  return String.ofList ls

/-- Read a `property_graph` output. With `typeMap` (type name to an existing
class id) only the facts are read and the rules come from the source file. -/
def readPropertyGraph (g0 : Sig) (name : String) (j : Json)
    (typeMap : Option (String → Option Nat) := none) (file : String := "") : Sig × Onto := Id.run do
  let mut g := g0
  let schema := j.getObjValD "schema"
  let base := s!"urn:meta-ontology:{name}/"
  let mut o : Onto := { name := name, style := "property_graph" }
  let mut rules : Array RuleRec := #[]
  let mut unread : Array String := #[]
  let mut decls : Array Decl := #[]
  let factsOnly := typeMap.isSome
  let mut typeIds : Std.HashMap String Nat := {}
  let mut keysOf : Std.HashMap String (Array String) := {}
  let mut parentOf : Std.HashMap String String := {}
  let types := jArr schema "entity_types"
  for t in types do
    let tn := (jStr t "name").getD ""
    if tn == "" then continue
    keysOf := keysOf.insert tn (jStrs t "keys")
    if let some p := jStr t "subclass_of" then parentOf := parentOf.insert tn p
    let (st, sc) := storeOf t
    match typeMap with
    | some f =>
      match f tn with
      | some i =>
        typeIds := typeIds.insert tn i
        if st != "" then g := g.setTerm i fun x => { x with store := st, storeCols := sc }
      | none => unread := unread.push s!"{tn}: type not found in the source file"
    | none =>
      let (g', i) := g.termId (base ++ tn) name tn
      g := g'
      let tx := (jStr t "description").getD ""
      g := g.setTerm i fun x => { x with onto := name, kind := .cls, text := tx, store := st, storeCols := sc }
      typeIds := typeIds.insert tn i
      o := { o with terms := o.terms.push i }
  let propId (g : Sig) (tn pn : String) : Sig × Nat := g.termId (base ++ tn ++ "." ++ pn) name (tn ++ "." ++ pn)
  if !factsOnly then
    for t in types do
      let tn := (jStr t "name").getD ""
      let some tid := typeIds.get? tn | continue
      if let some p := jStr t "subclass_of" then
        match typeIds.get? p with
        | some pid => rules := rules.push ⟨.sub tid pid, name⟩
        | none => decls := decls.push { src := tid, dstIri := p, rel := .narrower, declBy := name }
      if let some iri := jStr t "iri" then
        decls := decls.push { src := tid, dstIri := iri, rel := .same, declBy := name, declared := iriDeclared t, viaIri := true }
      for s in jStrs t "same_as" do
        decls := decls.push { src := tid, dstIri := s, rel := .same, declBy := name }
      for d in jStrs t "disjoint_with" do
        match typeIds.get? d with
        | some did => rules := rules.push ⟨.disj tid did, name⟩
        | none => unread := unread.push s!"{tn}: disjoint with {d}, which is not a type of the schema"
      match t.getObjValD "properties" with
      | .obj kvs =>
        for (pn, pv) in kvs.toArray.qsort (fun a b => a.1 < b.1) do
          let (g', pid) := propId g tn pn
          g := g'
          let tx := (jStr pv "description").getD ""
          g := g.setTerm pid fun x => { x with onto := name, kind := .data, text := tx }
          o := { o with terms := o.terms.push pid }
          rules := rules.push ⟨.dom pid tid, name⟩
          if jBool pv "required" == some true then rules := rules.push ⟨.minCard tid pid 1, name⟩
          let ev := jStrs pv "enum_values"
          if !ev.isEmpty then rules := rules.push ⟨.enum pid ev.toList, name⟩
          if let some u := jStr pv "unit" then rules := rules.push ⟨.unit pid u, name⟩
      | _ => pure ()
      for k in jStrs t "keys" do
        let (g', pid) := propId g tn k
        g := g'
        rules := rules.push ⟨.key tid pid, name⟩
    for r in jArr schema "relation_types" do
      let rn := (jStr r "name").getD ""
      if rn == "" then continue
      let (g', rid) := g.termId (base ++ rn) name rn
      g := g'
      let tx := (jStr r "description").getD ""
      g := g.setTerm rid fun x => { x with onto := name, kind := .prop, text := tx }
      o := { o with terms := o.terms.push rid }
      let src := (jStr r "source").getD ""
      let tgt := (jStr r "target").getD ""
      if let some s := typeIds.get? src then rules := rules.push ⟨.dom rid s, name⟩
      if let some t := typeIds.get? tgt then rules := rules.push ⟨.rng rid t, name⟩
      match jStr r "cardinality", typeIds.get? src with
      | some "one_to_one", some s =>
        rules := rules.push ⟨.maxCard s rid 1, name⟩
        unread := unread.push s!"{rn}: each {tgt} has at most one {src}"
      | some "many_to_one", some s => rules := rules.push ⟨.maxCard s rid 1, name⟩
      | some "one_to_many", _ => unread := unread.push s!"{rn}: each {tgt} has at most one {src}"
      | _, _ => pure ()
      if let some iri := jStr r "iri" then
        decls := decls.push { src := rid, dstIri := iri, rel := .same, declBy := name, declared := iriDeclared r, viaIri := true }
    for c in jArr schema "constraints" do
      let kind := (jStr c "kind").getD ""
      let target := (jStr c "target").getD ""
      match kind, target.splitOn "." with
      | "unique", [tn, pn] =>
        match typeIds.get? tn with
        | some tid =>
          let (g', pid) := propId g tn pn
          g := g'; rules := rules.push ⟨.key tid pid, name⟩
        | none => unread := unread.push s!"{target}: unique"
      | "irreflexive", [rn] =>
        match g.lookup (base ++ rn) with
        | some rid => rules := rules.push ⟨.irrefl rid, name⟩
        | none => unread := unread.push s!"{target}: irreflexive"
      | k, _ => unread := unread.push s!"{target}: constraint {k}"
  -- facts: things by key value
  let rec keysFor (tn : String) (fuel : Nat) : Array String :=
    match fuel with
    | 0 => #[]
    | f + 1 =>
      let ks := keysOf.getD tn #[]
      if !ks.isEmpty then ks else match parentOf.get? tn with
        | some p => keysFor p f
        | none => #[]
  let mut idOfEnt : Std.HashMap String Nat := {}
  let mut cases : Array CaseRec := #[]
  -- the types each entity name has in this output, for the ends of held facts
  let mut typesByName : Std.HashMap String (Array Nat) := {}
  for e in jArr j "entities" do
    let tn := (jStr e "type").getD ""
    let some tid := typeIds.get? tn | continue
    let props := e.getObjValD "properties"
    let ks := keysFor tn 16
    let keyVal := " | ".intercalate (ks.toList.map fun k => jsonText (props.getObjValD k))
    let nm := heldNameKey (match jStr props "name" with | some n => n | none => keyVal)
    if nm != "" then
      let ts := typesByName.getD nm #[]
      if !ts.contains tid then typesByName := typesByName.insert nm (ts.push tid)
    let indKey := if ks.isEmpty || (keyVal.all (· == ' ') || keyVal.isEmpty) then s!"local:{name}:{(jStr e "id").getD ""}" else s!"key:{keyVal}"
    let (g', ii) := g.indId indKey
    g := g'
    idOfEnt := idOfEnt.insert ((jStr e "id").getD "") ii
    rules := rules.push ⟨.isA ii tid, name⟩
    let mut pvals : List (Nat × String) := []
    match props with
    | .obj kvs =>
      for (pn, pv) in kvs.toArray.qsort (fun a b => a.1 < b.1) do
        if factsOnly then continue
        let (g'', pid) := propId g tn pn
        g := g''
        let v := jsonText pv
        rules := rules.push ⟨.attr pid ii v, name⟩
        pvals := pvals ++ [(pid, v)]
    | _ => pure ()
    if !ks.isEmpty && !(keyVal.all (· == ' ') || keyVal.isEmpty) then
      cases := cases.push { key := keyVal, cls := tid, onto := name, props := pvals }
  let mut accepted : Array Nat := #[]
  let mut held : Array HeldRec := #[]
  let mut heldTotal := 0
  let mut heldSkipped : Array (String × String) := #[]
  if !factsOnly then
    for r in jArr j "relations" do
      let rn := (jStr r "type").getD ""
      if let some rid := g.lookup (base ++ rn) then accepted := accepted.push rid
      match g.lookup (base ++ rn), idOfEnt.get? ((jStr r "source_id").getD ""),
          idOfEnt.get? ((jStr r "target_id").getD "") with
      | some rid, some s, some t => rules := rules.push ⟨.edge rid s t, name⟩
      | _, _, _ => pure ()
  -- held facts: kept out of the output because they break the schema
  let heldArr := jArr j "held"
  for k in [0:heldArr.size] do
    let h := heldArr[k]!
    if jStr h "reason" != some "schema_violation" then continue
    heldTotal := heldTotal + 1
    let at_ := s!"{file}#{k}"
    let prov := match h.getObjValD "provenance" with
      | .arr ps => ps[0]?.getD .null
      | p => p
    let rn := (jStr h "type").getD ""
    let nm := (jStr h "name").getD ""
    let (sn, tnm) := match nm.splitOn " -> " with
      | a :: rest@(_ :: _) => (a, " -> ".intercalate rest)
      | _ => ("", "")
    let endType (given : Option String) (n : String) (side : String) : Except String Nat :=
      match given with
      | some t => match typeIds.get? t with
        | some i => .ok i
        | none => .error s!"{side}_type {t} is not a type of the schema"
      | none =>
        if n == "" then .error s!"no {side} type and no 'A -> B' name"
        else match typesByName.getD (heldNameKey n) #[] with
          | #[i] => .ok i
          | #[] => .error s!"the {side} end is not an entity of this output"
          | _ => .error s!"the {side} end has several types in this output"
    let why : Except String (Nat × Nat × Nat) := do
      if factsOnly then throw "the rules of this ontology come from its RDF file"
      if jStr h "kind" != some "relation" then throw "not a relation fact"
      let some rid := g.lookup (base ++ rn) | throw s!"relation {rn} is not in the schema"
      if jBool prov "verified" != some true then throw "its quote was not found in the source"
      let st ← endType (jStr h "source_type") sn "source"
      let tt ← endType (jStr h "target_type") tnm "target"
      pure (rid, st, tt)
    match why with
    | .error e => heldSkipped := heldSkipped.push (at_, e)
    | .ok (rid, st, tt) =>
      let sDisp := if sn == "" then "source" else sn
      let tDisp := if tnm == "" then "target" else tnm
      let (g1, si) := g.indId s!"held:{name}/{at_}|source|{sDisp}"
      let (g2, ti) := g1.indId s!"held:{name}/{at_}|target|{tDisp}"
      g := g2
      held := held.push { at_ := at_, rel := rid, src := sDisp, tgt := tDisp, srcInd := si, tgtInd := ti,
                          srcType := st, tgtType := tt, quote := (jStr prov "evidence").getD "" }
  let mut seen : Std.HashSet Rule := {}
  let mut uniq : Array RuleRec := #[]
  for r in rules do
    if !seen.contains r.rule then
      seen := seen.insert r.rule
      uniq := uniq.push r
  o := { o with rules := uniq, unread := unread, decls := decls, cases := cases, held := held,
                heldTotal := heldTotal, heldSkipped := heldSkipped, accepted := accepted,
                schemaJson := if factsOnly then .null else schema }
  return (g, o)

end MetaOntology
