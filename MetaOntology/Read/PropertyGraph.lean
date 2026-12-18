import MetaOntology.Read.Rdf
import MetaOntology.Read.Relation

/-!
# Ontology Anything `property_graph` output

Reads the schema (types, properties, relations, keys, cardinality, enums,
constraints, `iri`, `same_as`) and the facts. A relation type with its own
`properties`, or with `roles` (more than two ends), is reified as
`Relation.lean` says, and so are its facts. Things are identified by the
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

def trimWs (s : String) : String :=
  String.ofList (((s.toList.dropWhile Char.isWhitespace).reverse.dropWhile Char.isWhitespace).reverse)

/-- True when a `by` field identifies an AI actor rather than a human. -/
def isAiActor (by_ : String) : Bool :=
  let s := (trimWs by_).toLower
  s == "ai" || s == "agent" || s == "llm" || s == "model" ||
    s.startsWith "ai:" || s.startsWith "agent:"

def nonEmptyStr (o : Option String) : Option String :=
  o.bind fun s => let t := trimWs s; if t.isEmpty then none else some t

def extractQuote (j : Json) : String :=
  let fromProv (p : Json) : Option String :=
    nonEmptyStr (jStr p "evidence" <|> jStr p "quote" <|> jStr p "text")
  let fallback := (nonEmptyStr (jStr j "quote" <|> jStr j "evidence")).getD ""
  match j.getObjValD "provenance" with
  | .arr ps => (ps.findSome? fromProv).getD fallback
  | .obj _ => (fromProv (j.getObjValD "provenance")).getD fallback
  | .str s => let t := trimWs s; if t.isEmpty then fallback else t
  | _ => fallback

private def recordBound (j : Json) (key : String) : Option String :=
  [j, j.getObjValD "properties", j.getObjValD "temporal"].findSome? fun o =>
    (o.getObjVal? key).toOption.map fun v => v.getStr?.toOption.getD v.compress

def extractTemporal (j : Json) : Option String × Option String :=
  let props := j.getObjValD "properties"
  let temp := j.getObjValD "temporal"
  let vf := nonEmptyStr (jStr j "valid_from" <|> jStr props "valid_from" <|> jStr temp "valid_from")
  let vu := nonEmptyStr (jStr j "valid_until" <|> jStr props "valid_until" <|> jStr temp "valid_until")
  (vf, vu)

def normCard (s : String) : String :=
  match (trimWs s).toLower with
  | "one_to_one" | "one-to-one" | "1:1" => "one_to_one"
  | "many_to_one" | "many-to-one" | "n:1" | "m:1" => "many_to_one"
  | "one_to_many" | "one-to-many" | "1:n" | "1:m" => "one_to_many"
  | "many_to_many" | "many-to-many" | "n:m" | "m:n" => "many_to_many"
  | "functional" | "single" | "single_valued" => "functional"
  | other => other

def isSingleValuedCard (card : String) : Bool :=
  match normCard card with
  | "one_to_one" | "many_to_one" | "functional" => true
  | _ => false

def propSingleValued (pv : Json) : Bool × String :=
  if jBool pv "functional" == some false || jBool pv "multi_valued" == some true then (false, "")
  else match jStr pv "cardinality" with
    | some c =>
      let nc := normCard c
      if nc.isEmpty then (true, "functional") else (isSingleValuedCard nc, nc)
    | none =>
      match jStr pv "type" with
      | some ty =>
        let tl := (trimWs ty).toLower
        if tl == "array" || tl == "list" || tl.startsWith "array" || tl.startsWith "list" then (false, "many")
        else (true, "functional")
      | none => (true, "functional")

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

/-- A name as Ontology Anything's `name_form` compares `different_from` members:
lower case, with white space and ASCII punctuation dropped. -/
def oaNameForm (s : String) : String :=
  String.ofList ((s.toList.map Char.toLower).filter fun ch =>
    !ch.isWhitespace && !(ch.toNat < 128 && !ch.isAlphanum))

/-- The cardinalities Ontology Anything accepts in a `cardinality` constraint. -/
def oaCardinality (s : String) : Option String :=
  let nc := normCard s
  if nc == "one_to_one" || nc == "one_to_many" || nc == "many_to_one" || nc == "many_to_many" then some nc
  else none

/-- Both of two cardinalities of one relation at once: single-valued if either is,
at most one source per target if either says so. -/
def combineCard (a b : String) : String :=
  let sv := isSingleValuedCard a || isSingleValuedCard b
  let inj (c : String) : Bool := c == "one_to_one" || c == "one_to_many"
  if sv && (inj a || inj b) then "one_to_one"
  else if sv then (if isSingleValuedCard a then a else b)
  else if inj a || inj b then "one_to_many"
  else if a.isEmpty then b else a

/-- A fact (entity or relation) that contract 1.3 marks as no longer current:
`"status": "superseded"` (a later fact corrected it) or `"retracted"` (withdrawn). -/
def factRetired (j : Json) : Bool :=
  match jStr j "status" with
  | some s => let t := (trimWs s).toLower; t == "superseded" || t == "retracted"
  | none => false

/-- A constraint kind as Ontology Anything parses it: trimmed, lower case, `-` as `_`. -/
def oaKindNorm (k : String) : String := (trimWs k).toLower.replace "-" "_"

def entityTypeProps (t : Json) : Array (String × Json) :=
  match t.getObjValD "properties" with
  | .obj kvs => kvs.toArray.qsort (fun a b => a.1 < b.1)
  | _ =>
    match t.getObjValD "attributes" with
    | .arr xs =>
      (xs.filterMap fun x => (jStr x "name").map (·, x)).qsort (fun a b => a.1 < b.1)
    | _ => #[]

def entityTypeKeys (t : Json) : Array String :=
  let ks := jStrs t "keys"
  if ks.isEmpty then jStrs t "key_attributes" else ks

/-- Read a `property_graph` output. With `typeMap` (type name to an existing
class id) only the facts are read and the rules come from the source file. -/
def readPropertyGraph (g0 : Sig) (name : String) (j : Json)
    (typeMap : Option (String → Option Nat) := none) (file : String := "")
    (propMap : Option (String → String → Option Nat) := none) : Sig × Onto := Id.run do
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
  let mut propSingle : Std.HashMap (String × String) (Bool × String) := {}
  let mut relCard : Std.HashMap String (Bool × String) := {}
  -- `different_from` constraints, read once the entities give their members' individuals
  let mut diffCs : Array Json := #[]
  let mut indLabels : Array (Nat × String) := #[]
  let types := jArr schema "entity_types"
  for t in types do
    let tn := (jStr t "name").getD ""
    if tn == "" then continue
    keysOf := keysOf.insert tn (entityTypeKeys t)
    if let some p := jStr t "subclass_of" then parentOf := parentOf.insert tn p
    for (pn, pv) in entityTypeProps t do
      propSingle := propSingle.insert (tn, pn) (propSingleValued pv)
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
  let mut relParentOf : Std.HashMap String String := {}
  let mut relRawCard : Std.HashMap String (Bool × String) := {}
  let relTypes := jArr schema "relation_types"
  for r in relTypes do
    let rn := (jStr r "name").getD ""
    if rn == "" then continue
    if let some p := nonEmptyStr (jStr r "subclass_of") then
      relParentOf := relParentOf.insert rn p
    let cardInfoOpt : Option (Bool × String) :=
      if jBool r "functional" == some true then
        match nonEmptyStr (jStr r "cardinality") with
        | some c => let nc := normCard c; some (true, if isSingleValuedCard nc then nc else "functional")
        | none => some (true, "functional")
      else match nonEmptyStr (jStr r "cardinality") with
        | some c => let nc := normCard c; some (isSingleValuedCard nc, nc)
        | none => none
    if let some info := cardInfoOpt then
      relRawCard := relRawCard.insert rn info
  -- a `cardinality` constraint on a relation counts as its `cardinality` field
  for c in jArr schema "constraints" do
    if jStr c "kind" != some "cardinality" then continue
    let rn := trimWs ((jStr c "target").getD "")
    let some nc := (nonEmptyStr (jStr (c.getObjValD "params") "cardinality")).bind oaCardinality | continue
    let card := match relRawCard.get? rn with
      | some (_, c0) => combineCard c0 nc
      | none => nc
    relRawCard := relRawCard.insert rn (isSingleValuedCard card, card)
  let rec relCardFor (rn : String) (fuel : Nat) : Bool × String :=
    match fuel with
    | 0 => (false, "")
    | f + 1 =>
      match relRawCard.get? rn with
      | some info => info
      | none =>
        match relParentOf.get? rn with
        | some p => relCardFor p f
        | none => (false, "")
  for r in relTypes do
    let rn := (jStr r "name").getD ""
    if rn == "" then continue
    relCard := relCard.insert rn (relCardFor rn 16)
  let propId (g : Sig) (tn pn : String) : Sig × Nat := g.termId (base ++ tn ++ "." ++ pn) name (tn ++ "." ++ pn)
  -- an internal property tied to relation `rn` both ways by `inv` (its inverse)
  let auxInv (g : Sig) (rn : String) : Sig × Nat :=
    g.termId ("_aux:inv:" ++ iriKey (base ++ rn)) name ("inverse of " ++ rn)
  -- relations with properties or roles, reified (`Relation.lean`), by relation name
  let mut reifiedOf : Std.HashMap String Reified := {}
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
      for (pn, pv) in entityTypeProps t do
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
      for k in entityTypeKeys t do
        let (g', pid) := propId g tn k
        g := g'
        rules := rules.push ⟨.key tid pid, name⟩
    let mut relIds : Std.HashMap String Nat := {}
    for r in relTypes do
      let rn := (jStr r "name").getD ""
      if rn == "" then continue
      -- a relation with roles is a class, not a binary property
      if !(jArr r "roles").isEmpty then continue
      let (g', rid) := g.termId (base ++ rn) name rn
      g := g'
      let tx := (jStr r "description").getD ""
      g := g.setTerm rid fun x => { x with onto := name, kind := .prop, text := tx }
      relIds := relIds.insert rn rid
      o := { o with terms := o.terms.push rid }
    for r in relTypes do
      let rn := (jStr r "name").getD ""
      let some rid := relIds.get? rn | continue
      if let some p := nonEmptyStr (jStr r "subclass_of") then
        match relIds.get? p with
        | some prid => rules := rules.push ⟨.subProp rid prid, name⟩
        | none => decls := decls.push { src := rid, dstIri := p, rel := .narrower, declBy := name }
      for s in jStrs r "same_as" do
        decls := decls.push { src := rid, dstIri := s, rel := .same, declBy := name }
      let src := (jStr r "source").getD ""
      let tgt := (jStr r "target").getD ""
      if let some s := typeIds.get? src then rules := rules.push ⟨.dom rid s, name⟩
      if let some t := typeIds.get? tgt then rules := rules.push ⟨.rng rid t, name⟩
      let (sv, card) := relCard.getD rn (false, "")
      if sv then
        if let some s := typeIds.get? src then
          rules := rules.push ⟨.maxCard s rid 1, name⟩
      if card == "one_to_one" || card == "one_to_many" then
        -- each target has at most one source: at most one value of the inverse
        match typeIds.get? tgt with
        | some t =>
          let (g', q) := auxInv g rn
          g := g'
          rules := rules.push ⟨.inv q rid, name⟩ |>.push ⟨.maxCard t q 1, name⟩
        | none => unread := unread.push s!"{rn}: each {tgt} has at most one {src}"
      for d in jStrs r "disjoint_with" do
        match relIds.get? (trimWs d) with
        | some did => rules := rules.push ⟨.disjProp rid did, name⟩
        | none => unread := unread.push s!"{rn}: disjoint with {d}, which is not a relation type of the schema"
      if let some iri := jStr r "iri" then
        decls := decls.push { src := rid, dstIri := iri, rel := .same, declBy := name, declared := iriDeclared r, viaIri := true }
    for r in relTypes do
      let rn := (jStr r "name").getD ""
      if rn == "" then continue
      let rprops := entityTypeProps r
      let roles := jArr r "roles"
      if roles.isEmpty && rprops.isEmpty then continue
      let specs : Array RoleSpec :=
        if !roles.isEmpty then
          roles.filterMap fun ro => (nonEmptyStr (jStr ro "name")).map fun rl =>
            let req := jBool ro "required" != some false
            let multi := jBool ro "multivalued" == some true
            let mn := (ro.getObjValAs? Nat "min").toOption <|> (if req then some 1 else none)
            let mx := (ro.getObjValAs? Nat "max").toOption <|> (if multi then none else some 1)
            { name := rl, type? := (jStr ro "type").bind typeIds.get?, min := mn, max := mx }
        else
          #[{ name := "source", type? := (jStr r "source").bind typeIds.get? },
            { name := "target", type? := (jStr r "target").bind typeIds.get? }]
      for ro in roles do
        if let some ty := jStr ro "type" then
          if !typeIds.contains ty then unread := unread.push s!"{rn}: role {(jStr ro "name").getD "?"} has type {ty}, which is not a type of the schema"
        if (jStr ro "name").isNone then unread := unread.push s!"{rn}: a role without a name"
      let pspecs : Array RelPropSpec := rprops.map fun (pn, pv) =>
        { name := pn, required := jBool pv "required" == some true, single := (propSingleValued pv).1,
          enum := (jStrs pv "enum_values").toList, text := (jStr pv "description").getD "" }
      let binary := if roles.isEmpty then relIds.get? rn else none
      let clsIri := if roles.isEmpty then base ++ rn ++ ".relationship" else base ++ rn
      let clsName := if roles.isEmpty then rn ++ " relationship" else rn
      let (g', re) := reifyRelation g name clsIri clsName binary specs pspecs ((jStr r "description").getD "")
      g := g'
      reifiedOf := reifiedOf.insert rn re
      rules := rules ++ re.rules.map (⟨·, name⟩)
      o := { o with terms := o.terms ++ re.terms }
    for c in jArr schema "constraints" do
      let kind := (jStr c "kind").getD ""
      let target := trimWs ((jStr c "target").getD "")
      let ps := c.getObjValD "params"
      -- `Type.prop`, or `Type` with `params.property`
      let (tn, pn?) := match target.splitOn "." with
        | [t, p] => (trimWs t, nonEmptyStr (jStr ps "property") <|> nonEmptyStr (some p))
        | _ => (target, nonEmptyStr (jStr ps "property"))
      match kind with
      | "unique" =>
        match typeIds.get? tn, pn? with
        | some tid, some pn =>
          let (g', pid) := propId g tn pn
          g := g'; rules := rules.push ⟨.key tid pid, name⟩
        | _, _ => unread := unread.push s!"{target}: unique"
      | "irreflexive" =>
        match g.lookup (base ++ target) with
        | some rid => rules := rules.push ⟨.irrefl rid, name⟩
        | none => unread := unread.push s!"{target}: irreflexive"
      | "required" =>
        match typeIds.get? tn, pn? with
        | some tid, some pn =>
          let (g', pid) := propId g tn pn
          g := g'; rules := rules.push ⟨.minCard tid pid 1, name⟩
        | _, _ => unread := unread.push s!"{target}: constraint required (not a property of an entity type)"
      | "cardinality" =>
        -- read above, with the relation's own `cardinality`
        if !relIds.contains target then
          unread := unread.push s!"{target}: constraint cardinality (not a relation type of the schema)"
        else if ((nonEmptyStr (jStr ps "cardinality")).bind oaCardinality).isNone then
          unread := unread.push s!"{target}: constraint cardinality ({(jStr ps "cardinality").getD "none"} is not a cardinality)"
      | "relation_count" =>
        let rn := (jStr ps "relation").getD ""
        let dir := (jStr ps "direction").getD "out"
        let mn := (ps.getObjValAs? Nat "min").toOption
        let mx := (ps.getObjValAs? Nat "max").toOption
        match typeIds.get? target, relIds.get? rn with
        | some tid, some rid =>
          if dir != "out" then
            unread := unread.push s!"{target}: constraint relation_count ({rn} {dir}: no inverse relation to count)"
          else if let some cl := jStr ps "class" then
            unread := unread.push s!"{target}: constraint relation_count ({rn} qualified by {cl})"
          else if mn.isNone && mx.isNone then
            unread := unread.push s!"{target}: constraint relation_count ({rn} without min or max)"
          else
            if let some n := mn then
              if n > 0 then rules := rules.push ⟨.minCard tid rid n, name⟩
            if let some n := mx then rules := rules.push ⟨.maxCard tid rid n, name⟩
        | _, _ => unread := unread.push s!"{target}: constraint relation_count (unknown type or relation {rn})"
      | "different_from" => diffCs := diffCs.push c
      | k =>
        -- relation characteristics (contract 1.3, OA-216), spelled as OA parses them
        let kn := oaKindNorm k
        let rel? := relIds.get? target
        if kn == "self" || kn == "self_rev" then
          let rn := nonEmptyStr (jStr ps "relation")
          match typeIds.get? target, rn.bind relIds.get? with
          | some tid, some rid =>
            let r := if kn == "self" then Rule.self tid rid else Rule.selfRev tid rid
            rules := rules.push ⟨r, name⟩
          | _, _ => unread := unread.push s!"{target}: constraint {k} (unknown type or relation {rn.getD "none"})"
        else if kn == "reflexive" || kn == "symmetric" || kn == "transitive" || kn == "asymmetric" then
          match rel? with
          | some rid =>
            if kn == "reflexive" then rules := rules.push ⟨.refl rid, name⟩
            else if kn == "symmetric" then rules := rules.push ⟨.symm rid, name⟩
            else if kn == "transitive" then rules := rules.push ⟨.trans rid, name⟩
            else
              -- asymmetric: no pair holds both ways, i.e. `rid` shares no pair with its
              -- inverse; any model extends to the internal inverse by reading it as such
              let (g', q) := auxInv g target
              g := g'
              rules := rules.push ⟨.irrefl rid, name⟩ |>.push ⟨.inv q rid, name⟩ |>.push ⟨.disjProp rid q, name⟩
          | none => unread := unread.push s!"{target}: constraint {k} (not a relation type of the schema)"
        else if kn == "inverse_of" || kn == "inverse" || kn == "inverseof" || kn == "inverse_relation" then
          let other := nonEmptyStr (jStr ps "relation") <|> (match ps with | .str x => nonEmptyStr (some x) | _ => none)
          match rel?, other.bind relIds.get? with
          | some rid, some qid => rules := rules.push ⟨.inv rid qid, name⟩
          | _, _ => unread := unread.push s!"{target}: constraint {k} (unknown relation {target} or {other.getD "none"})"
        else if kn == "property_chain" || kn == "chain" then
          let names := (jArr ps "chain").filterMap fun x => match x with | .str n => nonEmptyStr (some n) | _ => none
          let links := names.filterMap fun n => (relIds.get? n).map (·, iriKey (base ++ n))
          match rel? with
          | some rid =>
            if names.isEmpty || links.size != names.size then
              unread := unread.push s!"{target}: constraint {k} (unknown relation in {names.toList})"
            else if links.size == 1 then
              rules := rules.push ⟨.subProp links[0]!.1 rid, name⟩
            else
              -- `p1 ∘ … ∘ pn ⊑ rid`, split from the right as the RDF reader does: each
              -- suffix of two or more below the whole chain is an internal property
              let mut cur := links[links.size - 1]!
              for i' in [0:links.size - 1] do
                let i := links.size - 2 - i'
                let pre := links[i]!
                if i == 0 then
                  rules := rules.push ⟨.chain pre.1 cur.1 rid, name⟩
                else
                  let ck := "_aux:chain:" ++ pre.2 ++ "/" ++ cur.2
                  let (g', cid) := g.termId ck name
                  g := g'
                  rules := rules.push ⟨.chain pre.1 cur.1 cid, name⟩
                  cur := (cid, ck)
          | none => unread := unread.push s!"{target}: constraint {k} (not a relation type of the schema)"
        else unread := unread.push s!"{target}: constraint {k}"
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
  let mut keyOfEnt : Std.HashMap String (String × String × String) := {}
  let mut cases : Array CaseRec := #[]
  let mut graphAttrs := #[]
  let mut queryIssue : Option String := none
  if !(j.getObjValD "entities").getArr?.isOk ||
      ((j.getObjVal? "relations").isOk && !(j.getObjValD "relations").getArr?.isOk) then
    queryIssue := some "invalid property graph arrays"
  let mut facts : Array FactRec := #[]
  let mut missingProps : Std.HashSet String := {}
  -- the types each entity name has in this output, for the ends of held facts
  let mut typesByName : Std.HashMap String (Array Nat) := {}
  -- (name form, type, individual) of each entity of a schema type, for `different_from`
  let mut entForms : Array (String × String × Nat) := #[]
  -- contract 1.3: superseded or retracted facts are not current; left out and counted
  let mut retiredEnts : Std.HashSet String := {}
  let mut retired : Nat × Nat × Nat := (0, 0, 0)
  for e in jArr j "entities" do
    if factRetired e then
      retiredEnts := retiredEnts.insert ((jStr e "id").getD "")
      retired := (retired.1 + 1, retired.2)
      continue
    let tn := (jStr e "type").getD ""
    let props := match e.getObjValD "properties" with
      | .obj _ => e.getObjValD "properties"
      | _ => e.getObjValD "attributes"
    let entId := (jStr e "id").getD ""
    if entId.isEmpty || idOfEnt.contains entId || retiredEnts.contains entId then
      queryIssue := some "missing or duplicate graph entity id"
    match typeIds.get? tn with
    | none =>
      queryIssue := some "unknown graph entity type"
      let fallbackKey := (nonEmptyStr (jStr e "name" <|> jStr props "name")).getD ""
      if !entId.isEmpty && !fallbackKey.isEmpty then
        keyOfEnt := keyOfEnt.insert entId (fallbackKey, heldNameKey fallbackKey, tn)
        let (g', ii) := g.indId s!"key:{fallbackKey}"
        g := g'
        idOfEnt := idOfEnt.insert entId ii
      continue
    | some tid =>
    let ks := keysFor tn 16
    let keyVal := " | ".intercalate (ks.toList.map fun k => jsonText (props.getObjValD k))
    let hasKey := !ks.isEmpty && !(keyVal.all (· == ' ') || keyVal.isEmpty)
    if !hasKey || ks.any (fun k =>
        match props.getObjValD k with
        | .str s => (trimWs s).isEmpty || s.contains " | "
        | _ => true) then
      queryIssue := some "missing or ambiguous graph key"
    let keyMatch := heldNameKey keyVal
    let nm := heldNameKey (match jStr props "name" with | some n => n | none => keyVal)
    if nm != "" then
      let ts := typesByName.getD nm #[]
      if !ts.contains tid then typesByName := typesByName.insert nm (ts.push tid)
    if hasKey && !entId.isEmpty then
      keyOfEnt := keyOfEnt.insert entId (keyVal, keyMatch, tn)
    let indKey := if !hasKey then s!"local:{name}:{entId}" else s!"key:{keyVal}"
    let (g', ii) := g.indId indKey
    g := g'
    idOfEnt := idOfEnt.insert entId ii
    rules := rules.push ⟨.isA ii tid, name⟩
    if !diffCs.isEmpty then
      if let some dn := nonEmptyStr (jStr props "name" <|> jStr props "title" <|> jStr props "label" <|> jStr e "name") then
        entForms := entForms.push (oaNameForm dn, tn, ii)
    let entQuote := extractQuote e
    let (entVf, entVu) := extractTemporal e
    let mut pvals : List (Nat × String) := []
    match props with
    | .obj kvs =>
      for (pn, pv) in kvs.toArray.qsort (fun a b => a.1 < b.1) do
        let v := jsonText pv
        let mut pidOpt : Option Nat := none
        if !factsOnly then
          let (g'', pid) := propId g tn pn
          g := g''
          pidOpt := some pid
          rules := rules.push ⟨.attr pid ii v, name⟩
          pvals := pvals ++ [(pid, v)]
        else if let some pm := propMap then
          pidOpt := pm tn pn
        if hasKey && pn != "valid_from" && pn != "valid_until" && pn != "recorded_at" && pn != "superseded_at" then
          let isScalar := match pv with | .null | .arr _ | .obj _ => false | _ => true
          if let some pid := pidOpt then
            if isScalar then graphAttrs := graphAttrs.push (pid, keyVal, v)
            else if !pv.isNull then queryIssue := some "non-scalar graph attribute"
          let vt := trimWs v
          if isScalar && !vt.isEmpty then
            if factsOnly && pidOpt.isNone && !ks.contains pn then
              let mk := s!"{tn}.{pn}"
              if !missingProps.contains mk then
                missingProps := missingProps.insert mk
                unread := unread.push s!"{mk}: property not found in the source file"
            let (sv, card) := propSingle.getD (tn, pn) (true, "functional")
            facts := facts.push {
              onto := name, file := file, kind := "attribute",
              entityKey := keyVal, entityMatch := keyMatch, entityType := tn,
              prop := pn, propId := pidOpt, cardinality := card, singleValued := sv,
              value := vt, valueMatch := heldNameKey vt,
              quote := entQuote, validFrom := entVf, validUntil := entVu, recordedAt := recordBound e "recorded_at", supersededAt := recordBound e "superseded_at" }
    | _ => pure ()
    if hasKey then
      cases := cases.push { key := keyVal, cls := tid, onto := name, byAi := isAiActor ((jStr e "by").getD ""), props := pvals }
  -- `different_from`: every pair of members names two different individuals. A member
  -- is the individual of each entity of the target type (or a subtype) with that name
  -- form; one with no entity is a named individual of the target type.
  let rec isSubType (tn target : String) (fuel : Nat) : Bool :=
    match fuel with
    | 0 => false
    | f + 1 => tn == target || match parentOf.get? tn with
      | some p => isSubType p target f
      | none => false
  for c in diffCs do
    let target := trimWs ((jStr c "target").getD "")
    let some tid := typeIds.get? target
      | do unread := unread.push s!"{target}: constraint different_from (the target is not an entity type of the schema)"; continue
    let mut members : Array (String × String) := #[]
    for m in jArr (c.getObjValD "params") "members" do
      if let .str ms := m then
        let f := oaNameForm ms
        if !f.isEmpty && !members.any (·.2 == f) then members := members.push (trimWs ms, f)
    if members.size < 2 then
      unread := unread.push s!"{target}: constraint different_from (fewer than two distinct members)"
      continue
    let mut indsOf : Array (Array Nat) := #[]
    for (m, f) in members do
      let mut hits : Array Nat := #[]
      for (f2, tn2, ii) in entForms do
        if f2 == f && isSubType tn2 target 16 && !hits.contains ii then hits := hits.push ii
      if hits.isEmpty then
        let key := if keysFor target 16 == #["name"] then s!"key:{m}" else s!"named:{name}/{target}/{f}"
        let (g', ii) := g.indId key
        g := g'
        rules := rules.push ⟨.isA ii tid, name⟩
        hits := #[ii]
      for ii in hits do indLabels := indLabels.push (ii, m)
      indsOf := indsOf.push hits
    for i in [0:indsOf.size] do
      for j in [i + 1:indsOf.size] do
        for a in indsOf[i]! do
          for b in indsOf[j]! do
            rules := rules.push ⟨.diffInd a b, name⟩
  let mut accepted : Array Nat := #[]
  let mut held : Array HeldRec := #[]
  let mut heldTotal := 0
  let mut heldSkipped : Array (String × String) := #[]
  for r in jArr j "relations" do
    let rn := (jStr r "type").getD ""
    let srcIdStr := (jStr r "source_id" <|> jStr r "source").getD ""
    let tgtIdStr := (jStr r "target_id" <|> jStr r "target").getD ""
    if factRetired r then
      retired := (retired.1, retired.2.1 + 1, retired.2.2)
      continue
    if retiredEnts.contains srcIdStr || retiredEnts.contains tgtIdStr then
      retired := (retired.1, retired.2.1, retired.2.2 + 1)
      continue
    let ridOpt :=
      if factsOnly then propMap.bind fun pm => pm "" rn
      else (g.lookup (base ++ rn)).filter fun i => (g.term i).kind.isProp
    if ridOpt.isNone || !keyOfEnt.contains srcIdStr || !keyOfEnt.contains tgtIdStr then
      queryIssue := some "unresolved graph relation or endpoint"
    if !factsOnly then
      if let some rid := ridOpt then accepted := accepted.push rid
      match ridOpt, idOfEnt.get? srcIdStr, idOfEnt.get? tgtIdStr with
      | some rid, some s, some t => rules := rules.push ⟨.edge rid s t, name⟩
      | _, _, _ => pure ()
      -- a fact of a reified relation: one relationship individual with its roles and properties
      if let some re := reifiedOf.get? rn then
        let rels : List (String × String) := match r.getObjValD "roles" with
          | .obj kvs => (kvs.toArray.qsort (fun a b => a.1 < b.1)).toList.flatMap fun ((k : String), (v : Json)) =>
              match v with
              | Json.str x => [(k, x)]
              | Json.arr xs => xs.toList.filterMap fun x => match x with | Json.str y => some (k, y) | _ => none
              | _ => []
          | _ => [("source", srcIdStr), ("target", tgtIdStr)]
        let pv : List (String × Json) := match r.getObjValD "properties" with
          | .obj kvs => kvs.toArray.qsort (fun a b => a.1 < b.1) |>.toList
          | _ => []
        if !pv.isEmpty || r.getObjValD "roles" != .null then
          let relKey := (jStr r "id").getD s!"{srcIdStr}>{tgtIdStr}"
          let (g', e) := g.indId s!"rel:{name}/{rn}/{relKey}"
          g := g'
          rules := rules.push ⟨.isA e re.cls, name⟩
          for (rl, eid) in rels do
            match re.roles.find? (·.1 == rl), idOfEnt.get? eid with
            | some (_, rp), some x => rules := rules.push ⟨.edge rp e x, name⟩
            | none, _ => unread := unread.push s!"{rn} fact {relKey}: role {rl} is not a role of the relation"
            | _, none => pure ()
          for (pn, v) in pv do
            match re.props.find? (·.1 == pn) with
            | some (_, pp) => if v != .null then rules := rules.push ⟨.attr pp e (jsonText v), name⟩
            | none => unread := unread.push s!"{rn} fact {relKey}: property {pn} is not a property of the relation"
    match keyOfEnt.get? srcIdStr, keyOfEnt.get? tgtIdStr with
    | some (sKey, sMatch, sType), some (tKey, tMatch, _) =>
      if !rn.isEmpty then
        if factsOnly && ridOpt.isNone then
          if !missingProps.contains rn then
            missingProps := missingProps.insert rn
            unread := unread.push s!"{rn}: property not found in the source file"
        let (sv, card) := relCard.getD rn (false, "")
        let (vf, vu) := extractTemporal r
        let quote := extractQuote r
        facts := facts.push {
          onto := name, file := file, kind := "relation",
          entityKey := sKey, entityMatch := sMatch, entityType := sType,
          prop := rn, propId := ridOpt, cardinality := card, singleValued := sv,
          value := tKey, valueMatch := tMatch,
          quote := quote, validFrom := vf, validUntil := vu, recordedAt := recordBound r "recorded_at", supersededAt := recordBound r "superseded_at" }
    | _, _ => pure ()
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
      let some rid := (g.lookup (base ++ rn)).filter (fun i => (g.term i).kind.isProp) | throw s!"relation {rn} is not in the schema"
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
                graphKeys := cases.map (·.key), graphAttrs, queryIssue,
                facts := facts, indLabels := indLabels, retired := retired,
                schemaJson := if factsOnly then .null else schema }
  return (g, o)

/-- Check whether a provenance field explicitly marks a quote as unverified. -/
def shadowProvRejected (j : Json) : Bool :=
  match j.getObjValD "provenance" with
  | .arr ps =>
    let flags := ps.filterMap (jBool · "verified")
    !flags.isEmpty && flags.all (!·)
  | .obj _ => jBool (j.getObjValD "provenance") "verified" == some false
  | _ => false

/-- Read an open/shadow `property_graph` output for comparison against an existing
ontology's relation rules. Relations are resolved against the ontology's existing
classes and relation properties; their two ends get fresh individuals so they never
join the ontology's data. -/
def readShadowPropertyGraph (g0 : Sig) (o : Onto) (j : Json) (file : String := "") : Sig × Onto := Id.run do
  let mut g := g0
  let mut clsExact : Std.HashMap String Nat := {}
  let mut clsKey : Std.HashMap String Nat := {}
  let mut relExact : Std.HashMap String Nat := {}
  let mut relKey : Std.HashMap String Nat := {}
  for i in o.terms do
    let ti := g.term i
    if ti.kind.isClass then
      clsExact := clsExact.insert ti.name i
      clsKey := clsKey.insert (nameKey ti.name) i
    else if ti.kind == .prop then
      relExact := relExact.insert ti.name i
      relKey := relKey.insert (nameKey ti.name) i
  let lookupCls (tn : String) : Option Nat :=
    clsExact.get? tn <|> clsKey.get? (nameKey tn)
  let lookupRel (rn : String) : Option Nat :=
    relExact.get? rn <|> relKey.get? (nameKey rn)
  let mut entInfo : Std.HashMap String (String × String) := {}
  let mut retiredEnts : Std.HashSet String := {}
  for e in jArr j "entities" do
    let eid := (jStr e "id").getD ""
    let tn := (jStr e "type").getD ""
    if eid.isEmpty then continue
    if factRetired e then retiredEnts := retiredEnts.insert eid; continue
    let props := e.getObjValD "properties"
    let disp := (nonEmptyStr (jStr props "name" <|> jStr e "name")).getD eid
    entInfo := entInfo.insert eid (tn, disp)
  let rels := jArr j "relations"
  let mut shadow : Array HeldRec := #[]
  let mut shadowTotal := 0
  let mut shadowSkipped : Array (String × String) := #[]
  for k in [0:rels.size] do
    let r := rels[k]!
    shadowTotal := shadowTotal + 1
    let at_ := s!"shadow:{file}#{k}"
    let rn := (jStr r "type").getD ""
    let srcId := (jStr r "source_id").getD ""
    let tgtId := (jStr r "target_id").getD ""
    let (sTypeName, sDisp0) := match entInfo.get? srcId with
      | some p => p
      | none => ((jStr r "source_type").getD "", (jStr r "source").getD srcId)
    let (tTypeName, tDisp0) := match entInfo.get? tgtId with
      | some p => p
      | none => ((jStr r "target_type").getD "", (jStr r "target").getD tgtId)
    let quote := extractQuote r
    let why : Except String (Nat × Nat × Nat) := do
      if factRetired r then throw s!"marked {(jStr r "status").getD ""}: not a current fact"
      if retiredEnts.contains srcId || retiredEnts.contains tgtId then throw "an end is superseded or retracted"
      if o.schemaJson.isNull && o.style != "property_graph" then
        throw "the rules of this ontology do not come from a property_graph schema"
      let some rid := lookupRel rn | throw s!"relation {rn} is not in the schema"
      if shadowProvRejected r then throw "its quote was not found in the source"
      if quote.isEmpty then throw "missing quote in shadow relation"
      if sTypeName.isEmpty then throw "the source end is not an entity of this shadow output"
      if tTypeName.isEmpty then throw "the target end is not an entity of this shadow output"
      let some st := lookupCls sTypeName | throw s!"source_type {sTypeName} is not a type of the schema"
      let some tt := lookupCls tTypeName | throw s!"target_type {tTypeName} is not a type of the schema"
      pure (rid, st, tt)
    match why with
    | .error e => shadowSkipped := shadowSkipped.push (at_, e)
    | .ok (rid, st, tt) =>
      let sDisp := if sDisp0.isEmpty then "source" else sDisp0
      let tDisp := if tDisp0.isEmpty then "target" else tDisp0
      let (g1, si) := g.indId s!"shadow:{o.name}/{at_}|source|{sDisp}"
      let (g2, ti) := g1.indId s!"shadow:{o.name}/{at_}|target|{tDisp}"
      g := g2
      shadow := shadow.push {
        at_ := at_, rel := rid, src := sDisp, tgt := tDisp,
        srcInd := si, tgtInd := ti, srcType := st, tgtType := tt,
        quote := quote, fromShadow := true }
  return (g, { o with
    shadow := o.shadow ++ shadow,
    shadowTotal := o.shadowTotal + shadowTotal,
    shadowSkipped := o.shadowSkipped ++ shadowSkipped })

end MetaOntology
