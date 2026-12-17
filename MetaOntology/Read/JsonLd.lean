import MetaOntology.Read.NTriples

/-!
# JSON-LD (the subset ontology files use)

Reads `@context` prefixes and term definitions, `@graph`, `@id`, `@type`,
`@value`, `@language`, `@list` and nested nodes, and produces triples.
A term whose definition says `"@type": "@json"` gives one `rdf:JSON` literal,
not nodes. A top-level object with `@graph` and other keys is itself a node
(JSON-LD 1.1, section 4.9): its keys give triples too. Remote contexts are not
fetched.
-/

namespace MetaOntology

open Lean

structure LdCtx where
  prefixes : Std.HashMap String String := {}
  idTerms : Std.HashSet String := {}
  /-- terms defined with `"@type": "@json"`: their value is one JSON literal -/
  jsonTerms : Std.HashSet String := {}
  vocab : String := ""

def rdfType := "http://www.w3.org/1999/02/22-rdf-syntax-ns#type"
def rdfFirst := "http://www.w3.org/1999/02/22-rdf-syntax-ns#first"
def rdfRest := "http://www.w3.org/1999/02/22-rdf-syntax-ns#rest"
def rdfNil := "http://www.w3.org/1999/02/22-rdf-syntax-ns#nil"

def LdCtx.expand (c : LdCtx) (s : String) : String :=
  if s.startsWith "http://" || s.startsWith "https://" || s.startsWith "urn:" then s
  else match s.splitOn ":" with
    | [p, l] => match c.prefixes.get? p with
      | some base => base ++ l
      | none => s
    | _ => match c.prefixes.get? s with
      | some full => full
      | none => if c.vocab != "" then c.vocab ++ s else s

def readCtx (j : Json) : LdCtx := Id.run do
  let mut c : LdCtx := {}
  match j with
  | .obj kvs =>
    for (k, v) in kvs.toArray do
      match v with
      | .str s => if k == "@vocab" then c := { c with vocab := s }
                  else c := { c with prefixes := c.prefixes.insert k s }
      | .obj _ =>
        if let some id := jStr v "@id" then
          c := { c with prefixes := c.prefixes.insert k id }
        if jStr v "@type" == some "@id" then
          c := { c with idTerms := c.idTerms.insert k }
        if jStr v "@type" == some "@json" then
          c := { c with jsonTerms := c.jsonTerms.insert k }
      | _ => pure ()
  | _ => pure ()
  -- expand prefixes that are themselves compact
  let mut c2 := c
  for (k, v) in c.prefixes.toArray do
    c2 := { c2 with prefixes := c2.prefixes.insert k (c.expand v) }
  return c2

structure LdState where
  triples : Array Triple := #[]
  nextBlank : Nat := 0

partial def ldNode (c : LdCtx) (j : Json) : StateM LdState Node := do
  let subj ← match jStr j "@id" with
    | some id => pure (Node.iri (c.expand id))
    | none => do
      let st ← get
      set { st with nextBlank := st.nextBlank + 1 }
      pure (Node.blank s!"ld{st.nextBlank}")
  match j with
  | .obj kvs =>
    for (k, v) in kvs.toArray do
      if k == "@id" || k == "@context" then continue
      if k == "@type" then
        let ts := match v with
          | .arr a => a.toList
          | x => [x]
        for t in ts do
          if let .ok s := t.getStr? then
            modify fun st => { st with triples := st.triples.push ⟨subj, rdfType, .iri (c.expand s)⟩ }
        continue
      let p := c.expand k
      if c.jsonTerms.contains k then
        let lit := Node.lit v.compress "http://www.w3.org/1999/02/22-rdf-syntax-ns#JSON" ""
        modify fun st => { st with triples := st.triples.push ⟨subj, p, lit⟩ }
        continue
      let vs := match v with
        | .arr a => a.toList
        | x => [x]
      for x in vs do
        let o ← ldValue c (c.idTerms.contains k) x
        modify fun st => { st with triples := st.triples.push ⟨subj, p, o⟩ }
  | _ => pure ()
  return subj
where
  ldValue (c : LdCtx) (isId : Bool) (x : Json) : StateM LdState Node := do
    match x with
    | .str s => return if isId then .iri (c.expand s) else .lit s "" ""
    | .num n => return .lit (toString n) "http://www.w3.org/2001/XMLSchema#decimal" ""
    | .bool b => return .lit (toString b) "http://www.w3.org/2001/XMLSchema#boolean" ""
    | .obj _ =>
      if let some v := jStr x "@value" then
        return .lit v ((jStr x "@type").map c.expand |>.getD "") ((jStr x "@language").getD "")
      match x.getObjVal? "@list" with
      | .ok (.arr items) =>
        let mut head : Node := .iri rdfNil
        for it in items.toList.reverse do
          let st ← get
          set { st with nextBlank := st.nextBlank + 1 }
          let b := Node.blank s!"ld{st.nextBlank}"
          let v ← ldValue c isId it
          modify fun st => { st with triples := st.triples.push ⟨b, rdfFirst, v⟩ |>.push ⟨b, rdfRest, head⟩ }
          head := b
        return head
      | _ =>
        if (jStr x "@id").isSome && (match x with | .obj kv => kv.size == 1 | _ => false) then
          return .iri (c.expand ((jStr x "@id").getD ""))
        ldNode c x
    | _ => return .lit "" "" ""

/-- Triples of a JSON-LD document. -/
def parseJsonLd (j : Json) : Array Triple :=
  let ctx := readCtx (j.getObjValD "@context")
  let nodes : List Json := match j with
    | .arr a => a.toList
    | .obj kvs => match j.getObjVal? "@graph" with
      | .ok (.arr a) =>
        let rest := kvs.erase "@graph"
        if rest.toArray.any (fun (k, _) => k != "@context") then a.toList ++ [Json.obj rest] else a.toList
      | _ => [j]
    | _ => []
  let act : StateM LdState Unit := do
    for n in nodes do
      let _ ← ldNode ctx n
  (act.run {}).2.triples

end MetaOntology
