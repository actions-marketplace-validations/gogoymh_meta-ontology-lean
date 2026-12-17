import MetaOntology.Read.Turtle

/-!
# RDF/XML

Lean's core library has no XML parser, so this file holds a small one (core
Lean only): elements, attributes, text, CDATA, comments, processing
instructions, and the internal subset of a DOCTYPE with its `<!ENTITY>`
declarations, which OWL files use to shorten IRIs (`&xsd;string`). On top of it
the RDF/XML grammar gives the same triples as an N-Triples copy of the file:
`rdf:about`, `rdf:ID`, `rdf:nodeID`, typed node elements, property attributes,
`rdf:resource`, `rdf:datatype`, `xml:lang`, `xml:base`, `rdf:li`, and
`rdf:parseType` `Resource`, `Literal` and `Collection`.
-/

namespace MetaOntology

namespace Xml

inductive Node where
  | elem (name : String) (attrs : Array (String × String)) (kids : Array Node)
  | text (s : String)
  deriving Inhabited

structure Open where
  name : String
  attrs : Array (String × String)
  kids : Array Node := #[]
  deriving Inhabited

/-- Replace `&name;`, `&#N;` and `&#xH;` in `s`, with the number of characters
the declared entities added. `none` when they would add more than `budget`:
a file whose entities nest into each other (`&lol9;` made of ten `&lol8;`, and
so on) grows by powers of ten and is refused before it fills memory. The
predefined entities and character references only shorten the text and are
not counted. -/
partial def expand (ents : Std.HashMap String String) (s : String) (budget : Nat) (depth : Nat := 0) :
    Option (String × Nat) :=
  if !s.contains '&' then some (s, 0) else Id.run do
  let cs := s.toList.toArray
  let mut out := ""
  let mut added := 0
  let mut i := 0
  while i < cs.size do
    let c := cs[i]!
    if c != '&' then
      out := out.push c
      i := i + 1
      continue
    let mut j := i + 1
    while j < cs.size && cs[j]! != ';' && j - i < 64 do j := j + 1
    if j ≥ cs.size || cs[j]! != ';' then
      out := out.push c
      i := i + 1
      continue
    let name := String.ofList (cs.extract (i + 1) j).toList
    let fixed : Option String :=
      if name == "lt" then some "<" else if name == "gt" then some ">"
      else if name == "amp" then some "&" else if name == "quot" then some "\""
      else if name == "apos" then some "'"
      else if name.startsWith "#x" || name.startsWith "#X" then
        some (String.singleton (Char.ofNat ((name.toList.drop 2).foldl (fun a d => a * 16 + (if d.isDigit then d.toNat - 48 else if 'a' ≤ d && d ≤ 'f' then d.toNat - 87 else if 'A' ≤ d && d ≤ 'F' then d.toNat - 55 else 0)) 0)))
      else if name.startsWith "#" then
        some (String.singleton (Char.ofNat ((name.toList.drop 1).foldl (fun a d => a * 10 + (d.toNat - 48)) 0)))
      else none
    match fixed with
    | some r =>
      out := out ++ r
      i := j + 1
    | none =>
      match ents.get? name with
      | some v =>
        -- the replacement's length already holds what nested entities added
        let r ← if depth < 4 then
            match expand ents v (budget - added) (depth + 1) with
            | some x => pure x.1
            | none => return none
          else pure v
        added := added + r.length
        if added > budget then return none
        out := out ++ r
        i := j + 1
      | none =>
        out := out.push c
        i := i + 1
  return some (out, added)

structure Cur where
  src : ByteArray
  pos : Nat := 0
  ents : Std.HashMap String String := {}
  /-- characters declared entities may still add to the file -/
  budget : Nat := 16 * 1024 * 1024
  /-- what the file asks for and is not done: external entities are never fetched -/
  notes : Array String := #[]

abbrev X := StateT Cur (Except String)

@[inline] def peekAt (k : Nat) : X UInt8 := do
  let s ← get
  return if s.pos + k < s.src.size then s.src[s.pos + k]! else 0

@[inline] def adv (n : Nat := 1) : X Unit := modify fun s => { s with pos := s.pos + n }

def atEnd : X Bool := do let s ← get; return s.pos ≥ s.src.size

/-- Does the input continue with `w`? -/
def looking (w : String) : X Bool := do
  let bs := w.toUTF8
  for i in [0:bs.size] do
    if (← peekAt i) != bs[i]! then return false
  return true

/-- Move past the next `w`. -/
partial def skipPast (w : String) : X Unit := do
  if (← atEnd) then throw s!"missing '{w}'"
  if (← looking w) then adv w.utf8ByteSize else
    adv
    skipPast w

def isSpace (c : UInt8) : Bool := c == bc ' ' || c == bc '\t' || c == bc '\n' || c == bc '\r'

partial def skipSpace : X Unit := do
  if isSpace (← peekAt 0) then
    adv
    skipSpace

def isNameByte (c : UInt8) : Bool :=
  !(isSpace c || c == bc '>' || c == bc '/' || c == bc '=' || c == bc '<' || c == bc '"' || c == bc '\'' || c == 0)

partial def name : X String := do
  let s0 := (← get).pos
  let rec go : X Unit := do
    if isNameByte (← peekAt 0) && !(← atEnd) then
      adv
      go
  go
  let s ← get
  if s.pos == s0 then throw "expected a name"
  return bytesText s.src s0 s.pos

/-- Expand entity references, taking what they add from the file's budget. -/
def expandX (v : String) : X String := do
  let s ← get
  match expand s.ents v s.budget with
  | some (out, n) =>
    set { s with budget := s.budget - n }
    return out
  | none => throw s!"entity references add more characters than the limit allows; the file is not read, so an entity expansion bomb cannot fill memory"

/-- A quoted value, entities expanded. -/
partial def quoted : X String := do
  let q ← peekAt 0
  if q != bc '"' && q != bc '\'' then throw "expected a quoted value"
  adv
  let s0 := (← get).pos
  let rec go : X Unit := do
    if (← atEnd) then throw "unterminated value"
    if (← peekAt 0) != q then
      adv
      go
  go
  let s ← get
  -- attribute-value normalization: a line break or tab is a space
  let v := ((bytesText s.src s0 s.pos).replace "\n" " ").replace "\t" " "
  adv
  expandX v

/-- The internal subset of a DOCTYPE: keep `<!ENTITY name "value">`. -/
partial def doctype : X Unit := do
  -- after "<!DOCTYPE"
  let rec go : X Unit := do
    if (← atEnd) then throw "unterminated DOCTYPE"
    let c ← peekAt 0
    if c == bc '>' then
      adv
      return
    if c == bc '[' then
      adv
      subset
      go
    else if c == bc '"' || c == bc '\'' then
      let _ ← quoted
      go
    else
      adv
      go
  go
where
  subset : X Unit := do
    skipSpace
    if (← atEnd) then throw "unterminated DOCTYPE"
    if (← peekAt 0) == bc ']' then
      adv
      return
    if (← looking "<!ENTITY") then
      adv 8
      skipSpace
      if (← peekAt 0) == bc '%' then
        adv
        skipSpace
        let n ← name
        skipSpace
        if (← looking "SYSTEM") || (← looking "PUBLIC") then
          modify fun s => { s with notes := s.notes.push s!"parameter entity %{n}; names an external file, which is never fetched" }
        skipPast ">"
      else
        let n ← name
        skipSpace
        if (← peekAt 0) == bc '"' || (← peekAt 0) == bc '\'' then
          let v ← quoted
          modify fun s => { s with ents := if s.ents.contains n then s.ents else s.ents.insert n v }
        else if (← looking "SYSTEM") || (← looking "PUBLIC") then
          modify fun s => { s with notes := s.notes.push s!"entity &{n}; names an external file, which is never fetched, so &{n}; stays as written" }
        skipPast ">"
    else if (← looking "<!--") then skipPast "-->"
    else if (← looking "<?") then skipPast "?>"
    else if (← looking "<!") then skipPast ">"
    else adv
    subset

def closeTop (stack : Array Open) (root : Option Node) : Array Open × Option Node :=
  match stack.back? with
  | none => (stack, root)
  | some o =>
    let n := Node.elem o.name o.attrs o.kids
    let stack := stack.pop
    match stack.back? with
    | some p => (stack.pop.push { p with kids := p.kids.push n }, root)
    | none => (stack, some n)

partial def doc : X Node := do
  let rec go (stack : Array Open) (root : Option Node) : X Node := do
    if (← atEnd) then
      if !stack.isEmpty then throw s!"element <{stack.back!.name}> is not closed"
      match root with
      | some r => return r
      | none => throw "no element"
    let c ← peekAt 0
    if c == bc '<' then
      if (← looking "<!--") then
        skipPast "-->"
        go stack root
      else if (← looking "<![CDATA[") then
        adv 9
        let s0 := (← get).pos
        skipPast "]]>"
        let s ← get
        let t := bytesText s.src s0 (s.pos - 3)
        match stack.back? with
        | some o => go (stack.pop.push { o with kids := o.kids.push (.text t) }) root
        | none => go stack root
      else if (← looking "<!DOCTYPE") then
        adv 9
        doctype
        go stack root
      else if (← looking "<?") then
        skipPast "?>"
        go stack root
      else if (← looking "</") then
        adv 2
        let n ← name
        skipSpace
        if (← peekAt 0) != bc '>' then throw s!"bad end tag </{n}"
        adv
        match stack.back? with
        | some o =>
          if o.name != n then throw s!"</{n}> closes <{o.name}>"
          let (st, r) := closeTop stack root
          go st r
        | none => throw s!"</{n}> without a start tag"
      else
        adv
        let n ← name
        let mut attrs : Array (String × String) := #[]
        skipSpace
        while !(← atEnd) && (← peekAt 0) != bc '>' && (← peekAt 0) != bc '/' do
          let a ← name
          skipSpace
          if (← peekAt 0) != bc '=' then throw s!"attribute {a} has no value"
          adv
          skipSpace
          attrs := attrs.push (a, ← quoted)
          skipSpace
        if (← looking "/>") then
          adv 2
          let st := stack.push { name := n, attrs := attrs }
          let (st, r) := closeTop st root
          go st r
        else if (← peekAt 0) == bc '>' then
          adv
          if stack.isEmpty && root.isSome then throw "more than one root element"
          go (stack.push { name := n, attrs := attrs }) root
        else throw s!"unterminated tag <{n}"
    else
      let s0 := (← get).pos
      let rec text : X Unit := do
        if !(← atEnd) && (← peekAt 0) != bc '<' then
          adv
          text
      text
      let s ← get
      match stack.back? with
      | some o =>
        let t ← expandX (bytesText s.src s0 s.pos)
        go (stack.pop.push { o with kids := o.kids.push (.text t) }) root
      | none =>
        -- only white space may stand outside the root element
        if (List.range (s.pos - s0)).any fun k => !isSpace s.src[s0 + k]! then throw "text outside the root element"
        go stack root
  go #[] none

end Xml

/-- XML end-of-line handling: `\r\n` and a lone `\r` become `\n`. -/
def normalizeNewlines (src : ByteArray) : ByteArray := Id.run do
  if !src.data.contains 0x0D then return src
  let mut out := ByteArray.emptyWithCapacity src.size
  for i in [0:src.size] do
    let c := src[i]!
    if c == 0x0D then
      if !(i + 1 < src.size && src[i+1]! == 0x0A) then out := out.push 0x0A
    else out := out.push c
  return out

/-- Parse an XML document into its root element, with what the document asked
for and was not done (external entities). Declared entities may add at most
`entityBudget` characters to the file. -/
def parseXmlNotes (src : ByteArray) (entityBudget : Nat := 16 * 1024 * 1024) :
    Except String (Xml.Node × Array String) := do
  let src := normalizeNewlines src
  let start := if src.size ≥ 3 && src[0]! == 0xEF && src[1]! == 0xBB && src[2]! == 0xBF then 3 else 0
  let (r, st) ← Xml.doc.run { src := src, pos := start, budget := entityBudget }
  return (r, st.notes)

/-- Parse an XML document into its root element. -/
def parseXml (src : ByteArray) (entityBudget : Nat := 16 * 1024 * 1024) : Except String Xml.Node :=
  (·.1) <$> parseXmlNotes src entityBudget

namespace RX

def rdf (t : String) : String := "http://www.w3.org/1999/02/22-rdf-syntax-ns#" ++ t
def xmlNs : String := "http://www.w3.org/XML/1998/namespace"

structure Scope where
  ns : List (String × String) := [("xml", xmlNs)]
  base : String := ""
  lang : String := ""

structure St where
  out : Array Triple := #[]
  bn : Nat := 0
  tag : String := "x"

abbrev M := StateT St (Except String)

def fresh : M Node := do
  let s ← get
  set { s with bn := s.bn + 1 }
  return .blank s!"{s.tag}{s.bn}"

def emit (s : Node) (p : String) (o : Node) : M Unit :=
  modify fun st => { st with out := st.out.push { s := s, p := p, o := o } }

/-- The scope inside an element with these attributes. -/
def Scope.enter (sc : Scope) (attrs : Array (String × String)) : Scope := Id.run do
  let mut sc := sc
  for (k, v) in attrs do
    if k == "xmlns" then sc := { sc with ns := ("", v) :: sc.ns }
    else if k.startsWith "xmlns:" then sc := { sc with ns := (String.ofList (k.toList.drop 6), v) :: sc.ns }
  for (k, v) in attrs do
    if k == "xml:base" then sc := { sc with base := resolveIri sc.base v }
    else if k == "xml:lang" then sc := { sc with lang := v }
  return sc

/-- Namespace IRI and local name of a qualified name. `attr`: an attribute
without a prefix has no namespace. -/
def Scope.qname (sc : Scope) (q : String) (attr : Bool := false) : String × String :=
  match q.splitOn ":" with
  | [p, l] => ((sc.ns.lookup p).getD "", l)
  | _ => (if attr then "" else (sc.ns.lookup "").getD "", q)

def Scope.iri (sc : Scope) (q : String) (attr : Bool := false) : String :=
  let (n, l) := sc.qname q attr
  n ++ l

def isElem : Xml.Node → Bool | .elem .. => true | _ => false

def textOf (kids : Array Xml.Node) : String :=
  kids.foldl (fun a k => match k with | .text t => a ++ t | _ => a) ""

def escText (s : String) : String :=
  (s.replace "&" "&amp;").replace "<" "&lt;" |>.replace ">" "&gt;"

partial def serialize : Xml.Node → String
  | .text t => escText t
  | .elem n attrs kids =>
    let a := attrs.foldl (fun acc (k, v) => acc ++ s!" {k}=\"{(escText v).replace "\"" "&quot;"}\"") ""
    if kids.isEmpty then s!"<{n}{a}/>"
    else s!"<{n}{a}>" ++ kids.foldl (fun acc k => acc ++ serialize k) "" ++ s!"</{n}>"

/-- Attributes that are syntax, not properties. -/
def syntaxAttr (iri : String) : Bool :=
  iri == rdf "about" || iri == rdf "ID" || iri == rdf "nodeID" || iri == rdf "resource" ||
  iri == rdf "datatype" || iri == rdf "parseType" || iri == rdf "aboutEach" ||
  iri == rdf "aboutEachPrefix" || iri == rdf "bagID" || iri.startsWith xmlNs

/-- Property attributes of an element: (predicate, value). -/
def propAttrs (sc : Scope) (attrs : Array (String × String)) : Array (String × String) :=
  attrs.filterMap fun (k, v) =>
    if k == "xmlns" || k.startsWith "xmlns:" then none else
    let i := sc.iri k true
    if !k.contains ':' || syntaxAttr i then none else some (i, v)

def attr? (sc : Scope) (attrs : Array (String × String)) (iri : String) : Option String :=
  (attrs.find? fun (k, _) => k.contains ':' && !(k.startsWith "xmlns") && sc.iri k true == iri).map (·.2)

mutual
  /-- A node element: its subject, with its type and properties emitted. -/
  partial def nodeElt (sc0 : Scope) (e : Xml.Node) : M Node := do
    let .elem n attrs kids := e | fresh
    let sc := sc0.enter attrs
    let s : Node ←
      match attr? sc attrs (rdf "about"), attr? sc attrs (rdf "ID"), attr? sc attrs (rdf "nodeID") with
      | some a, _, _ => pure (.iri (resolveIri sc.base a))
      | none, some i, _ => pure (.iri (resolveIri sc.base ("#" ++ i)))
      | none, none, some b => pure (.blank s!"{(← get).tag}_{b}")
      | none, none, none => fresh
    let ty := sc.iri n
    if ty != rdf "Description" then emit s (rdf "type") (.iri ty)
    for (p, v) in propAttrs sc attrs do
      if p == rdf "type" then emit s p (.iri (resolveIri sc.base v))
      else emit s p (.lit v "" sc.lang)
    let mut li := 1
    for k in kids do
      if let .elem kn .. := k then
        let p := sc.iri kn
        if p == rdf "li" then
          propElt sc s (rdf s!"_{li}") k
          li := li + 1
        else propElt sc s p k
    return s

  /-- A property element of subject `s`. -/
  partial def propElt (sc0 : Scope) (s : Node) (p : String) (e : Xml.Node) : M Unit := do
    let .elem _ attrs kids := e | return
    let sc := sc0.enter attrs
    let elems := kids.filter isElem
    let reify (o : Node) : M Unit := do
      if let some i := attr? sc attrs (rdf "ID") then
        let r : Node := .iri (resolveIri sc.base ("#" ++ i))
        emit r (rdf "type") (.iri (rdf "Statement"))
        emit r (rdf "subject") s
        emit r (rdf "predicate") (.iri p)
        emit r (rdf "object") o
    match attr? sc attrs (rdf "parseType") with
    | some "Resource" =>
      let o ← fresh
      emit s p o
      reify o
      let mut li := 1
      for k in elems do
        if let .elem kn .. := k then
          let q := sc.iri kn
          if q == rdf "li" then
            propElt sc o (rdf s!"_{li}") k
            li := li + 1
          else propElt sc o q k
    | some "Collection" =>
      let items ← elems.mapM (nodeElt sc)
      if items.isEmpty then
        emit s p (.iri (rdf "nil"))
        reify (.iri (rdf "nil"))
      else
        let heads ← items.mapM fun _ => fresh
        emit s p heads[0]!
        reify heads[0]!
        for i in [0:items.size] do
          emit heads[i]! (rdf "first") items[i]!
          emit heads[i]! (rdf "rest") (if i + 1 < items.size then heads[i+1]! else .iri (rdf "nil"))
    | some _ =>
      let o : Node := .lit (kids.foldl (fun a k => a ++ serialize k) "") (rdf "XMLLiteral") ""
      emit s p o
      reify o
    | none =>
      if let some k := elems[0]? then
        let o ← nodeElt sc k
        emit s p o
        reify o
      else
        let res := attr? sc attrs (rdf "resource")
        let nid := attr? sc attrs (rdf "nodeID")
        let pas := propAttrs sc attrs
        let dt := attr? sc attrs (rdf "datatype")
        if res.isNone && nid.isNone && (pas.isEmpty || !kids.isEmpty) then
          let o : Node := match dt with
            | some d => .lit (textOf kids) (resolveIri sc.base d) ""
            | none => .lit (textOf kids) "" sc.lang
          emit s p o
          reify o
        else
          let o : Node ← match res, nid with
            | some r, _ => pure (.iri (resolveIri sc.base r))
            | none, some b => pure (.blank s!"{(← get).tag}_{b}")
            | none, none => fresh
          emit s p o
          reify o
          for (q, v) in pas do
            if q == rdf "type" then emit o q (.iri (resolveIri sc.base v))
            else emit o q (.lit v "" sc.lang)
end

end RX

/-- What an XML file is, from its root element. -/
inductive XmlKind where
  | rdfXml | owlXml | other (root : String)

def xmlKind (root : Xml.Node) : XmlKind :=
  match root with
  | .elem n attrs _ =>
    let sc := ({} : RX.Scope).enter attrs
    let (ns, l) := sc.qname n
    if ns == RX.rdf "" then .rdfXml
    else if ns == "http://www.w3.org/2002/07/owl#" && l == "Ontology" then .owlXml
    else if (attrs.any fun (k, _) => k.contains ':' && !(k.startsWith "xmlns") && (sc.qname k true).1 == RX.rdf "") then .rdfXml
    else .other n
  | .text _ => .other "text"

/-- Triples of an RDF/XML document already parsed as XML. -/
def rdfXmlTriples (root : Xml.Node) (tag : String := "x") : Except String (Array Triple) := do
  let sc : RX.Scope := {}
  let run : RX.M Unit := do
    match root with
    | .elem n attrs kids =>
      let sc1 := sc.enter attrs
      if sc1.iri n == RX.rdf "RDF" then
        for k in kids do
          if RX.isElem k then let _ ← RX.nodeElt sc1 k
      else let _ ← RX.nodeElt sc root
    | .text _ => pure ()
  let (_, s) ← run.run { tag := tag }
  return s.out

end MetaOntology
