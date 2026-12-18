import MetaOntology.Read.OwlFunctional

/-!
# Manchester OWL Syntax reader

Parses Manchester OWL Syntax (`.omn`) directly in core Lean:
`Prefix:`, `Ontology:`, `Class:` (`SubClassOf:`, `EquivalentTo:`, `DisjointWith:`,
`HasKey:`), `ObjectProperty:` / `DataProperty:` (`Domain:`, `Range:`,
`SubPropertyOf:`, `EquivalentTo:`, `InverseOf:`, `Characteristics:`),
`Individual:` (`Types:`, `Facts:`, `SameAs:`), and `DisjointClasses:` /
`EquivalentClasses:`. A `Range:` of literals (`{"x", "y"}`) is a data
enumeration. Unsupported frames, sections, or expressions are recorded in
`bad` (`Onto.unread`).
-/

namespace MetaOntology

namespace OwlManch

open OwlEmit

inductive Tok where
  | lparen
  | rparen
  | lbrace
  | rbrace
  | comma
  | iri (s : String)
  | lit (val : String) (dt : String) (lang : String)
  | header (name : String) -- e.g. `Class:` (word immediately followed by `:` and whitespace/EOF)
  | word (s : String)
  deriving Repr, BEq, Inhabited

def isWs (c : Char) : Bool := c == ' ' || c == '\t' || c == '\n' || c == '\r'

def isDelim (c : Char) : Bool :=
  isWs c || c == '(' || c == ')' || c == '{' || c == '}' || c == ',' || c == '<' || c == '>' || c == '"' || c == '#'

def frameHeaders : List String :=
  ["Prefix", "Ontology", "Import", "Class", "ObjectProperty", "DataProperty",
   "AnnotationProperty", "Individual", "Datatype",
   "DisjointClasses", "EquivalentClasses", "DisjointProperties", "EquivalentProperties",
   "SameIndividual", "DifferentIndividuals", "Rule"]

def sectionHeaders : List String :=
  ["Annotations", "SubClassOf", "EquivalentTo", "DisjointWith", "DisjointUnionOf", "HasKey",
   "Domain", "Range", "SubPropertyOf", "InverseOf", "Characteristics", "SubPropertyChain",
   "Types", "Facts", "SameAs", "DifferentFrom"]

def isKnownHeader (w : String) : Bool :=
  frameHeaders.contains w || sectionHeaders.contains w

/-- Content-based check: does `text` start with a Manchester OWL Syntax frame header? -/
def isOwlManchester (text : String) : Bool :=
  let s := OwlFunc.skipLeadingComments text
  frameHeaders.any fun h =>
    if !s.startsWith (h ++ ":") then false
    else
      let rest := (s.drop (h.length + 1)).toString
      rest.isEmpty || isWs (rest.toList.head!)

/-- Tokenize Manchester OWL Syntax. -/
def tokenize (text : String) : Except String (Array Tok) := Id.run do
  let cs := text.toList.toArray
  let mut i := 0
  if cs.size > 0 && cs[0]! == '\uFEFF' then i := 1
  let mut out : Array Tok := #[]
  while i < cs.size do
    let c := cs[i]!
    if isWs c then
      i := i + 1
    else if c == '#' then
      while i < cs.size && cs[i]! != '\n' do i := i + 1
    else if c == '(' then out := out.push .lparen; i := i + 1
    else if c == ')' then out := out.push .rparen; i := i + 1
    else if c == '{' then out := out.push .lbrace; i := i + 1
    else if c == '}' then out := out.push .rbrace; i := i + 1
    else if c == ',' then out := out.push .comma; i := i + 1
    else if c == '<' then
      i := i + 1
      let mut buf := ""
      while i < cs.size && cs[i]! != '>' do
        buf := buf.push cs[i]!; i := i + 1
      if i ≥ cs.size then return .error "unterminated IRI <...>"
      i := i + 1
      out := out.push (.iri buf)
    else if c == '"' then
      i := i + 1
      let mut buf := ""
      while i < cs.size && cs[i]! != '"' do
        if cs[i]! == '\\' && i + 1 < cs.size then
          let n := cs[i + 1]!
          buf := buf.push (match n with | 'n' => '\n' | 't' => '\t' | 'r' => '\r' | _ => n)
          i := i + 2
        else
          buf := buf.push cs[i]!; i := i + 1
      if i ≥ cs.size then return .error "unterminated string literal"
      i := i + 1
      let mut dt := ""
      let mut lang := ""
      if i + 1 < cs.size && cs[i]! == '^' && cs[i + 1]! == '^' then
        i := i + 2
        if i < cs.size && cs[i]! == '<' then
          i := i + 1
          while i < cs.size && cs[i]! != '>' do dt := dt.push cs[i]!; i := i + 1
          if i < cs.size then i := i + 1
        else
          while i < cs.size && !isDelim cs[i]! do dt := dt.push cs[i]!; i := i + 1
      else if i < cs.size && cs[i]! == '@' then
        i := i + 1
        while i < cs.size && !isDelim cs[i]! do lang := lang.push cs[i]!; i := i + 1
      out := out.push (.lit buf dt lang)
    else
      let mut buf := ""
      while i < cs.size && !isDelim cs[i]! do
        buf := buf.push cs[i]!; i := i + 1
      if buf.isEmpty then return .error s!"unexpected character '{c}'"
      if buf.endsWith ":" then
        let stem := (buf.dropEnd 1).toString
        if isKnownHeader stem then
          out := out.push (.header stem)
        else
          out := out.push (.word buf)
      else
        out := out.push (.word buf)
  return .ok out

structure PSt where
  toks : Array Tok
  pos : Nat := 0
  em : OwlEmit.St := {}

abbrev PM := StateM PSt

def liftEmit (m : M α) : PM α := do
  let s ← get
  let (a, em') := m.run s.em
  set { s with em := em' }
  return a

def peek : PM (Option Tok) := do
  let s ← get
  return s.toks[s.pos]?

def peekAt (k : Nat) : PM (Option Tok) := do
  let s ← get
  return s.toks[s.pos + k]?

def nextTok : PM (Option Tok) := do
  let s ← get
  match s.toks[s.pos]? with
  | some t => set { s with pos := s.pos + 1 }; return some t
  | none => return none

def isHeaderTok : Option Tok → Bool
  | some (.header _) => true
  | _ => false

def isFrameHeaderTok : Option Tok → Bool
  | some (.header h) => frameHeaders.contains h
  | _ => false

/-- Resolve a Manchester entity name (IRI, prefixed name, or bare local name). -/
def resolveName (tok : Tok) : PM (Option String) := do
  match tok with
  | .iri s => return some (← liftEmit (resolveFull s))
  | .word w =>
    if w.contains ':' then
      return some (← liftEmit (resolvePrefixed w))
    else
      -- Bare name: resolve against default prefix `""` (or base)
      return some (← liftEmit (resolvePrefixed (":" ++ w)))
  | _ => return none

def resolveLitTok (tok : Tok) : PM (Option Node) := do
  match tok with
  | .lit v dt lang =>
    let dtFull ←
      if dt.isEmpty then pure ""
      else if dt.startsWith "http://" || dt.startsWith "https://" || dt.startsWith "urn:" then pure dt
      else liftEmit (resolvePrefixed dt)
    return some (.lit v dtFull lang)
  | _ => return none

def skipUntilHeader : PM Unit := do
  while !(isHeaderTok (← peek)) && (← peek).isSome do
    let _ ← nextTok

def skipUntilFrame : PM Unit := do
  while !(isFrameHeaderTok (← peek)) && (← peek).isSome do
    let _ ← nextTok

def isRestrKw : Option Tok → Bool
  | some (.word "some") | some (.word "only") | some (.word "value")
  | some (.word "min") | some (.word "max") | some (.word "exactly")
  | some (.word "Self") => true
  | _ => false

def isStopExprTok : Option Tok → Bool
  | none | some .comma | some .rparen | some .rbrace | some (.header _)
  | some (.word "and") | some (.word "or") => true
  | _ => false

mutual
  partial def parseClassExpr : PM (Option Node) := parseUnion

  partial def parseUnion : PM (Option Node) := do
    let some first ← parseInter | return none
    let mut items : List Node := [first]
    while (← peek) == some (.word "or") do
      let _ ← nextTok
      let some nxt ← parseInter | liftEmit (addUnread "Manchester 'or': incomplete expression"); return none
      items := items ++ [nxt]
    if items.length == 1 then return some first
    else return some (← liftEmit (emitUnion items))

  partial def parseInter : PM (Option Node) := do
    let some first ← parseUnary | return none
    let mut items : List Node := [first]
    while (← peek) == some (.word "and") do
      let _ ← nextTok
      let some nxt ← parseUnary | liftEmit (addUnread "Manchester 'and': incomplete expression"); return none
      items := items ++ [nxt]
    if items.length == 1 then return some first
    else return some (← liftEmit (emitIntersection items))

  partial def parseUnary : PM (Option Node) := do
    match ← peek with
    | some (.word "not") =>
      let _ ← nextTok
      let some inner ← parseUnary | liftEmit (addUnread "Manchester 'not': incomplete expression"); return none
      return some (← liftEmit (emitComplement inner))
    | some .lparen =>
      let _ ← nextTok
      let inner ← parseClassExpr
      if (← peek) == some .rparen then let _ ← nextTok
      return inner
    | some .lbrace =>
      let _ ← nextTok
      let mut raw : Array Tok := #[]
      while (← peek) != some .rbrace && (← peek).isSome && !(isHeaderTok (← peek)) do
        if (← peek) == some .comma then let _ ← nextTok; continue
        match ← nextTok with
        | some t => raw := raw.push t
        | none => break
      if (← peek) == some .rbrace then let _ ← nextTok
      -- Literals only: a data enumeration. Names stay an individual `oneOf`.
      let allLits := !raw.isEmpty && raw.all fun t => match t with | .lit .. => true | _ => false
      if allLits then
        let mut lits : List Node := []
        for t in raw do
          if let some lit ← resolveLitTok t then lits := lits ++ [lit]
        if lits.length != raw.size then
          liftEmit (addUnread "Manchester data enumeration")
          return none
        return some (← liftEmit (emitDataOneOf lits))
      else
        let mut inds : List Node := []
        for t in raw do
          if let some iri ← resolveName t then inds := inds ++ [.iri iri]
        return some (← liftEmit (emitOneOf inds))
    | some (.word "inverse") =>
      -- `inverse p some C` -> unsupported inverse property expression
      let _ ← nextTok
      let _ ← nextTok
      liftEmit (addUnread "Manchester inverse property in class expression")
      return none
    | some tok =>
      if isHeaderTok (some tok) || tok == .comma || tok == .rparen || tok == .rbrace then
        return none
      let _ ← nextTok
      let some nameIri ← resolveName tok | return none
      if isRestrKw (← peek) then
        let some (.word kw) ← nextTok | return none
        match kw with
        | "some" =>
          let some filler ← parseUnary | liftEmit (addUnread s!"Manchester '{localName nameIri} some': missing filler"); return none
          return some (← liftEmit (emitRestriction nameIri (owlNs ++ "someValuesFrom") filler))
        | "only" =>
          let some filler ← parseUnary | liftEmit (addUnread s!"Manchester '{localName nameIri} only': missing filler"); return none
          return some (← liftEmit (emitRestriction nameIri (owlNs ++ "allValuesFrom") filler))
        | "value" =>
          match ← nextTok with
          | some t =>
            match ← resolveLitTok t with
            | some lit => return some (← liftEmit (emitRestriction nameIri (owlNs ++ "hasValue") lit))
            | none =>
              match ← resolveName t with
              | some ind => return some (← liftEmit (emitRestriction nameIri (owlNs ++ "hasValue") (.iri ind)))
              | none => liftEmit (addUnread s!"Manchester '{localName nameIri} value': bad value"); return none
          | none => return none
        | "min" | "max" | "exactly" =>
          let num? ← match ← nextTok with
            | some (.word w) => pure w.toNat?
            | _ => pure none
          let some n := num? | liftEmit (addUnread s!"Manchester '{localName nameIri} {kw}': expected number"); return none
          let filler ← if isStopExprTok (← peek) then pure none else parseUnary
          let pred :=
            if kw == "min" then owlNs ++ "minCardinality"
            else if kw == "max" then owlNs ++ "maxCardinality"
            else owlNs ++ "cardinality"
          return some (← liftEmit (emitCardRestriction nameIri pred n filler))
        | "Self" =>
          return some (← liftEmit (emitRestriction nameIri (owlNs ++ "hasSelf")
            (.lit "true" (xsdNs ++ "boolean") "")))
        | _ => return none
      else
        return some (.iri nameIri)
    | none => return none
end

/-- Parse a comma-separated list of class expressions until the next header or EOF. -/
def parseClassExprList : PM (List Node) := do
  let mut out : List Node := []
  while !(isHeaderTok (← peek)) && (← peek).isSome do
    if (← peek) == some .comma then let _ ← nextTok; continue
    match ← parseClassExpr with
    | some n => out := out ++ [n]
    | none =>
      -- Skip to next comma or header so one bad expression doesn't stall the rest
      while (← peek) != some .comma && !(isHeaderTok (← peek)) && (← peek).isSome do
        let _ ← nextTok
    if (← peek) == some .comma then let _ ← nextTok
  return out

/-- Parse a comma-separated list of entity IRIs until the next header or EOF. -/
def parseNameList : PM (List String) := do
  let mut out : List String := []
  while !(isHeaderTok (← peek)) && (← peek).isSome do
    if (← peek) == some .comma then let _ ← nextTok; continue
    match ← nextTok with
    | some t =>
      if let some iri ← resolveName t then out := out ++ [iri]
    | none => break
  return out

def parseAnnotations (subj : String) : PM Unit := do
  while !(isHeaderTok (← peek)) && (← peek).isSome do
    if (← peek) == some .comma then let _ ← nextTok; continue
    let some apTok ← nextTok | break
    let some valTok ← nextTok | break
    if let some ap ← resolveName apTok then
      if keptAnnotation ap then
        if let some lit ← resolveLitTok valTok then
          liftEmit (emit (.iri subj) ap lit)

def parseClassFrame (cls : String) : PM Unit := do
  liftEmit (emit (.iri cls) (rdfNs ++ "type") (.iri (owlNs ++ "Class")))
  while !(isFrameHeaderTok (← peek)) && (← peek).isSome do
    match ← peek with
    | some (.header sec) =>
      let _ ← nextTok
      match sec with
      | "SubClassOf" =>
        for e in ← parseClassExprList do
          liftEmit (emit (.iri cls) (rdfsNs ++ "subClassOf") e)
      | "EquivalentTo" =>
        for e in ← parseClassExprList do
          liftEmit (emit (.iri cls) (owlNs ++ "equivalentClass") e)
      | "DisjointWith" =>
        for e in ← parseClassExprList do
          match e with
          | .iri other => liftEmit (emit (.iri cls) (owlNs ++ "disjointWith") (.iri other))
          | _ => liftEmit (addUnread s!"{localName cls}: DisjointWith complex expression")
      | "HasKey" =>
        let ps ← parseNameList
        if ps.isEmpty then liftEmit (addUnread s!"{localName cls}: hasKey")
        else liftEmit (emitHasKey cls ps)
      | "Annotations" => parseAnnotations cls
      | other =>
        liftEmit (addUnread s!"{localName cls}: unsupported Manchester section {other}:")
        skipUntilHeader
    | _ =>
      let _ ← nextTok

def parsePropFrame (prop : String) (isData : Bool) : PM Unit := do
  let pTy := if isData then owlNs ++ "DatatypeProperty" else owlNs ++ "ObjectProperty"
  liftEmit (emit (.iri prop) (rdfNs ++ "type") (.iri pTy))
  while !(isFrameHeaderTok (← peek)) && (← peek).isSome do
    match ← peek with
    | some (.header sec) =>
      let _ ← nextTok
      match sec with
      | "Domain" =>
        for e in ← parseClassExprList do
          liftEmit (emit (.iri prop) (rdfsNs ++ "domain") e)
      | "Range" =>
        for e in ← parseClassExprList do
          liftEmit (emit (.iri prop) (rdfsNs ++ "range") e)
      | "SubPropertyOf" =>
        for q in ← parseNameList do
          liftEmit (emit (.iri prop) (rdfsNs ++ "subPropertyOf") (.iri q))
      | "EquivalentTo" =>
        for q in ← parseNameList do
          liftEmit (emit (.iri prop) (owlNs ++ "equivalentProperty") (.iri q))
      | "InverseOf" =>
        for q in ← parseNameList do
          liftEmit (emit (.iri prop) (owlNs ++ "inverseOf") (.iri q))
      | "Characteristics" =>
        while !(isHeaderTok (← peek)) && (← peek).isSome do
          if (← peek) == some .comma then let _ ← nextTok; continue
          match ← nextTok with
          | some (.word ch) =>
            match ch with
            | "Functional" => liftEmit (emit (.iri prop) (rdfNs ++ "type") (.iri (owlNs ++ "FunctionalProperty")))
            | "Transitive" => liftEmit (emit (.iri prop) (rdfNs ++ "type") (.iri (owlNs ++ "TransitiveProperty")))
            | "Symmetric" => liftEmit (emit (.iri prop) (rdfNs ++ "type") (.iri (owlNs ++ "SymmetricProperty")))
            | "Irreflexive" => liftEmit (emit (.iri prop) (rdfNs ++ "type") (.iri (owlNs ++ "IrreflexiveProperty")))
            | "InverseFunctional" => liftEmit (emit (.iri prop) (rdfNs ++ "type") (.iri (owlNs ++ "InverseFunctionalProperty")))
            | "Asymmetric" => liftEmit (emit (.iri prop) (rdfNs ++ "type") (.iri (owlNs ++ "AsymmetricProperty")))
            | "Reflexive" => liftEmit (emit (.iri prop) (rdfNs ++ "type") (.iri (owlNs ++ "ReflexiveProperty")))
            | other => liftEmit (addUnread s!"{localName prop}: {other}")
          | _ => pure ()
      | "Annotations" => parseAnnotations prop
      | "SubPropertyChain" =>
        -- `p1 o p2 o … o pn`
        let mut ps : List String := []
        let mut ok := true
        while !(isHeaderTok (← peek)) && (← peek).isSome do
          match ← nextTok with
          | some (.word "o") => pure ()
          | some t =>
            match ← resolveName t with
            | some q => ps := ps ++ [q]
            | none => ok := false
          | none => break
        if ok && !ps.isEmpty then liftEmit (emitChain ps prop)
        else liftEmit (addUnread s!"{localName prop}: property chain")
      | "DisjointWith" =>
        for q in ← parseNameList do
          liftEmit (emitDisjointProps [prop, q])
      | other =>
        liftEmit (addUnread s!"{localName prop}: unsupported Manchester section {other}:")
        skipUntilHeader
    | _ =>
      let _ ← nextTok

def parseIndFrame (ind : String) : PM Unit := do
  liftEmit (emit (.iri ind) (rdfNs ++ "type") (.iri (owlNs ++ "NamedIndividual")))
  while !(isFrameHeaderTok (← peek)) && (← peek).isSome do
    match ← peek with
    | some (.header sec) =>
      let _ ← nextTok
      match sec with
      | "Types" =>
        for e in ← parseClassExprList do
          match e with
          | .iri c => liftEmit (emit (.iri ind) (rdfNs ++ "type") (.iri c))
          | _ => liftEmit (addUnread s!"{localName ind}: complex type expression")
      | "Facts" =>
        while !(isHeaderTok (← peek)) && (← peek).isSome do
          if (← peek) == some .comma then let _ ← nextTok; continue
          if (← peek) == some (.word "not") then
            let _ ← nextTok
            let _ ← nextTok
            let _ ← nextTok
            liftEmit (addUnread s!"{localName ind}: negative property assertion")
            continue
          let some pTok ← nextTok | break
          let some vTok ← nextTok | break
          if let some p ← resolveName pTok then
            match ← resolveLitTok vTok with
            | some lit => liftEmit (emit (.iri ind) p lit)
            | none =>
              if let some o ← resolveName vTok then
                liftEmit (emit (.iri ind) p (.iri o))
      | "SameAs" =>
        for o in ← parseNameList do
          liftEmit (emit (.iri ind) (owlNs ++ "sameAs") (.iri o))
      | "DifferentFrom" =>
        let objs ← parseNameList
        for o in objs do
          liftEmit (emit (.iri ind) (owlNs ++ "differentFrom") (.iri o))
      | "Annotations" => parseAnnotations ind
      | other =>
        liftEmit (addUnread s!"{localName ind}: unsupported Manchester section {other}:")
        skipUntilHeader
    | _ =>
      let _ ← nextTok

def parseFrames : PM Unit := do
  while (← peek).isSome do
    match ← nextTok with
    | some (.header "Prefix") =>
      let some pTok ← nextTok | continue
      let some iTok ← nextTok | continue
      let pfx := match pTok with
        | .word w => if w.endsWith ":" then (w.dropEnd 1).toString else w
        | _ => ""
      if let .iri ns := iTok then liftEmit (setPrefix pfx ns)
    | some (.header "Ontology") =>
      if let some (.iri ontIri) ← peek then
        let _ ← nextTok
        liftEmit (setBase ontIri)
        if let some (.iri _) ← peek then let _ ← nextTok
      while !(isFrameHeaderTok (← peek)) && (← peek).isSome do
        match ← peek with
        | some (.header "Annotations") => let _ ← nextTok; skipUntilHeader
        | _ => let _ ← nextTok
    | some (.header "Import") =>
      skipUntilFrame
    | some (.header "Class") =>
      match ← nextTok with
      | some t =>
        if let some cls ← resolveName t then parseClassFrame cls
        else skipUntilFrame
      | none => break
    | some (.header "ObjectProperty") =>
      match ← nextTok with
      | some t =>
        if let some prop ← resolveName t then parsePropFrame prop false
        else skipUntilFrame
      | none => break
    | some (.header "DataProperty") =>
      match ← nextTok with
      | some t =>
        if let some prop ← resolveName t then parsePropFrame prop true
        else skipUntilFrame
      | none => break
    | some (.header "AnnotationProperty") =>
      match ← nextTok with
      | some t =>
        if let some prop ← resolveName t then
          liftEmit (emit (.iri prop) (rdfNs ++ "type") (.iri (owlNs ++ "AnnotationProperty")))
        skipUntilFrame
      | none => break
    | some (.header "Datatype") =>
      match ← nextTok with
      | some t =>
        if let some dt ← resolveName t then
          liftEmit (emit (.iri dt) (rdfNs ++ "type") (.iri (rdfsNs ++ "Datatype")))
        skipUntilFrame
      | none => break
    | some (.header "Individual") =>
      match ← nextTok with
      | some t =>
        if let some ind ← resolveName t then parseIndFrame ind
        else skipUntilFrame
      | none => break
    | some (.header "DisjointClasses") =>
      let es ← parseClassExprList
      liftEmit (emitDisjointClasses es)
    | some (.header "EquivalentClasses") =>
      let es ← parseClassExprList
      liftEmit (emitEquivClasses es)
    | some (.header "DisjointProperties") =>
      liftEmit (emitDisjointProps (← parseNameList))
    | some (.header "SameIndividual") =>
      let inds ← parseNameList
      match inds with
      | i0 :: rest =>
        for ind in rest do liftEmit (emit (.iri i0) (owlNs ++ "sameAs") (.iri ind))
      | _ => pure ()
    | some (.header "DifferentIndividuals") =>
      let inds ← parseNameList
      let arr := inds.toArray
      for i in [0:arr.size] do
        for j in [i + 1 : arr.size] do
          liftEmit (emit (.iri arr[i]!) (owlNs ++ "differentFrom") (.iri arr[j]!))
    | some (.header other) =>
      liftEmit (addUnread s!"unsupported Manchester frame: {other}:")
      skipUntilFrame
    | _ => pure ()

end OwlManch

def isOwlManchester (text : String) : Bool := OwlManch.isOwlManchester text

/-- Parse a Manchester OWL Syntax document into RDF/OWL triples and unread notes. -/
def parseOwlManchester (text : String) (tag : String := "om") : Except String (Array Triple × Array String) := do
  let toks ← OwlManch.tokenize text
  let init : OwlManch.PSt := { toks := toks, em := { tag := tag, prefixes := OwlEmit.defaultPrefixes } }
  let (_, st) := OwlManch.parseFrames.run init
  return (st.em.out, st.em.bad)

end MetaOntology
