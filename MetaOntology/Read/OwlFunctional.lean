import MetaOntology.Read.OwlXml

/-!
# OWL 2 Functional-Style Syntax reader

Parses OWL 2 Functional-Style Syntax (`.ofn`) directly in core Lean:
`Prefix(...)`, `Ontology(...)`, declarations, class/property axioms, class
expressions, and individual assertions. Unsupported axioms are recorded in
`bad` (surfaced as `Onto.unread`) rather than dropped silently.
-/

namespace MetaOntology

namespace OwlFunc

open OwlEmit

inductive Tok where
  | lparen
  | rparen
  | assign -- `:=`
  | iri (s : String)
  | lit (val : String) (dt : String) (lang : String)
  | word (s : String)
  deriving Repr, BEq, Inhabited

def isWs (c : Char) : Bool := c == ' ' || c == '\t' || c == '\n' || c == '\r'

def isDelim (c : Char) : Bool :=
  isWs c || c == '(' || c == ')' || c == '<' || c == '>' || c == '"' || c == '#'

/-- Skip leading whitespace and `#` comment lines, returning the remaining slice. -/
def skipLeadingComments (s : String) : String := Id.run do
  let cs := s.toList.toArray
  let mut i := 0
  if cs.size > 0 && cs[0]! == '\uFEFF' then i := 1
  while i < cs.size do
    while i < cs.size && isWs cs[i]! do i := i + 1
    if i < cs.size && cs[i]! == '#' then
      while i < cs.size && cs[i]! != '\n' do i := i + 1
    else break
  return String.ofList (cs.extract i cs.size).toList

/-- Content-based check: does `text` start with `Prefix(` or `Ontology(`? -/
def isOwlFunctional (text : String) : Bool :=
  let s := skipLeadingComments text
  let checkKw (kw : String) : Bool :=
    if !s.startsWith kw then false
    else
      let rest := (s.drop kw.length).toString.trimAsciiStart.toString
      rest.startsWith "("
  checkKw "Prefix" || checkKw "Ontology"

/-- Tokenize OWL 2 Functional-Style Syntax. -/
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
    else if c == '(' then
      out := out.push .lparen; i := i + 1
    else if c == ')' then
      out := out.push .rparen; i := i + 1
    else if c == ':' && i + 1 < cs.size && cs[i + 1]! == '=' then
      out := out.push .assign; i := i + 2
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
        if cs[i]! == ':' && i + 1 < cs.size && cs[i + 1]! == '=' then break
        buf := buf.push cs[i]!; i := i + 1
      if buf.isEmpty then return .error s!"unexpected character '{c}'"
      out := out.push (.word buf)
  return .ok out

/-- Parsed S-expression / functional term. -/
inductive Expr where
  | call (head : String) (args : Array Expr)
  | iri (s : String)
  | lit (val : String) (dt : String) (lang : String)
  | word (s : String)
  | assign (pfx : String) (iri : String)
  /-- A parenthesized sequence, as in `HasKey(CE () (d))`. -/
  | list (items : Array Expr)
  deriving Repr, Inhabited

structure PSt where
  toks : Array Tok
  pos : Nat := 0

abbrev PM := StateT PSt (Except String)

def peek : PM (Option Tok) := do
  let s ← get
  return s.toks[s.pos]?

def nextTok : PM Tok := do
  let s ← get
  match s.toks[s.pos]? with
  | some t => set { s with pos := s.pos + 1 }; return t
  | none => throw "unexpected end of input"

def expect (t : Tok) (msg : String) : PM Unit := do
  let got ← nextTok
  if got != t then throw s!"expected {msg}"

partial def parseExpr : PM Expr := do
  match ← nextTok with
  | .iri s => return .iri s
  | .lit v d l => return .lit v d l
  | .word w =>
    match ← peek with
    | some .lparen =>
      -- An abbreviated IRI (`:Person`, `ex:email`) is never a functor.
      -- `HasKey(:Person () (:email))` would otherwise swallow the property
      -- lists as arguments of `:Person`.
      if w.contains ':' then return .word w
      let _ ← nextTok
      let mut args : Array Expr := #[]
      while (← peek) != some .rparen do
        if (← peek).isNone then throw s!"unterminated {w}(...)"
        args := args.push (← parseExpr)
      let _ ← nextTok
      return .call w args
    | some .assign =>
      let _ ← nextTok
      let pfx := if w.endsWith ":" then (w.dropEnd 1).toString else w
      match ← nextTok with
      | .iri iri => return .assign pfx iri
      | _ => throw s!"expected <IRI> after {w}:="
    | _ => return .word w
  | .assign =>
    -- `:=<iri>` with empty prefix (when `:` was parsed with `=`)
    match ← nextTok with
    | .iri iri => return .assign "" iri
    | _ => throw "expected <IRI> after :="
  | .lparen =>
    -- `HasKey` writes its object and data properties as two parenthesized lists,
    -- either of which may be empty (`()`).
    let mut items : Array Expr := #[]
    while (← peek) != some .rparen do
      if (← peek).isNone then throw "unterminated (...)"
      items := items.push (← parseExpr)
    let _ ← nextTok
    return .list items
  | .rparen => throw "unexpected ')'"

partial def parseDoc : PM (Array Expr) := do
  let mut out : Array Expr := #[]
  while (← peek).isSome do
    out := out.push (← parseExpr)
  return out

def resolveAtom (e : Expr) : M (Option String) := do
  match e with
  | .iri s => return some (← resolveFull s)
  | .word w =>
    if w.startsWith "_:" then return none
    return some (← resolvePrefixed w)
  | _ => return none

def resolveInd (e : Expr) : M (Option Node) := do
  match e with
  | .iri s => return some (.iri (← resolveFull s))
  | .word w =>
    if w.startsWith "_:" then
      let st ← get
      return some (.blank s!"{st.tag}_{(w.drop 2).toString}")
    else return some (.iri (← resolvePrefixed w))
  | _ => return none

def resolveLit (e : Expr) : M (Option Node) := do
  match e with
  | .lit v dt lang =>
    let dtFull ←
      if dt.isEmpty then pure ""
      else if dt.startsWith "http://" || dt.startsWith "https://" || dt.startsWith "urn:" then pure dt
      else resolvePrefixed dt
    return some (.lit v dtFull lang)
  | _ => return none

def stripAnnotations (args : Array Expr) : Array Expr :=
  args.filter fun
    | .call "Annotation" _ => false
    | _ => true

partial def evalClassExpr (e : Expr) : M (Option Node) := do
  match e with
  | .iri s => return some (.iri (← resolveFull s))
  | .word w => return some (.iri (← resolvePrefixed w))
  | .call head args =>
    let args := stripAnnotations args
    match head with
    | "ObjectSomeValuesFrom" | "DataSomeValuesFrom" =>
      if args.size < 2 then return none
      let some p ← resolveAtom args[0]! | addUnread s!"{head}: complex property expression"; return none
      let some f ← evalClassExpr args[1]! | addUnread s!"{head}: unsupported filler"; return none
      return some (← emitRestriction p (owlNs ++ "someValuesFrom") f)
    | "ObjectAllValuesFrom" | "DataAllValuesFrom" =>
      if args.size < 2 then return none
      let some p ← resolveAtom args[0]! | addUnread s!"{head}: complex property expression"; return none
      let some f ← evalClassExpr args[1]! | addUnread s!"{head}: unsupported filler"; return none
      return some (← emitRestriction p (owlNs ++ "allValuesFrom") f)
    | "ObjectHasValue" =>
      if args.size < 2 then return none
      let some p ← resolveAtom args[0]! | addUnread "ObjectHasValue: complex property"; return none
      let some ind ← resolveInd args[1]! | addUnread "ObjectHasValue: missing individual"; return none
      return some (← emitRestriction p (owlNs ++ "hasValue") ind)
    | "DataHasValue" =>
      if args.size < 2 then return none
      let some p ← resolveAtom args[0]! | addUnread "DataHasValue: missing property"; return none
      let some lit ← resolveLit args[1]! | addUnread "DataHasValue: missing literal"; return none
      return some (← emitRestriction p (owlNs ++ "hasValue") lit)
    | "ObjectIntersectionOf" =>
      let mut items : List Node := []
      for a in args do
        let some cn ← evalClassExpr a | addUnread "ObjectIntersectionOf: unsupported member"; return none
        items := items ++ [cn]
      return some (← emitIntersection items)
    | "ObjectUnionOf" =>
      let mut items : List Node := []
      for a in args do
        let some cn ← evalClassExpr a | addUnread "ObjectUnionOf: unsupported member"; return none
        items := items ++ [cn]
      return some (← emitUnion items)
    | "ObjectComplementOf" =>
      if args.isEmpty then return none
      let some cn ← evalClassExpr args[0]! | addUnread "ObjectComplementOf: unsupported inner expression"; return none
      return some (← emitComplement cn)
    | "ObjectMinCardinality" | "DataMinCardinality"
    | "ObjectMaxCardinality" | "DataMaxCardinality"
    | "ObjectExactCardinality" | "DataExactCardinality" =>
      if args.size < 2 then return none
      let num? := match args[0]! with | .word w => w.toNat? | _ => none
      let some num := num? | addUnread s!"{head}: bad cardinality"; return none
      let some p ← resolveAtom args[1]! | addUnread s!"{head}: complex property"; return none
      let pred :=
        if head.endsWith "MinCardinality" then owlNs ++ "minCardinality"
        else if head.endsWith "MaxCardinality" then owlNs ++ "maxCardinality"
        else owlNs ++ "cardinality"
      let filler ← if args.size ≥ 3 then evalClassExpr args[2]! else pure none
      return some (← emitCardRestriction p pred num filler)
    | "ObjectOneOf" =>
      let mut inds : List Node := []
      for a in args do
        if let some ind ← resolveInd a then inds := inds ++ [ind]
      return some (← emitOneOf inds)
    | other =>
      addUnread s!"unsupported Functional class expression: {other}"
      return none
  | _ => return none

/-- `DataOneOf` of literals, as a datatype node. Anything else is `none`. -/
def evalDataOneOf (e : Expr) : M (Option Node) := do
  let .call "DataOneOf" args := e | return none
  let mut lits : List Node := []
  for a in stripAnnotations args do
    match ← resolveLit a with
    | some lit => lits := lits ++ [lit]
    | none => return none
  if lits.isEmpty then return none
  return some (← emitDataOneOf lits)

partial def evalAxiom (e : Expr) : M Unit := do
  let .call head args := e | return
  let args := stripAnnotations args
  match head with
  | "Prefix" =>
    match args[0]? with
    | some (Expr.assign pfx iri) => setPrefix pfx iri
    | _ => pure ()
  | "Import" | "Annotation" => pure ()
  | "Declaration" =>
    match args[0]? with
    | some (Expr.call entKind eArgs) =>
      if let some a0 := eArgs[0]? then
        if let some iri ← resolveAtom a0 then
          let ty : Option String := match entKind with
            | "Class" => some (owlNs ++ "Class")
            | "ObjectProperty" => some (owlNs ++ "ObjectProperty")
            | "DataProperty" => some (owlNs ++ "DatatypeProperty")
            | "NamedIndividual" => some (owlNs ++ "NamedIndividual")
            | "AnnotationProperty" => some (owlNs ++ "AnnotationProperty")
            | "Datatype" => some (rdfsNs ++ "Datatype")
            | _ => none
          if let some t := ty then emit (.iri iri) (rdfNs ++ "type") (.iri t)
    | _ => pure ()
  | "SubClassOf" =>
    if args.size < 2 then addUnread "SubClassOf: missing operands"; return
    match ← evalClassExpr args[0]!, ← evalClassExpr args[1]! with
    | some (.iri c1), some n2 => emit (.iri c1) (rdfsNs ++ "subClassOf") n2
    | some _, some _ => addUnread "SubClassOf: complex subclass expression (GCI)"
    | _, _ => pure ()
  | "EquivalentClasses" =>
    let mut nodes : List Node := []
    let mut ok := true
    for a in args do
      match ← evalClassExpr a with
      | some cn => nodes := nodes ++ [cn]
      | none => ok := false
    if ok && nodes.length ≥ 2 then emitEquivClasses nodes
  | "DisjointClasses" =>
    let mut nodes : List Node := []
    let mut ok := true
    for a in args do
      match ← evalClassExpr a with
      | some cn => nodes := nodes ++ [cn]
      | none => ok := false
    if ok && nodes.length ≥ 2 then emitDisjointClasses nodes
  | "ObjectPropertyDomain" | "DataPropertyDomain" =>
    if args.size < 2 then addUnread s!"{head}: missing operands"; return
    let some p ← resolveAtom args[0]! | addUnread s!"{head}: complex property"; return
    let some c ← evalClassExpr args[1]! | return
    emit (.iri p) (rdfsNs ++ "domain") c
  | "ObjectPropertyRange" =>
    if args.size < 2 then addUnread "ObjectPropertyRange: missing operands"; return
    let some p ← resolveAtom args[0]! | addUnread "ObjectPropertyRange: complex property"; return
    let some c ← evalClassExpr args[1]! | return
    emit (.iri p) (rdfsNs ++ "range") c
  | "DataPropertyRange" =>
    if args.size < 2 then addUnread "DataPropertyRange: missing operands"; return
    let some p ← resolveAtom args[0]! | addUnread "DataPropertyRange: missing property"; return
    if let some dt ← resolveAtom args[1]! then
      emit (.iri p) (rdfsNs ++ "range") (.iri dt)
    else if let some node ← evalDataOneOf args[1]! then
      emit (.iri p) (rdfsNs ++ "range") node
    else addUnread s!"DataPropertyRange on {localName p}: complex data range"
  | "HasKey" =>
    if args.isEmpty then addUnread "HasKey: missing class"; return
    let some cls ← evalClassExpr args[0]! | addUnread "HasKey: unsupported class"; return
    let .iri c := cls | addUnread "HasKey: complex class"; return
    let mut ps : List String := []
    let mut ok := true
    for a in args.toList.drop 1 do
      let items := match a with
        | .list xs => xs
        | other => #[other]
      for it in stripAnnotations items do
        match ← resolveAtom it with
        | some q => ps := ps ++ [q]
        | none => ok := false
    if !ok || ps.isEmpty then addUnread s!"{localName c}: hasKey"
    else emitHasKey c ps
  | "SubObjectPropertyOf" | "SubDataPropertyOf" =>
    if args.size < 2 then addUnread s!"{head}: missing operands"; return
    match args[0]! with
    | .call "ObjectPropertyChain" chArgs =>
      let some sup ← resolveAtom args[1]! | addUnread "property chain: complex super-property"; return
      let mut ps : List String := []
      for a in stripAnnotations chArgs do
        let some q ← resolveAtom a | addUnread s!"{localName sup}: property chain"; return
        ps := ps ++ [q]
      emitChain ps sup
      return
    | _ => pure ()
    let some p1 ← resolveAtom args[0]! | addUnread s!"{head}: complex sub-property"; return
    let some p2 ← resolveAtom args[1]! | addUnread s!"{head}: complex super-property"; return
    emit (.iri p1) (rdfsNs ++ "subPropertyOf") (.iri p2)
  | "EquivalentObjectProperties" | "EquivalentDataProperties" =>
    let mut ps : List String := []
    for a in args do
      if let some p ← resolveAtom a then ps := ps ++ [p]
      else addUnread s!"{head}: complex property"; return
    match ps with
    | p0 :: rest =>
      for p in rest do emit (.iri p0) (owlNs ++ "equivalentProperty") (.iri p)
    | _ => pure ()
  | "DisjointObjectProperties" | "DisjointDataProperties" =>
    let mut ps : List String := []
    for a in args do
      let some q ← resolveAtom a | addUnread s!"{head}: complex property expression"; return
      ps := ps ++ [q]
    emitDisjointProps ps
  | "InverseObjectProperties" =>
    if args.size < 2 then addUnread "InverseObjectProperties: missing operands"; return
    let some p ← resolveAtom args[0]! | addUnread "InverseObjectProperties: complex property"; return
    let some q ← resolveAtom args[1]! | addUnread "InverseObjectProperties: complex property"; return
    emit (.iri p) (owlNs ++ "inverseOf") (.iri q)
  | "TransitiveObjectProperty" =>
    if let some a0 := args[0]? then
      if let some p ← resolveAtom a0 then emit (.iri p) (rdfNs ++ "type") (.iri (owlNs ++ "TransitiveProperty"))
      else addUnread "TransitiveObjectProperty: complex property"
  | "SymmetricObjectProperty" =>
    if let some a0 := args[0]? then
      if let some p ← resolveAtom a0 then emit (.iri p) (rdfNs ++ "type") (.iri (owlNs ++ "SymmetricProperty"))
      else addUnread "SymmetricObjectProperty: complex property"
  | "FunctionalObjectProperty" | "FunctionalDataProperty" =>
    if let some a0 := args[0]? then
      if let some p ← resolveAtom a0 then emit (.iri p) (rdfNs ++ "type") (.iri (owlNs ++ "FunctionalProperty"))
      else addUnread s!"{head}: complex property"
  | "IrreflexiveObjectProperty" =>
    if let some a0 := args[0]? then
      if let some p ← resolveAtom a0 then emit (.iri p) (rdfNs ++ "type") (.iri (owlNs ++ "IrreflexiveProperty"))
      else addUnread "IrreflexiveObjectProperty: complex property"
  | "InverseFunctionalObjectProperty" =>
    if let some a0 := args[0]? then
      if let some p ← resolveAtom a0 then emit (.iri p) (rdfNs ++ "type") (.iri (owlNs ++ "InverseFunctionalProperty"))
      else addUnread "InverseFunctionalObjectProperty: complex property"
  | "AsymmetricObjectProperty" =>
    if let some a0 := args[0]? then
      if let some p ← resolveAtom a0 then emit (.iri p) (rdfNs ++ "type") (.iri (owlNs ++ "AsymmetricProperty"))
      else addUnread "AsymmetricObjectProperty: complex property"
  | "ReflexiveObjectProperty" =>
    if let some a0 := args[0]? then
      if let some p ← resolveAtom a0 then emit (.iri p) (rdfNs ++ "type") (.iri (owlNs ++ "ReflexiveProperty"))
      else addUnread "ReflexiveObjectProperty: complex property"
  | "ClassAssertion" =>
    if args.size < 2 then addUnread "ClassAssertion: missing operands"; return
    let some c ← evalClassExpr args[0]! | return
    let some ind ← resolveInd args[1]! | addUnread "ClassAssertion: missing individual"; return
    match c with
    | .iri ci => emit ind (rdfNs ++ "type") (.iri ci)
    | _ => addUnread "ClassAssertion with complex class expression"
  | "ObjectPropertyAssertion" =>
    if args.size < 3 then addUnread "ObjectPropertyAssertion: missing operands"; return
    let some p ← resolveAtom args[0]! | addUnread "ObjectPropertyAssertion: complex property"; return
    let some s ← resolveInd args[1]! | addUnread "ObjectPropertyAssertion: missing subject"; return
    let some o ← resolveInd args[2]! | addUnread "ObjectPropertyAssertion: missing object"; return
    emit s p o
  | "DataPropertyAssertion" =>
    if args.size < 3 then addUnread "DataPropertyAssertion: missing operands"; return
    let some p ← resolveAtom args[0]! | addUnread "DataPropertyAssertion: missing property"; return
    let some s ← resolveInd args[1]! | addUnread "DataPropertyAssertion: missing subject"; return
    let some v ← resolveLit args[2]! | addUnread "DataPropertyAssertion: missing literal"; return
    emit s p v
  | "SameIndividual" =>
    let mut inds : List Node := []
    for a in args do
      if let some ind ← resolveInd a then inds := inds ++ [ind]
    match inds with
    | i0 :: rest =>
      for ind in rest do emit i0 (owlNs ++ "sameAs") ind
    | _ => pure ()
  | "DifferentIndividuals" =>
    let mut inds : List Node := []
    for a in args do
      if let some ind ← resolveInd a then inds := inds ++ [ind]
    let arr := inds.toArray
    for i in [0:arr.size] do
      for j in [i + 1 : arr.size] do
        emit arr[i]! (owlNs ++ "differentFrom") arr[j]!
  | "AnnotationAssertion" =>
    if args.size ≥ 3 then
      let some ap ← resolveAtom args[0]! | return
      if keptAnnotation ap then
        let some subj ← resolveAtom args[1]! | return
        if let some lit ← resolveLit args[2]! then
          emit (.iri subj) ap lit
  | "Ontology" =>
    let mut i := 0
    if i < args.size then
      if let .iri ontIri := args[i]! then
        setBase ontIri
        i := i + 1
        if i < args.size then
          if let .iri _ := args[i]! then i := i + 1
    while i < args.size do
      evalAxiom args[i]!
      i := i + 1
  | other =>
    addUnread s!"unsupported Functional axiom: {other}"

end OwlFunc

def isOwlFunctional (text : String) : Bool := OwlFunc.isOwlFunctional text

/-- Parse an OWL 2 Functional-Style Syntax document into RDF/OWL triples and unread notes. -/
def parseOwlFunctional (text : String) (tag : String := "of") : Except String (Array Triple × Array String) := do
  let toks ← OwlFunc.tokenize text
  let (exprs, _) ← OwlFunc.parseDoc.run { toks := toks }
  let init : OwlEmit.St := { tag := tag, prefixes := OwlEmit.defaultPrefixes }
  let (_, st) := (do
    for e in exprs do OwlFunc.evalAxiom e).run init
  return (st.out, st.bad)

end MetaOntology
