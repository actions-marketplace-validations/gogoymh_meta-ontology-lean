import MetaOntology.Read.NTriples

/-!
# Turtle

A Turtle reader on the bytes of a file (core Lean only). It gives the same
triples as an N-Triples copy of the file, so both go through `readRdf` the same
way: prefixes and `@base`, `a`, `;` and `,`, blank node property lists `[ ]`,
collections `( )`, short and long strings with escapes, language tags,
datatypes, numbers and booleans. Blank nodes get labels that start with `tag`,
so two files of one folder never share one.
-/

namespace MetaOntology

/-- The byte of an ASCII character. -/
@[inline] def bc (c : Char) : UInt8 := c.toNat.toUInt8

/-- Bytes `[a, b)` as text; bad UTF-8 becomes U+FFFD per run. -/
def bytesText (src : ByteArray) (a b : Nat) : String :=
  match String.fromUTF8? (src.extract a b) with
  | some s => s
  | none => "�"

/-- An IRI with a scheme (`http:`, `urn:`, `mailto:` ...). -/
def hasScheme (s : String) : Bool :=
  match s.toList with
  | c :: rest =>
    c.isAlpha && (match rest.span (fun d => d.isAlphanum || d == '+' || d == '-' || d == '.') with
      | (_, ':' :: _) => true
      | _ => false)
  | [] => false

/-- Resolve a relative reference against a base IRI (RFC 3986, without
dot-segment removal, which no input here needs). -/
def resolveIri (base ref : String) : String :=
  if hasScheme ref || base == "" then ref else
  let b := base.toList
  let noFrag := String.ofList (b.takeWhile (· != '#'))
  let r := ref.toList
  match r with
  | [] => noFrag
  | '#' :: _ => noFrag ++ ref
  | '/' :: '/' :: _ => String.ofList (b.takeWhile (· != ':')) ++ ":" ++ ref
  | '/' :: _ =>
    -- scheme://authority + ref
    let (scheme, rest) := b.span (· != ':')
    let rest := rest.drop 1
    if rest.take 2 == ['/', '/'] then
      let auth := (rest.drop 2).takeWhile (· != '/')
      String.ofList scheme ++ "://" ++ String.ofList auth ++ ref
    else String.ofList scheme ++ ":" ++ ref
  | '?' :: _ => String.ofList (noFrag.toList.takeWhile (· != '?')) ++ ref
  | _ =>
    let path := (noFrag.toList.takeWhile (· != '?'))
    let dir := (path.reverse.dropWhile (· != '/')).reverse
    let r := if r.take 2 == ['.', '/'] then r.drop 2 else r
    String.ofList dir ++ String.ofList r

namespace Ttl

structure St where
  src : ByteArray
  pos : Nat := 0
  base : String := ""
  pfx : Std.HashMap String String := {}
  out : Array Triple := #[]
  bn : Nat := 0
  tag : String := "t"

abbrev P := StateT St (Except String)

def lineAt (s : St) : Nat := Id.run do
  let mut n := 1
  for i in [0:min s.pos s.src.size] do
    if s.src[i]! == bc '\n' then n := n + 1
  return n

def fail (msg : String) : P α := do
  let s ← get
  throw s!"line {lineAt s}: {msg}"

@[inline] def peekAt (k : Nat) : P UInt8 := do
  let s ← get
  return if s.pos + k < s.src.size then s.src[s.pos + k]! else 0

@[inline] def peek : P UInt8 := peekAt 0

@[inline] def adv (n : Nat := 1) : P Unit := modify fun s => { s with pos := s.pos + n }

def atEnd : P Bool := do let s ← get; return s.pos ≥ s.src.size

/-- Skip white space and comments. -/
partial def ws : P Unit := do
  let c ← peek
  if c == bc ' ' || c == bc '\t' || c == bc '\n' || c == bc '\r' then
    adv
    ws
  else if c == bc '#' then
    let rec line : P Unit := do
      let c ← peek
      if c == 0 && (← atEnd) then return
      adv
      if c != bc '\n' then line
    line; ws

def expect (c : Char) : P Unit := do
  ws
  if (← peek) == bc c then adv else fail s!"expected '{c}'"

def emit (s : Node) (p : String) (o : Node) : P Unit :=
  modify fun st => { st with out := st.out.push { s := s, p := p, o := o } }

def fresh : P Node := do
  let s ← get
  set { s with bn := s.bn + 1 }
  return .blank s!"{s.tag}{s.bn}"

def hexDigit (c : UInt8) : Option Nat :=
  if bc '0' ≤ c && c ≤ bc '9' then some (c.toNat - '0'.toNat)
  else if bc 'a' ≤ c && c ≤ bc 'f' then some (c.toNat - 'a'.toNat + 10)
  else if bc 'A' ≤ c && c ≤ bc 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

/-- `\uXXXX` or `\UXXXXXXXX` after the backslash and letter: the character. -/
def readHex (n : Nat) : P Char := do
  let mut v := 0
  for k in [0:n] do
    match hexDigit (← peekAt k) with
    | some d => v := v * 16 + d
    | none => fail "bad \\u escape"
  adv n
  return Char.ofNat v

def pushChar (buf : ByteArray) (c : Char) : ByteArray := buf ++ (String.singleton c).toUTF8

/-- `<...>`, resolved against the base. -/
partial def iriRef : P String := do
  adv -- '<'
  let rec go (buf : ByteArray) : P ByteArray := do
    let c ← peek
    if c == 0 && (← atEnd) then fail "unterminated IRI"
    if c == bc '>' then
      adv
      return buf
    if c == bc '\\' then
      let e ← peekAt 1
      adv 2
      if e == bc 'u' then go (pushChar buf (← readHex 4))
      else if e == bc 'U' then go (pushChar buf (← readHex 8))
      else fail "bad escape in IRI"
    else
      adv; go (buf.push c)
  let b ← go .empty
  let s := (String.fromUTF8? b).getD ""
  return resolveIri (← get).base s

def isPnChar (c : UInt8) : Bool :=
  (bc 'a' ≤ c && c ≤ bc 'z') || (bc 'A' ≤ c && c ≤ bc 'Z') || (bc '0' ≤ c && c ≤ bc '9') ||
  c == bc '_' || c == bc '-' || c == bc '.' || c ≥ 0x80

/-- A name made of name characters (and, in a local name, `:`, `%XX` and `\`
escapes); a trailing `.` ends the statement, not the name. -/
partial def nameChars (local_ : Bool) : P String := do
  let rec go (buf : ByteArray) : P ByteArray := do
    let c ← peek
    if isPnChar c || (local_ && (c == bc ':' || c == bc '%')) then
      adv
      go (buf.push c)
    else if local_ && c == bc '\\' then
      let e ← peekAt 1
      adv 2; go (buf.push e)
    else return buf
  let b ← go .empty
  -- give back trailing dots
  let mut n := b.size
  while n > 0 && b[n-1]! == bc '.' do n := n - 1
  if n < b.size then modify fun s => { s with pos := s.pos - (b.size - n) }
  return (String.fromUTF8? (b.extract 0 n)).getD ""

/-- `prefix:local`. -/
def pname : P String := do
  let p ← nameChars false
  if (← peek) != bc ':' then fail s!"expected a prefixed name, found '{p}'"
  adv
  let l ← nameChars true
  match (← get).pfx.get? p with
  | some ns => return ns ++ l
  | none => fail s!"unknown prefix '{p}:'"

def xsd (t : String) : String := "http://www.w3.org/2001/XMLSchema#" ++ t
def rdfNs (t : String) : String := "http://www.w3.org/1999/02/22-rdf-syntax-ns#" ++ t

/-- A string after its opening quote character `q`; `long` for triple quotes. -/
partial def stringBody (q : UInt8) (long : Bool) : P String := do
  let rec go (buf : ByteArray) : P ByteArray := do
    let c ← peek
    if c == 0 && (← atEnd) then fail "unterminated string"
    if c == q then
      if !long then
        adv
        return buf
      if (← peekAt 1) == q && (← peekAt 2) == q then
        -- a quote right before the closing three belongs to the string
        if (← peekAt 3) == q then
          adv
          return (← go (buf.push c))
        else
          adv 3
          return buf
      adv; go (buf.push c)
    else if c == bc '\\' then
      let e ← peekAt 1
      adv 2
      if e == bc 't' then go (buf.push (bc '\t'))
      else if e == bc 'n' then go (buf.push (bc '\n'))
      else if e == bc 'r' then go (buf.push (bc '\r'))
      else if e == bc 'b' then go (buf.push 8)
      else if e == bc 'f' then go (buf.push 12)
      else if e == bc 'u' then go (pushChar buf (← readHex 4))
      else if e == bc 'U' then go (pushChar buf (← readHex 8))
      else go (buf.push e)
    else if !long && (c == bc '\n' || c == bc '\r') then fail "line break in a short string"
    else
      adv
      go (buf.push c)
  let b ← go .empty
  match String.fromUTF8? b with
  | some s => return s
  | none => fail "string is not UTF-8"

partial def literal : P Node := do
  let q ← peek
  let long := (← peekAt 1) == q && (← peekAt 2) == q
  adv (if long then 3 else 1)
  let v ← stringBody q long
  let c ← peek
  if c == bc '@' then
    adv
    let rec go (buf : ByteArray) : P ByteArray := do
      let c ← peek
      if (bc 'a' ≤ c && c ≤ bc 'z') || (bc 'A' ≤ c && c ≤ bc 'Z') || (bc '0' ≤ c && c ≤ bc '9') || c == bc '-' then
        adv; go (buf.push c)
      else return buf
    let l ← go .empty
    return .lit v "" ((String.fromUTF8? l).getD "")
  else if c == bc '^' && (← peekAt 1) == bc '^' then
    adv 2
    let dt ← if (← peek) == bc '<' then iriRef else pname
    return .lit v dt ""
  else return .lit v "" ""

def number : P Node := do
  let s0 := (← get).pos
  let digits : P Nat := do
    let mut n := 0
    while bc '0' ≤ (← peek) && (← peek) ≤ bc '9' do adv; n := n + 1
    return n
  if (← peek) == bc '+' || (← peek) == bc '-' then adv
  let a ← digits
  let mut kind := "integer"
  if (← peek) == bc '.' && bc '0' ≤ (← peekAt 1) && (← peekAt 1) ≤ bc '9' then
    adv; let _ ← digits; kind := "decimal"
  else if a == 0 then fail "bad number"
  let e ← peek
  if e == bc 'e' || e == bc 'E' then
    adv
    if (← peek) == bc '+' || (← peek) == bc '-' then adv
    if (← digits) == 0 then fail "bad exponent"
    kind := "double"
  let s ← get
  return .lit (bytesText s.src s0 s.pos) (xsd kind) ""

/-- The keyword `w` (any case when `ci`) followed by a character that cannot
continue a name. -/
def keyword (w : String) (ci : Bool := false) : P Bool := do
  let bs := w.toUTF8
  for i in [0:bs.size] do
    let c ← peekAt i
    let d := bs[i]!
    let lower (x : UInt8) := if bc 'A' ≤ x && x ≤ bc 'Z' then x + 32 else x
    if !(c == d || (ci && lower c == lower d)) then return false
  let n ← peekAt bs.size
  -- `true.` ends a statement: a dot counts only when a name character follows it
  if n == bc '.' then return !isPnChar (← peekAt (bs.size + 1))
  return !(isPnChar n || n == bc ':')

mutual
  /-- A subject or object. -/
  partial def term : P Node := do
    ws
    let c ← peek
    if c == bc '<' then return .iri (← iriRef)
    if c == bc '_' && (← peekAt 1) == bc ':' then
      adv 2
      let l ← nameChars false
      return .blank s!"{(← get).tag}_{l}"
    if c == bc '[' then
      adv; ws
      let b ← fresh
      if (← peek) == bc ']' then
        adv
        return b
      predObjList b
      expect ']'
      return b
    if c == bc '(' then
      adv
      let mut items : Array Node := #[]
      ws
      while (← peek) != bc ')' do
        if (← atEnd) then fail "unterminated collection"
        items := items.push (← term)
        ws
      adv
      if items.isEmpty then return .iri (rdfNs "nil")
      let heads ← items.mapM fun _ => fresh
      for i in [0:items.size] do
        emit heads[i]! (rdfNs "first") items[i]!
        emit heads[i]! (rdfNs "rest") (if i + 1 < items.size then heads[i+1]! else .iri (rdfNs "nil"))
      return heads[0]!
    if c == bc '"' || c == bc '\'' then return (← literal)
    if (bc '0' ≤ c && c ≤ bc '9') || c == bc '+' || c == bc '-' || (c == bc '.' && bc '0' ≤ (← peekAt 1) && (← peekAt 1) ≤ bc '9') then
      return (← number)
    if (← keyword "true") then
      adv 4
      return .lit "true" (xsd "boolean") ""
    if (← keyword "false") then
      adv 5
      return .lit "false" (xsd "boolean") ""
    return .iri (← pname)

  /-- `verb objects (; verb objects)*` about `s`. -/
  partial def predObjList (s : Node) : P Unit := do
    ws
    let p ← verb
    objList s p
    ws
    while (← peek) == bc ';' do
      adv; ws
      let c ← peek
      if c == bc '.' || c == bc ']' || c == bc ';' || (c == 0 && (← atEnd)) then continue
      let p ← verb
      objList s p
      ws

  partial def verb : P String := do
    ws
    if (← keyword "a") then
      adv
      return rdfNs "type"
    match ← term with
    | .iri p => return p
    | _ => fail "predicate is not an IRI"

  partial def objList (s : Node) (p : String) : P Unit := do
    emit s p (← term)
    ws
    while (← peek) == bc ',' do
      adv
      emit s p (← term)
      ws
end

def directive : P Bool := do
  ws
  if (← peek) == bc '@' then
    adv
    if (← keyword "prefix") then
      adv 6; ws
      let p ← nameChars false
      expect ':'; ws
      if (← peek) != bc '<' then fail "expected an IRI after @prefix"
      let i ← iriRef
      modify fun s => { s with pfx := s.pfx.insert p i }
      expect '.'
    else if (← keyword "base") then
      adv 4; ws
      if (← peek) != bc '<' then fail "expected an IRI after @base"
      let i ← iriRef
      modify fun s => { s with base := i }
      expect '.'
    else fail "unknown directive"
    return true
  if (← keyword "prefix" true) then
    adv 6; ws
    let p ← nameChars false
    expect ':'; ws
    if (← peek) != bc '<' then fail "expected an IRI after PREFIX"
    let i ← iriRef
    modify fun s => { s with pfx := s.pfx.insert p i }
    return true
  if (← keyword "base" true) then
    adv 4; ws
    if (← peek) != bc '<' then fail "expected an IRI after BASE"
    let i ← iriRef
    modify fun s => { s with base := i }
    return true
  return false

partial def document : P Unit := do
  ws
  if (← atEnd) then return
  if !(← directive) then
    ws
    let c ← peek
    let s ← term
    -- `[ ... ] .` on its own is a whole statement
    let ownList := c == bc '[' && (← (do ws; return (← peek) == bc '.'))
    if !ownList then predObjList s
    expect '.'
  document

end Ttl

/-- Parse a Turtle document. `tag` starts every blank node label. -/
def parseTurtle (src : ByteArray) (base : String := "") (tag : String := "t") : Except String (Array Triple) := do
  -- skip a byte order mark
  let start := if src.size ≥ 3 && src[0]! == 0xEF && src[1]! == 0xBB && src[2]! == 0xBF then 3 else 0
  let (_, s) ← Ttl.document.run { src := src, pos := start, base := base, tag := tag }
  return s.out

end MetaOntology
