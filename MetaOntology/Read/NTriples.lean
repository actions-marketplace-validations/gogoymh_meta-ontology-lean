import MetaOntology.Read.Util

/-!
# N-Triples and IRIs

A line-based N-Triples reader, and the normal form that ties together
different spellings of the same term (`http` and `https`, a trailing `/` or a
`#` before the local name).
-/

namespace MetaOntology

/-- An RDF term. -/
inductive Node where
  | iri (s : String)
  | blank (s : String)
  | lit (s : String) (dt : String) (lang : String)
  deriving Repr, BEq, Hashable, Inhabited

structure Triple where
  s : Node
  p : String
  o : Node
  deriving Repr, Inhabited

/-- The key under which spellings of one term are merged: no scheme, `#`
read as `/`, no trailing separator. -/
def iriKey (iri : String) : String :=
  let s := if iri.startsWith "https://" then (iri.drop 8).toString
    else if iri.startsWith "http://" then (iri.drop 7).toString else iri
  let s := s.replace "#" "/"
  let s := s.replace "//" "/"
  let s := if s.endsWith "/" then (s.dropEnd 1).toString else s
  s

private def hexVal (c : Char) : Nat :=
  if c.isDigit then c.toNat - '0'.toNat
  else if 'a' ≤ c && c ≤ 'f' then c.toNat - 'a'.toNat + 10
  else if 'A' ≤ c && c ≤ 'F' then c.toNat - 'A'.toNat + 10
  else 0

/-- Parse one N-Triples line. Comments and blank lines give `none`. -/
def parseNTLine (line : String) : Except String (Option Triple) := do
  let cs := line.toList.toArray
  let n := cs.size
  let mut i := 0
  let skipWs (i : Nat) : Nat := Id.run do
    let mut j := i
    while j < n && (cs[j]! == ' ' || cs[j]! == '\t' || cs[j]! == '\r') do j := j + 1
    return j
  i := skipWs 0
  if i ≥ n || cs[i]! == '#' then return none
  -- read one term starting at i
  let readTerm (i : Nat) : Except String (Node × Nat) := do
    if i ≥ n then throw "unexpected end of line"
    let c := cs[i]!
    if c == '<' then
      let mut j := i + 1
      let mut acc : Array Char := #[]
      while j < n && cs[j]! != '>' do
        acc := acc.push cs[j]!
        j := j + 1
      if j ≥ n then throw "unterminated IRI"
      return (.iri (String.ofList acc.toList), j + 1)
    else if c == '_' then
      let mut j := i + 2
      let mut acc : Array Char := #[]
      while j < n && cs[j]! != ' ' && cs[j]! != '\t' do
        acc := acc.push cs[j]!
        j := j + 1
      return (.blank (String.ofList acc.toList), j)
    else if c == '"' then
      let mut j := i + 1
      let mut acc : Array Char := #[]
      while j < n && cs[j]! != '"' do
        if cs[j]! == '\\' && j + 1 < n then
          let e := cs[j+1]!
          if e == 'n' then acc := acc.push '\n'; j := j + 2
          else if e == 't' then acc := acc.push '\t'; j := j + 2
          else if e == 'r' then acc := acc.push '\r'; j := j + 2
          else if e == 'u' && j + 5 < n then
            let v := (List.range 4).foldl (fun a k => a * 16 + hexVal cs[j+2+k]!) 0
            acc := acc.push (Char.ofNat v); j := j + 6
          else if e == 'U' && j + 9 < n then
            let v := (List.range 8).foldl (fun a k => a * 16 + hexVal cs[j+2+k]!) 0
            acc := acc.push (Char.ofNat v); j := j + 10
          else acc := acc.push e; j := j + 2
        else
          acc := acc.push cs[j]!
          j := j + 1
      if j ≥ n then throw "unterminated literal"
      j := j + 1
      let mut dt := ""
      let mut lang := ""
      if j < n && cs[j]! == '@' then
        let mut k := j + 1
        let mut l : Array Char := #[]
        while k < n && cs[k]! != ' ' && cs[k]! != '\t' do
          l := l.push cs[k]!
          k := k + 1
        lang := String.ofList l.toList
        j := k
      else if j + 1 < n && cs[j]! == '^' && cs[j+1]! == '^' then
        let mut k := j + 3
        let mut l : Array Char := #[]
        while k < n && cs[k]! != '>' do
          l := l.push cs[k]!
          k := k + 1
        dt := String.ofList l.toList
        j := k + 1
      return (.lit (String.ofList acc.toList) dt lang, j)
    else throw s!"unexpected character '{c}'"
  let (s, i1) ← readTerm i
  let (p, i2) ← readTerm (skipWs i1)
  let (o, _) ← readTerm (skipWs i2)
  match p with
  | .iri pi => return some { s := s, p := pi, o := o }
  | _ => throw "predicate is not an IRI"

/-- Parse a whole N-Triples document; bad lines are returned with their number. -/
def parseNTriples (text : String) : Array Triple × Array String := Id.run do
  let mut out : Array Triple := #[]
  let mut bad : Array String := #[]
  let mut ln := 0
  for line in text.splitOn "\n" do
    ln := ln + 1
    match parseNTLine line with
    | .ok (some t) => out := out.push t
    | .ok none => pure ()
    | .error e => bad := bad.push s!"line {ln}: {e}"
  return (out, bad)

end MetaOntology
