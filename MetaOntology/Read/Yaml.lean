import MetaOntology.Read.Util

/-!
# A YAML subset, read into `Lean.Json`

LinkML schemas and Neo4j ontology models (OGS) are written in YAML. Lean has no
YAML reader, so this file reads the part of YAML 1.2 these files use, in core
Lean, with no dependency:

- block mappings and block sequences by indentation, a sequence item that starts
  a mapping (`- name: x`), and a sequence at the same indentation as its key;
- flow sequences and flow mappings (`[a, b]`, `{a: 1, b: [c]}`), also over
  several lines;
- plain scalars (folded over continuation lines), `'single'` and `"double"`
  quoted scalars with their escapes, and block scalars `|` and `>` with the
  `-`/`+` chomping indicators;
- comments, a leading `---` and a final `...`.

Scalars become JSON values as the YAML 1.2 core schema says: `true`/`false`,
`null`/`~`/empty, and decimal numbers; everything else, and every quoted
scalar, is a string. Anchors, aliases, tags, complex keys and several documents
in one file are not part of the subset: each one met is listed in the notes the
parser returns, which a reader turns into `unread` lines, so nothing is dropped
without a word.
-/

namespace MetaOntology

namespace Yaml

open Lean

/-- One line: its indentation, its text after the indentation with the comment
removed and trailing blanks trimmed, and its raw text (for block scalars). -/
structure Line where
  indent : Nat
  text : String
  raw : String
  deriving Inhabited, Repr

def isBlank (c : Char) : Bool := c == ' ' || c == '\t'

/-- Remove a `#` comment that is outside quotes and starts the line or follows
a blank. -/
def stripComment (s : String) : String := Id.run do
  let cs := s.toList.toArray
  let mut inS := false
  let mut inD := false
  let mut i := 0
  while i < cs.size do
    let c := cs[i]!
    if inD then
      if c == '\\' then i := i + 1
      else if c == '"' then inD := false
    else if inS then
      if c == '\'' then inS := false
    else if c == '"' && (i == 0 || isBlank cs[i-1]! || cs[i-1]! == '[' || cs[i-1]! == '{' || cs[i-1]! == ',' || cs[i-1]! == ':') then inD := true
    else if c == '\'' && (i == 0 || isBlank cs[i-1]! || cs[i-1]! == '[' || cs[i-1]! == '{' || cs[i-1]! == ',' || cs[i-1]! == ':') then inS := true
    else if c == '#' && (i == 0 || isBlank cs[i-1]!) then
      return String.ofList (cs.extract 0 i).toList
    i := i + 1
  return s

def rtrim (s : String) : String :=
  String.ofList (s.toList.reverse.dropWhile (fun c => isBlank c || c == '\r')).reverse

def ltrim (s : String) : String := String.ofList (s.toList.dropWhile isBlank)

def trim (s : String) : String := ltrim (rtrim s)

/-- Split text into lines with their indentation. -/
def lines (text : String) : Array Line := Id.run do
  let text := if text.startsWith "\uFEFF" then (text.drop 1).toString else text
  let mut out : Array Line := #[]
  for raw0 in text.splitOn "\n" do
    let raw := rtrim raw0
    let ind := (raw.toList.takeWhile (· == ' ')).length
    let body := (raw.drop ind).toString
    let t := rtrim (stripComment body)
    out := out.push { indent := ind, text := t, raw := raw }
  return out

/-- A scalar as the core schema reads it. -/
def plainValue (s : String) : Json :=
  match s with
  | "true" | "True" | "TRUE" => .bool true
  | "false" | "False" | "FALSE" => .bool false
  | "null" | "Null" | "NULL" | "~" | "" => .null
  | _ =>
    let body := if s.startsWith "-" || s.startsWith "+" then (s.drop 1).toString else s
    if !body.isEmpty && body.all Char.isDigit && body.length ≤ 18 then
      match s.toInt? with
      | some n => .num (JsonNumber.fromInt n)
      | none => .str s
    else
      let parts := body.splitOn "."
      if parts.length == 2 && parts.all (fun q => !q.isEmpty && q.all Char.isDigit) && body.length ≤ 18 then
        match Json.parse s with
        | .ok (.num n) => .num n
        | _ => .str s
      else .str s

/-- Read a double-quoted scalar starting at `i` (on the opening quote); returns
the text and the position after the closing quote. -/
def readDouble (cs : Array Char) (i0 : Nat) : String × Nat := Id.run do
  let mut i := i0 + 1
  let mut out := ""
  while i < cs.size && cs[i]! != '"' do
    let c := cs[i]!
    if c == '\\' && i + 1 < cs.size then
      let e := cs[i+1]!
      i := i + 2
      match e with
      | 'n' => out := out.push '\n'
      | 't' => out := out.push '\t'
      | 'r' => out := out.push '\r'
      | '0' => out := out.push (Char.ofNat 0)
      | '"' => out := out.push '"'
      | '\\' => out := out.push '\\'
      | '/' => out := out.push '/'
      | ' ' => out := out.push ' '
      | 'u' | 'x' | 'U' =>
        let n := if e == 'x' then 2 else if e == 'u' then 4 else 8
        let hex := String.ofList (cs.extract i (i + n)).toList
        let v := hex.foldl (fun acc ch =>
          let d := if ch.isDigit then ch.toNat - '0'.toNat
            else if 'a' ≤ ch && ch ≤ 'f' then ch.toNat - 'a'.toNat + 10
            else if 'A' ≤ ch && ch ≤ 'F' then ch.toNat - 'A'.toNat + 10 else 0
          acc * 16 + d) 0
        out := out.push (Char.ofNat v)
        i := i + n
      | other => out := (out.push '\\').push other
    else
      out := out.push c
      i := i + 1
  return (out, i + 1)

/-- Read a single-quoted scalar (`''` is one quote). -/
def readSingle (cs : Array Char) (i0 : Nat) : String × Nat := Id.run do
  let mut i := i0 + 1
  let mut out := ""
  while i < cs.size do
    let c := cs[i]!
    if c == '\'' then
      if i + 1 < cs.size && cs[i+1]! == '\'' then
        out := out.push '\''; i := i + 2
      else break
    else
      out := out.push c; i := i + 1
  return (out, i + 1)

/-- A scalar written on one line (possibly folded from several): quoted or plain. -/
def scalarOf (s : String) : Json :=
  let t := trim s
  let cs := t.toList.toArray
  if cs.size ≥ 2 && cs[0]! == '"' then .str (readDouble cs 0).1
  else if cs.size ≥ 2 && cs[0]! == '\'' then .str (readSingle cs 0).1
  else plainValue t

/-! ## Flow collections -/

def skipWs (cs : Array Char) (i0 : Nat) : Nat := Id.run do
  let mut i := i0
  while i < cs.size && (isBlank cs[i]! || cs[i]! == '\n' || cs[i]! == '\r') do i := i + 1
  return i

/-- Read a flow node at `i`: `[...]`, `{...}` or a scalar ending at `,` `]` `}`. -/
partial def flowNode (cs : Array Char) (i0 : Nat) : Json × Nat :=
  let i := skipWs cs i0
  if i ≥ cs.size then (.null, i)
  else
    let c := cs[i]!
    if c == '[' then flowSeq cs (i + 1) #[]
    else if c == '{' then flowMap cs (i + 1) #[]
    else if c == '"' then let (s, j) := readDouble cs i; (.str s, j)
    else if c == '\'' then let (s, j) := readSingle cs i; (.str s, j)
    else
      let rec go (j : Nat) : Nat :=
        if j < cs.size && cs[j]! != ',' && cs[j]! != ']' && cs[j]! != '}' &&
           !(cs[j]! == ':' && (j + 1 ≥ cs.size || isBlank cs[j+1]! || cs[j+1]! == ',' || cs[j+1]! == ']' || cs[j+1]! == '}'))
        then go (j + 1) else j
      let j := go i
      (plainValue (trim (String.ofList (cs.extract i j).toList)), j)
where
  flowSeq (cs : Array Char) (i0 : Nat) (acc : Array Json) : Json × Nat :=
    let i := skipWs cs i0
    if i ≥ cs.size then (.arr acc, i)
    else if cs[i]! == ']' then (.arr acc, i + 1)
    else if cs[i]! == ',' then flowSeq cs (i + 1) acc
    else
      let (v, j) := flowNode cs i
      let j' := skipWs cs j
      -- `[a: b]` is a one-pair mapping
      if j' < cs.size && cs[j']! == ':' then
        let (w, k) := flowNode cs (j' + 1)
        let key := match v with | .str s => s | other => other.compress
        flowSeq cs k (acc.push (Json.mkObj [(key, w)]))
      else if j' == i then (.arr acc, cs.size)
      else flowSeq cs j' (acc.push v)
  flowMap (cs : Array Char) (i0 : Nat) (acc : Array (String × Json)) : Json × Nat :=
    let i := skipWs cs i0
    let done (m : Array (String × Json)) := Json.mkObj m.toList
    if i ≥ cs.size then (done acc, i)
    else if cs[i]! == '}' then (done acc, i + 1)
    else if cs[i]! == ',' then flowMap cs (i + 1) acc
    else
      let (k, j) := flowNode cs i
      let key := match k with | .str s => s | .null => "" | other => other.compress
      let j' := skipWs cs j
      if j' < cs.size && cs[j']! == ':' then
        let (v, l) := flowNode cs (j' + 1)
        flowMap cs l (acc.push (key, v))
      else if j' == i then (done acc, cs.size)
      else flowMap cs j' (acc.push (key, .null))

/-- Brackets still open in a flow text (outside quotes). -/
def flowDepth (s : String) : Int := Id.run do
  let mut d : Int := 0
  let mut inS := false
  let mut inD := false
  let mut esc := false
  for c in s.toList do
    if inD then
      if esc then esc := false
      else if c == '\\' then esc := true
      else if c == '"' then inD := false
    else if inS then
      if c == '\'' then inS := false
    else if c == '"' then inD := true
    else if c == '\'' then inS := true
    else if c == '[' || c == '{' then d := d + 1
    else if c == ']' || c == '}' then d := d - 1
  return d

/-! ## Block structure -/

/-- Where the `key:` of a mapping line ends: the position of the `:` that is
followed by a blank or ends the line, outside quotes and brackets. -/
def keyColon (s : String) : Option Nat := Id.run do
  let cs := s.toList.toArray
  if cs.size == 0 then return none
  if cs[0]! == '[' || cs[0]! == '{' || cs[0]! == '|' || cs[0]! == '>' then return none
  let mut i := 0
  if cs[0]! == '"' then i := (readDouble cs 0).2
  else if cs[0]! == '\'' then i := (readSingle cs 0).2
  while i < cs.size do
    let c := cs[i]!
    if c == ':' && (i + 1 == cs.size || isBlank cs[i+1]!) then return some i
    if c == '#' && i > 0 && isBlank cs[i-1]! then return none
    i := i + 1
  return none

def isSeqItem (t : String) : Bool := t == "-" || t.startsWith "- " || t.startsWith "-\t"

structure St where
  ls : Array Line
  notes : Array String := #[]

/-- The next line at or after `i` that is not blank. -/
def nextLine (ls : Array Line) (i0 : Nat) : Nat := Id.run do
  let mut i := i0
  while i < ls.size && ls[i]!.text.isEmpty do i := i + 1
  return i

/-- A block scalar (`|` or `>`) whose header is `hdr`, with lines after `i0`
deeper than `parent`. -/
def blockScalar (ls : Array Line) (i0 parent : Nat) (hdr : String) : String × Nat := Id.run do
  let folded := hdr.startsWith ">"
  let keep := hdr.contains '+'
  let strip := hdr.contains '-'
  let mut i := i0
  let mut body : Array String := #[]
  let mut ind : Option Nat := none
  while i < ls.size do
    let l := ls[i]!
    if l.raw.all isBlank then
      body := body.push ""; i := i + 1
    else if l.indent > parent then
      let n := ind.getD l.indent
      ind := some n
      body := body.push ((l.raw.drop (min n l.indent)).toString)
      i := i + 1
    else break
  -- trailing empty lines belong to the chomping, not to the text
  let mut trail := 0
  while trail < body.size && body[body.size - 1 - trail]! == "" do trail := trail + 1
  let core := body.extract 0 (body.size - trail)
  let text :=
    if folded then Id.run do
      let mut s := ""
      let mut k := 0
      while k < core.size do
        let ln := core[k]!
        if k > 0 then
          let prev := core[k-1]!
          if ln == "" then s := s.push '\n'
          else if prev == "" || ln.startsWith " " || prev.startsWith " " then pure ()
          else s := s.push ' '
        s := s ++ ln
        k := k + 1
      return s
    else "\n".intercalate core.toList
  let text := if strip || core.isEmpty then text
    else if keep then text ++ String.ofList (List.replicate (trail + 1) '\n')
    else text ++ "\n"
  -- the lines eaten by the block scalar end at the last non-blank line
  let mut endI := i
  while endI > i0 && ls[endI - 1]!.raw.all isBlank do endI := endI - 1
  return (text, endI)

/-- An anchor (`&a`) or tag (`!t`) before a value: the value without it (the
note says it was there). -/
def dropProperty (v : String) : String :=
  if v.startsWith "&" || v.startsWith "!" then trim (String.ofList (v.toList.dropWhile (· != ' ')))
  else v

mutual

/-- A node whose first line is at `i` (already known not to be blank) and is
deeper than `parent`. -/
partial def node (st : St) (i : Nat) (parent : Int) : St × Json × Nat :=
  let i := nextLine st.ls i
  if i ≥ st.ls.size then (st, .null, i)
  else
    let l := st.ls[i]!
    if (l.indent : Int) ≤ parent then (st, .null, i)
    else if isSeqItem l.text then seq st i l.indent
    else if (keyColon l.text).isSome then mapping st i l.indent
    else scalarLines st i parent

/-- Plain or quoted scalar lines, folded with blanks; or a flow collection. -/
partial def scalarLines (st : St) (i : Nat) (parent : Int) : St × Json × Nat :=
  let l := st.ls[i]!
  if l.text.startsWith "[" || l.text.startsWith "{" then
    let (txt, j) := gatherFlow st.ls i l.text
    let (v, _) := flowNode txt.toList.toArray 0
    (st, v, j)
  else
    let (txt, j) := gatherPlain st.ls (i + 1) parent l.text
    (noteSpecial st txt, scalarOf (dropProperty txt), j)

partial def gatherFlow (ls : Array Line) (i : Nat) (start : String) : String × Nat := Id.run do
  let mut txt := start
  let mut j := i + 1
  while flowDepth txt > 0 && j < ls.size do
    txt := txt ++ " " ++ ls[j]!.text
    j := j + 1
  return (txt, j)

/-- Continuation lines of a plain scalar: deeper than `parent`, not a key or item. -/
partial def gatherPlain (ls : Array Line) (j0 : Nat) (parent : Int) (start : String) : String × Nat := Id.run do
  let mut txt := start
  let mut j := j0
  let quoted := start.startsWith "\"" || start.startsWith "'"
  let mut closed := !quoted || (quoted && start.length ≥ 2 && start.endsWith (String.singleton (start.toList.headD '"')) && !start.endsWith "\\\"")
  while j < ls.size do
    let k := nextLine ls j
    if k ≥ ls.size then break
    let l := ls[k]!
    if (l.indent : Int) ≤ parent then break
    if closed && quoted then break
    if !quoted && (isSeqItem l.text || (keyColon l.text).isSome) then break
    txt := txt ++ (if k > j then "\n" else " ") ++ (if quoted then l.raw.trimAsciiStart.toString else l.text)
    if quoted then
      let q := start.toList.headD '"'
      closed := l.text.endsWith (String.singleton q)
    j := k + 1
  return (txt, j)

/-- A block sequence whose items start at column `ind`. -/
partial def seq (st0 : St) (i0 : Nat) (ind : Nat) : St × Json × Nat := Id.run do
  let mut st := st0
  let mut i := i0
  let mut items : Array Json := #[]
  while true do
    i := nextLine st.ls i
    if i ≥ st.ls.size then break
    let l := st.ls[i]!
    if l.indent != ind || !isSeqItem l.text then break
    let rest := (l.text.drop 1).toString
    let pad := (rest.toList.takeWhile isBlank).length
    let body := (rest.drop pad).toString
    if body.isEmpty then
      let (st', v, j) := node st (i + 1) ind
      st := st'; items := items.push v; i := j
    else
      -- the rest of the line is a node at column ind + 1 + pad
      let col := ind + 1 + pad
      let ls := st.ls.set! i { indent := col, text := body, raw := String.ofList (List.replicate col ' ') ++ body }
      let (st', v, j) := node { st with ls := ls } i ind
      st := st'; items := items.push v; i := j
  return (st, .arr items, i)

/-- A block mapping whose keys start at column `ind`. -/
partial def mapping (st0 : St) (i0 : Nat) (ind : Nat) : St × Json × Nat := Id.run do
  let mut st := st0
  let mut i := i0
  let mut kvs : Array (String × Json) := #[]
  while true do
    i := nextLine st.ls i
    if i ≥ st.ls.size then break
    let l := st.ls[i]!
    if l.indent != ind then break
    let some c := keyColon l.text | break
    let keyRaw := trim (String.ofList (l.text.toList.take c))
    let key := match scalarOf keyRaw with
      | .str s => s
      | .null => keyRaw
      | other => other.compress
    if keyRaw.startsWith "?" then st := { st with notes := st.notes.push s!"line {i+1}: complex mapping key" }
    let value0 := trim (String.ofList (l.text.toList.drop (c + 1)))
    st := noteSpecial st value0
    let value := dropProperty value0
    if value.isEmpty then
      let j := nextLine st.ls (i + 1)
      if j < st.ls.size && st.ls[j]!.indent == ind && isSeqItem st.ls[j]!.text then
        let (st', v, k) := seq st j ind
        st := st'; kvs := kvs.push (key, v); i := k
      else
        let (st', v, k) := node st (i + 1) ind
        st := st'; kvs := kvs.push (key, v); i := k
    else if value.startsWith "|" || value.startsWith ">" then
      let (txt, k) := blockScalar st.ls (i + 1) ind value
      kvs := kvs.push (key, .str txt); i := k
    else if value.startsWith "[" || value.startsWith "{" then
      let (txt, k) := gatherFlow st.ls i value
      kvs := kvs.push (key, (flowNode txt.toList.toArray 0).1); i := k
    else
      let (txt, k) := gatherPlain st.ls (i + 1) ind value
      kvs := kvs.push (key, scalarOf txt); i := k
  return (st, Json.mkObj kvs.toList, i)

/-- Anchors, aliases and tags are outside the subset: note them. -/
partial def noteSpecial (st : St) (v : String) : St :=
  if v.startsWith "&" then { st with notes := st.notes.push s!"anchor {v.takeWhile (· != ' ')}" }
  else if v.startsWith "*" then { st with notes := st.notes.push s!"alias {v}" }
  else if v.startsWith "!" then { st with notes := st.notes.push s!"tag {v.takeWhile (· != ' ')}" }
  else st

end

/-- Read a YAML text: its value, and the constructs outside the subset that were
met (each kept as a note for `unread`). -/
def parse (text : String) : Json × Array String := Id.run do
  let mut ls := lines text
  let mut notes : Array String := #[]
  -- a directive or document marker is not content
  let mut start := 0
  while start < ls.size && (ls[start]!.text.isEmpty || ls[start]!.text.startsWith "%") do
    ls := ls.set! start { indent := 0, text := "", raw := "" }
    start := start + 1
  if start < ls.size && (ls[start]!.text == "---" || ls[start]!.text.startsWith "--- ") then
    ls := ls.set! start { indent := 0, text := "", raw := "" }
  let mut docs := 0
  for k in [0:ls.size] do
    if ls[k]!.indent == 0 && (ls[k]!.text == "---" || ls[k]!.text == "...") then
      if ls[k]!.text == "---" then docs := docs + 1
      ls := ls.set! k { indent := 0, text := "", raw := "" }
  if docs > 0 then notes := notes.push s!"{docs + 1} YAML documents in one file: read as one"
  let (st, v, _) := node { ls := ls } 0 (-1)
  return (v, notes ++ st.notes)

/-- A text that is a YAML block mapping at the top: its first content line is
`key:` or `key: value` at column 0. Turtle, N-Triples, Manchester and SQL never
start that way. -/
def looksLikeMapping (text : String) : Bool := Id.run do
  for l in lines text do
    if l.text.isEmpty || l.text == "---" || l.text.startsWith "%" then continue
    return l.indent == 0 && !l.text.startsWith "@" && !l.text.startsWith "<" &&
      (keyColon l.text).isSome && !(l.text.startsWith "Prefix:") && !(l.text.startsWith "PREFIX")
  return false

end Yaml

end MetaOntology
