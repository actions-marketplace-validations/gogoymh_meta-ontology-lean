/-!
# Regular expressions for `sh:pattern`

SHACL's `sh:pattern` and `sh:flags` use the regular expressions of XPath
`fn:matches`. This file reads the part of that language the shapes in the
wild use and matches with it, written here from the definitions, in core Lean:

* characters, `.`, escapes (`\n \r \t` and escaped metacharacters), the class
  escapes `\d \D \s \S \w \W`, character classes `[...]` and `[^...]` with
  ranges;
* groups `(...)` and `(?:...)`, alternatives `|`, anchors `^` and `$`;
* quantifiers `? * +`, `{n}`, `{n,}`, `{n,m}` (a reluctant `?` after one
  changes nothing for a yes/no match);
* the flags `i` (ignore case), `s` (`.` matches line ends too), `m` (`^` and
  `$` at every line), `x` (whitespace outside classes ignored) and `q` (the
  pattern is plain text).

Anything else (back references, `\p{..}`, `\i`, `\c`, class subtraction)
makes `compile` give `none`, and the reader then lists the pattern as unread
instead of guessing. `\d` is the ASCII digits and `\w` leaves out ASCII and
Latin-1 punctuation, separators and controls, a subset of XPath's Unicode
categories.

A match is a search, as in `fn:matches`: the pattern may match any part of
the text unless anchored. Matching runs Antimirov's partial derivatives, so a
pattern of size `k` keeps at most about `k` states per character and the time
is linear in the text.
-/

namespace MetaOntology
namespace RX

/-- One part of a character class: a range, or every character outside some ranges. -/
inductive Item where
  | range (lo hi : Char)
  | notIn (rs : List (Char × Char))
  deriving DecidableEq, Repr, Inhabited

def inRanges (rs : List (Char × Char)) (c : Char) : Bool := rs.any fun r => r.1 ≤ c && c ≤ r.2

def Item.has : Item → Char → Bool
  | .range lo hi, c => lo ≤ c && c ≤ hi
  | .notIn rs, c => !inRanges rs c

/-- A character class: its items, possibly negated. -/
structure Cls where
  neg : Bool := false
  items : List Item
  deriving DecidableEq, Repr, Inhabited

/-- `c` is in the class; with `icase`, a character in another case counts too. -/
def Cls.has (k : Cls) (icase : Bool) (c : Char) : Bool :=
  let base (x : Char) := k.items.any (·.has x)
  let pos := base c || (icase && (base c.toLower || base c.toUpper))
  if k.neg then !pos else pos

inductive Re where
  | nothing
  | eps
  | chr (k : Cls)
  | bol
  | eol
  | cat (a b : Re)
  | alt (a b : Re)
  | star (a : Re)
  deriving DecidableEq, Repr, Inhabited

def mkCat : Re → Re → Re
  | .eps, b => b
  | a, .eps => a
  | .nothing, _ => .nothing
  | _, .nothing => .nothing
  | a, b => .cat a b

/-- Matches the empty text here; `bs`/`be`: this place is a start/end (of the text, or of a line under `m`). -/
def nullable (bs be : Bool) : Re → Bool
  | .nothing => false
  | .eps => true
  | .chr _ => false
  | .bol => bs
  | .eol => be
  | .cat a b => nullable bs be a && nullable bs be b
  | .alt a b => nullable bs be a || nullable bs be b
  | .star _ => true

/-- Antimirov's partial derivatives: what is left to match after `c`, read here. -/
def pd (bs be icase : Bool) (c : Char) : Re → List Re
  | .nothing | .eps | .bol | .eol => []
  | .chr k => if k.has icase c then [.eps] else []
  | .cat a b => (pd bs be icase c a).map (mkCat · b) ++ (if nullable bs be a then pd bs be icase c b else [])
  | .alt a b => pd bs be icase c a ++ pd bs be icase c b
  | .star a => (pd bs be icase c a).map (mkCat · (.star a))

/-- Run the states over the rest of the text; `prev` is the character before. -/
def run (icase ml : Bool) : Option Char → List Char → List Re → Bool
  | prev, [], st => st.any (nullable (prev.isNone || (ml && prev == some '\n')) true)
  | prev, c :: cs, st =>
    let bs := prev.isNone || (ml && prev == some '\n')
    let be := ml && c == '\n'
    let st' := (st.flatMap (pd bs be icase c)).eraseDups
    if st'.isEmpty then false else run icase ml (some c) cs st'

/-! ## Reading a pattern -/

def single (c : Char) : Cls := { items := [.range c c] }
def anyCls : Cls := { neg := true, items := [] }

def digitR : List (Char × Char) := [('0', '9')]
def spaceR : List (Char × Char) := [(' ', ' '), ('\t', '\t'), ('\n', '\n'), ('\r', '\r')]
/-- Punctuation, separators and controls of ASCII and Latin-1: what `\w` leaves out. -/
def nonWordR : List (Char × Char) :=
  [(Char.ofNat 0, ' '), ('!', '#'), ('%', '*'), (',', '/'), (':', ';'), ('?', '@'), ('[', ']'), ('_', '_'),
   ('{', '{'), ('}', '}'), (Char.ofNat 0x7F, Char.ofNat 0xA1), (Char.ofNat 0xA7, Char.ofNat 0xA7),
   (Char.ofNat 0xAB, Char.ofNat 0xAB), (Char.ofNat 0xAD, Char.ofNat 0xAD), (Char.ofNat 0xB6, Char.ofNat 0xB7),
   (Char.ofNat 0xBB, Char.ofNat 0xBB), (Char.ofNat 0xBF, Char.ofNat 0xBF)]

/-- `\d \D \s \S \w \W` as class items. -/
def classEsc : Char → Option (List Item)
  | 'd' => some (digitR.map fun r => .range r.1 r.2)
  | 'D' => some [.notIn digitR]
  | 's' => some (spaceR.map fun r => .range r.1 r.2)
  | 'S' => some [.notIn spaceR]
  | 'w' => some [.notIn nonWordR]
  | 'W' => some (nonWordR.map fun r => .range r.1 r.2)
  | _ => none

/-- A single-character escape: `\n \r \t` and an escaped metacharacter. -/
def charEsc : Char → Option Char
  | 'n' => some '\n'
  | 'r' => some '\r'
  | 't' => some '\t'
  | c => if "\\|.-^?*+{}()[]$".contains c then some c else none

/-- One item whose first character `lo` is read: the range `lo-hi`, or `lo` alone. -/
def rangeFrom (lo : Char) : List Char → Option (Item × List Char)
  | '-' :: '[' :: _ => none
  | rest@('-' :: ']' :: _) => some (.range lo lo, rest)
  | '-' :: '\\' :: e :: r2 => do
    let hi ← charEsc e
    if hi < lo then none else some (.range lo hi, r2)
  | '-' :: hi :: r2 => if hi < lo then none else some (.range lo hi, r2)
  | rest => some (.range lo lo, rest)

/-- The items of a class after `[` (and `^`), up to `]`. -/
def pClassItems : Nat → List Char → Option (List Item × List Char)
  | 0, _ => none
  | _, [] => none
  | _, ']' :: rest => some ([], rest)
  | _, '[' :: _ => none
  | n + 1, '\\' :: e :: rest =>
    match classEsc e with
    | some its => (pClassItems n rest).map fun (more, r) => (its ++ more, r)
    | none => do
      let c ← charEsc e
      let (it, r) ← rangeFrom c rest
      let (more, r2) ← pClassItems n r
      pure (it :: more, r2)
  | n + 1, c :: rest => do
    let (it, r) ← rangeFrom c rest
    let (more, r2) ← pClassItems n r
    pure (it :: more, r2)

def pDigits (cs : List Char) : Option (Nat × List Char) :=
  let ds := cs.takeWhile Char.isDigit
  if ds.isEmpty || ds.length > 4 then none else some ((String.ofList ds).toNat!, cs.drop ds.length)

def rep (a : Re) : Nat → Re
  | 0 => .eps
  | n + 1 => mkCat a (rep a n)

/-- The longest repetition a pattern may ask for. -/
def maxRep : Nat := 255

/-- A quantifier after an atom, if any. -/
def quant (a : Re) (cs : List Char) : Option (Re × List Char) := do
  let (r, rest) ← match cs with
    | '?' :: rest => some (Re.alt .eps a, rest)
    | '*' :: rest => some (Re.star a, rest)
    | '+' :: rest => some (mkCat a (.star a), rest)
    | '{' :: rest => do
      let (lo, r1) ← pDigits rest
      match r1 with
      | '}' :: r2 => if lo > maxRep then none else some (rep a lo, r2)
      | ',' :: '}' :: r2 => if lo > maxRep then none else some (mkCat (rep a lo) (.star a), r2)
      | ',' :: r2 => do
        let (hi, r3) ← pDigits r2
        match r3 with
        | '}' :: r4 =>
          if hi < lo || hi > maxRep then none
          else some (mkCat (rep a lo) (rep (.alt .eps a) (hi - lo)), r4)
        | _ => none
      | _ => none
    | _ => some (a, cs)
  -- a reluctant quantifier matches the same texts
  if rest == cs then some (r, rest) else
  match rest with
  | '?' :: r2 => some (r, r2)
  | _ => some (r, rest)

mutual
/-- Alternatives `a|b|...`. -/
def pAlt (dotAll : Bool) : Nat → List Char → Option (Re × List Char)
  | 0, _ => none
  | n + 1, cs => do
    let (a, rest) ← pBranch dotAll n cs
    match rest with
    | '|' :: rest' =>
      let (b, r2) ← pAlt dotAll n rest'
      pure (.alt a b, r2)
    | _ => pure (a, rest)

/-- A sequence of pieces, up to `|`, `)` or the end. -/
def pBranch (dotAll : Bool) : Nat → List Char → Option (Re × List Char)
  | 0, _ => none
  | n + 1, cs =>
    match cs with
    | [] => some (.eps, [])
    | '|' :: _ | ')' :: _ => some (.eps, cs)
    | _ => do
      let (a, rest) ← pAtom dotAll n cs
      let (a', rest') ← quant a rest
      let (b, r2) ← pBranch dotAll n rest'
      pure (mkCat a' b, r2)

/-- One atom: a character, a class, a group or an anchor. -/
def pAtom (dotAll : Bool) : Nat → List Char → Option (Re × List Char)
  | 0, _ => none
  | n + 1, cs =>
    match cs with
    | '(' :: '?' :: ':' :: rest => do
      let (a, r) ← pAlt dotAll n rest
      match r with | ')' :: r' => some (a, r') | _ => none
    | '(' :: '?' :: _ => none
    | '(' :: rest => do
      let (a, r) ← pAlt dotAll n rest
      match r with | ')' :: r' => some (a, r') | _ => none
    | '[' :: '^' :: rest => do
      let (its, r) ← pClassItems (rest.length + 1) rest
      if its.isEmpty then none else some (.chr { neg := true, items := its }, r)
    | '[' :: rest => do
      let (its, r) ← pClassItems (rest.length + 1) rest
      if its.isEmpty then none else some (.chr { items := its }, r)
    | '.' :: rest =>
      some (.chr (if dotAll then anyCls else { neg := true, items := [.range '\n' '\n', .range '\r' '\r'] }), rest)
    | '^' :: rest => some (.bol, rest)
    | '$' :: rest => some (.eol, rest)
    | '\\' :: e :: rest =>
      match classEsc e with
      | some its => some (.chr { items := its }, rest)
      | none => (charEsc e).map fun c => (.chr (single c), rest)
    | c :: rest => if "*+?{}()[]|\\".contains c then none else some (.chr (single c), rest)
    | [] => none
end

/-- With the `x` flag: whitespace outside classes is dropped. -/
def dropSpace : Bool → List Char → List Char
  | _, [] => []
  | inCls, '\\' :: c :: rest => '\\' :: c :: dropSpace inCls rest
  | false, '[' :: rest => '[' :: dropSpace true rest
  | true, ']' :: rest => ']' :: dropSpace false rest
  | false, c :: rest => if c == ' ' || c == '\t' || c == '\n' || c == '\r' then dropSpace false rest else c :: dropSpace false rest
  | true, c :: rest => c :: dropSpace true rest

/-- A compiled pattern: the expression wrapped for search, and the flags matching needs. -/
structure Regex where
  re : Re
  icase : Bool
  multiline : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Read `sh:pattern` with `sh:flags`; `none` for what this file does not read. -/
def compile (pattern flags : String) : Option Regex := do
  let fs := flags.toList
  if !fs.all ("smixq".contains ·) then none
  let cs := pattern.toList
  let body ← if fs.contains 'q' then some (cs.foldr (fun c r => mkCat (.chr (single c)) r) Re.eps) else do
    let cs := if fs.contains 'x' then dropSpace false cs else cs
    let (r, rest) ← pAlt (fs.contains 's') (4 * cs.length + 8) cs
    if rest.isEmpty then some r else none
  let any := Re.star (.chr anyCls)
  pure { re := mkCat any (mkCat body any), icase := fs.contains 'i', multiline := fs.contains 'm' }

/-- The text matches somewhere (XPath `fn:matches`). -/
def Regex.test (r : Regex) (s : String) : Bool := run r.icase r.multiline none s.toList [r.re]

end RX
end MetaOntology
