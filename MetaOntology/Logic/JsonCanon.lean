import Lean.Data.Json
import MetaOntology.Logic.Sha256

/-!
# Canonical JSON

`canonicalJson` matches CPython `json.dumps(..., sort_keys=True, separators=(",", ":"),
ensure_ascii=False)` for the values a certificate contains: objects, arrays,
strings, booleans, null, and integers. Object keys are already ordered by
Lean's JSON tree map, which uses the same code-point order as Python.
-/

namespace MetaOntology

open Lean (Json JsonNumber)

private def hex4 (n : Nat) : String :=
  let d (k : Nat) : Char := "0123456789abcdef".toList.getD ((n / k) % 16) '0'
  String.ofList [d 4096, d 256, d 16, d 1]

/-- Escape one string the way Python's JSON encoder does with `ensure_ascii=False`. -/
def jsonEscape (s : String) : String := Id.run do
  let mut out : Array Char := #['"']
  for c in s.toList do
    let n := c.toNat
    if c == '"' then
      out := out.push '\\'; out := out.push '"'
    else if c == '\\' then
      out := out.push '\\'; out := out.push '\\'
    else if n == 8 then
      out := out.push '\\'; out := out.push 'b'
    else if n == 12 then
      out := out.push '\\'; out := out.push 'f'
    else if c == '\n' then
      out := out.push '\\'; out := out.push 'n'
    else if c == '\r' then
      out := out.push '\\'; out := out.push 'r'
    else if c == '\t' then
      out := out.push '\\'; out := out.push 't'
    else if n < 32 then
      for ch in ("\\u" ++ hex4 n).toList do
        out := out.push ch
    else
      out := out.push c
  out := out.push '"'
  return String.ofList out.toList

partial def canonicalJson (j : Json) : String :=
  match j with
  | .null => "null"
  | .bool true => "true"
  | .bool false => "false"
  | .num n => toString n
  | .str s => jsonEscape s
  | .arr xs =>
    "[" ++ ",".intercalate (xs.toList.map canonicalJson) ++ "]"
  | .obj kvs =>
    let parts := kvs.foldl (init := (#[] : Array String)) fun acc k v =>
      acc.push (jsonEscape k ++ ":" ++ canonicalJson v)
    "{" ++ ",".intercalate parts.toList ++ "}"

/-- Drop one object key. Other JSON values are returned unchanged. -/
def jsonErase (j : Json) (key : String) : Json :=
  match j with
  | .obj kvs =>
    let pairs := kvs.foldl (init := (#[] : Array (String × Json))) fun acc k v =>
      if k == key then acc else acc.push (k, v)
    Json.mkObj pairs.toList
  | other => other

/-- A JSON number that is a non-negative integer, written without a sign, decimal point, or exponent. -/
def jsonNat? (n : Lean.JsonNumber) : Option Nat :=
  if n.exponent == 0 && n.mantissa ≥ 0 then some n.mantissa.toNat else none

partial def nonIntegerPaths (j : Json) (path : String := "$") : Array String :=
  match j with
  | .num n => if (jsonNat? n).isSome then #[] else #[path]
  | .arr xs => Id.run do
    let mut out : Array String := #[]
    for i in [0:xs.size] do
      out := out ++ nonIntegerPaths xs[i]! s!"{path}[{i}]"
    return out
  | .obj kvs =>
    kvs.foldl (init := (#[] : Array String)) fun acc k v =>
      acc ++ nonIntegerPaths v s!"{path}.{k}"
  | _ => #[]

/-- Scan raw JSON and reject a number token that carries a sign, a decimal point, or an exponent.
Lean's parser folds a positive exponent into an integer, so the spelling has to be checked on the text. -/
def scanJsonNumberSpellings (s : String) : Except String Unit := Id.run do
  let cs := s.toList.toArray
  let mut i := 0
  let mut inStr := false
  let mut esc := false
  while i < cs.size do
    let c := cs[i]!
    if inStr then
      if esc then
        esc := false
      else if c == '\\' then
        esc := true
      else if c == '"' then
        inStr := false
      i := i + 1
    else if c == '"' then
      inStr := true
      i := i + 1
    else if c == '-' || c.isDigit then
      let start := i
      i := i + 1
      while i < cs.size && (cs[i]!.isDigit || cs[i]! == '.' || cs[i]! == 'e' || cs[i]! == 'E' || cs[i]! == '+' || cs[i]! == '-') do
        i := i + 1
      let mut chars : List Char := []
      for j in [start:i] do
        chars := chars ++ [cs[j]!]
      let tok := String.ofList chars
      let bad := tok.toList.any fun ch => ch == '-' || ch == '.' || ch == 'e' || ch == 'E' || ch == '+'
      let leadingZero := match tok.toList with
        | '0' :: _ :: _ => true
        | _ => false
      if bad || leadingZero then
        return .error s!"non-integer number '{tok}'"
    else
      i := i + 1
  return .ok ()

end MetaOntology
