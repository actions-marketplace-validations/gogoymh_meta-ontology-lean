import Lean.Data.Json
import Std.Data.HashMap
import Std.Data.HashSet

/-! Small helpers shared by readers, engine and reports. -/

namespace MetaOntology

open Lean

/-- Lowercase hex of a 64-bit hash, 12 characters. -/
def hex12 (h : UInt64) : String :=
  let digits := "0123456789abcdef".toList
  let rec go (n : Nat) (k : Nat) (acc : List Char) : List Char :=
    match k with
    | 0 => acc
    | k + 1 => go (n / 16) k ((digits[n % 16]!) :: acc)
  String.ofList (go h.toNat 12 [])

/-- The first `n` characters. -/
def takeS (s : String) (n : Nat) : String := String.ofList (s.toList.take n)

/-- Stable short hash of a string. -/
def shortHash (s : String) : String := hex12 (hash s)

/-- Last segment of an IRI after `#` or `/`. -/
def localName (iri : String) : String :=
  let s := if iri.endsWith "/" || iri.endsWith "#" then (iri.dropEnd 1).toString else iri
  let parts := s.splitOn "#"
  let last := parts.getLast!
  let parts2 := last.splitOn "/"
  let l := parts2.getLast!
  if l.contains ':' && !(l.startsWith "http") then (l.splitOn ":").getLast! else l

/-- Lowercase, keep letters and digits only: used to compare names. -/
def nameKey (s : String) : String :=
  String.ofList (s.toList.filter Char.isAlphanum |>.map Char.toLower)

def jStr (j : Json) (k : String) : Option String :=
  match (j.getObjValD k).getStr? with
  | .ok s => some s
  | .error _ => none

def jArr (j : Json) (k : String) : Array Json :=
  match (j.getObjValD k).getArr? with
  | .ok a => a
  | .error _ => #[]

def jNum (j : Json) (k : String) : Option Float :=
  match j.getObjValD k with
  | .num n => some n.toFloat
  | _ => none

def jBool (j : Json) (k : String) : Option Bool :=
  match j.getObjValD k with
  | .bool b => some b
  | _ => none

def jStrs (j : Json) (k : String) : Array String :=
  (jArr j k).filterMap fun x => match x.getStr? with
    | .ok s => some s
    | .error _ => none

/-- Insertion sort-free stable sort by a string key. -/
def sortBy {α} (xs : Array α) (key : α → String) : Array α :=
  xs.qsort fun a b => key a < key b

/-- Join with a separator. -/
def joinWith (sep : String) (xs : List String) : String := sep.intercalate xs

/-- Format a ratio with three decimals, deterministic. -/
def fmt3 (num den : Nat) : String :=
  if den = 0 then "0.000" else
  let v := (num * 1000 + den / 2) / den
  let i := v / 1000
  let f := v % 1000
  let fs := toString f
  let pad := String.ofList (List.replicate (3 - fs.length) '0')
  s!"{i}.{pad}{fs}"

/-- Rational number as JSON with three decimals. -/
def ratioJson (num den : Nat) : Json :=
  match Json.parse (fmt3 num den) with
  | .ok j => j
  | .error _ => Json.null

/-- Newlines and runs of spaces as single spaces: messages stay on one line. -/
def oneLine (s : String) : String := Id.run do
  let mut out := ""
  let mut sp := false
  for c in s.toList do
    if c == '\n' || c == '\r' || c == ' ' || c == '\t' then sp := true
    else
      if sp && !out.isEmpty then out := out.push ' '
      sp := false
      out := out.push c
  return out

def logLine (msg : String) : IO Unit := IO.eprintln s!"[meta-ontology] {msg}"

/-- Log how long one step took since `t0` (from `IO.monoMsNow`), as
`[meta-ontology] time: <step> <ms> ms`, with an optional detail that names what
the step produced (it also keeps the step's result computed before the line).
Returns the time now, the start of the next step. -/
def logTime (step : String) (t0 : Nat) (detail : String := "") : IO Nat := do
  let t ← IO.monoMsNow
  logLine s!"time: {step} {t - t0} ms{if detail.isEmpty then "" else s!" ({detail})"}"
  return t

end MetaOntology
