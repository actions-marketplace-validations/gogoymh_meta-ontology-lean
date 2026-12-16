/-!
# Closed-world constraints

A rule can be meant two ways. An inference rule (an axiom) says what follows
from the data: OWL `allValuesFrom` makes every value a member of a class. A
constraint says what the data must already keep: SHACL `sh:class` says every
value must be stated, in the data, to be a member of a class, and infers
nothing. Read as an axiom, a constraint hides the very break it should catch.

This file defines constraints over a finite set of facts, what it means for
the facts to keep them (`Conforms`), and the check that lists every break
(`violations`). Two theorems tie them together:

* `cw_check_sound`: a check that lists a break means the facts do not conform;
* `cw_check_complete`: a check that lists none means the facts conform.

The command line runs `violations` itself on the facts it read, so the report
says exactly what these theorems are about. The definitions cover the SHACL
Core parts the readers accept: targets, `sh:path` (a property or its inverse),
counts, value tests (`sh:class`, `sh:datatype`, `sh:in`, `sh:nodeKind`,
lengths, languages, numeric bounds), `sh:hasValue`, `sh:node`, `sh:not`,
`sh:and`, `sh:or`, `sh:uniqueLang`, `sh:equals`, `sh:disjoint`, `sh:closed`
and `sh:deactivated`.
-/

namespace MetaOntology
namespace CW

/-- An RDF term. A literal always carries its datatype (`xsd:string` for a
plain one, `rdf:langString` for one with a language). -/
inductive Val where
  | iri (s : String)
  | blank (s : String)
  | lit (lex : String) (dt : String) (lang : String)
  deriving DecidableEq, Repr, Inhabited, Hashable

/-- One fact: subject, property, value. -/
structure Fact where
  s : Val
  p : String
  o : Val
  deriving DecidableEq, Repr, Inhabited

/-- A finite set of facts. -/
abbrev Graph := List Fact

def rdfType : String := "http://www.w3.org/1999/02/22-rdf-syntax-ns#type"
def subClassOf : String := "http://www.w3.org/2000/01/rdf-schema#subClassOf"
def xsdNs : String := "http://www.w3.org/2001/XMLSchema#"
def langString : String := "http://www.w3.org/1999/02/22-rdf-syntax-ns#langString"

/-- `sh:path`: a property, or its inverse. -/
inductive Path where
  | fwd (p : String)
  | inv (p : String)
  deriving DecidableEq, Repr, Inhabited

/-- The values reached from `f` along a path; a node shape (no path) has `f`
itself as its only value. -/
def values (g : Graph) (f : Val) : Option Path → List Val
  | none => [f]
  | some (.fwd p) => (g.filterMap fun t => if t.s = f ∧ t.p = p then some t.o else none).eraseDups
  | some (.inv p) => (g.filterMap fun t => if t.o = f ∧ t.p = p then some t.s else none).eraseDups

/-- The classes `v` is stated to be in. -/
def typesOf (g : Graph) (v : Val) : List Val :=
  g.filterMap fun t => if t.s = v ∧ t.p = rdfType then some t.o else none

/-- Classes one `rdfs:subClassOf` step above `acc`, not in it yet. -/
def superStep (g : Graph) (acc : List Val) : List Val :=
  g.filterMap fun t => if t.p = subClassOf ∧ t.s ∈ acc ∧ t.o ∉ acc then some t.o else none

/-- `acc` closed upwards under `rdfs:subClassOf`, at most `n` steps. -/
def closeUp (g : Graph) : Nat → List Val → List Val
  | 0, acc => acc
  | n + 1, acc =>
    match superStep g acc with
    | [] => acc
    | nxt => closeUp g n (acc ++ nxt.eraseDups)

/-- The classes `v` is in by the facts: its stated types and every class above
them (a SHACL instance). Enough steps for any chain of the facts. -/
def classesOf (g : Graph) (v : Val) : List Val :=
  closeUp g (g.length + 1) (typesOf g v).eraseDups

/-- `sh:nodeKind`. -/
inductive NodeKind where
  | iri | blank | lit | blankOrIri | blankOrLit | iriOrLit
  deriving DecidableEq, Repr, Inhabited

def NodeKind.admits : NodeKind → Val → Bool
  | .iri, .iri _ | .blank, .blank _ | .lit, .lit .. => true
  | .blankOrIri, .iri _ | .blankOrIri, .blank _ => true
  | .blankOrLit, .blank _ | .blankOrLit, .lit .. => true
  | .iriOrLit, .iri _ | .iriOrLit, .lit .. => true
  | _, _ => false

/-! ## Literals -/

def isDigitList (cs : List Char) : Bool := !cs.isEmpty && cs.all Char.isDigit

/-- An integer in decimal digits, with an optional sign. -/
def parseInt? (s : String) : Option Int :=
  match s.toList with
  | '-' :: cs => if isDigitList cs then some (-(Int.ofNat (String.ofList cs).toNat!)) else none
  | '+' :: cs => if isDigitList cs then some (Int.ofNat (String.ofList cs).toNat!) else none
  | cs => if isDigitList cs then some (Int.ofNat (String.ofList cs).toNat!) else none

/-- A decimal `m / 10^k`, read from `[+-]digits[.digits]`. -/
def parseDec? (s : String) : Option (Int × Nat) :=
  let (sign, cs) : Int × List Char := match s.toList with
    | '-' :: cs => (-1, cs) | '+' :: cs => (1, cs) | cs => (1, cs)
  let whole := cs.takeWhile (· != '.')
  let rest := cs.dropWhile (· != '.')
  match rest with
  | [] => if isDigitList whole then some (sign * Int.ofNat (String.ofList whole).toNat!, 0) else none
  | _ :: frac =>
    if (isDigitList whole || (whole.isEmpty && !frac.isEmpty)) && (frac.isEmpty || isDigitList frac) then
      some (sign * Int.ofNat (String.ofList (whole ++ frac)).toNat!, frac.length)
    else none

def integerDts : List String :=
  ["integer", "int", "long", "short", "byte", "nonNegativeInteger", "positiveInteger",
   "negativeInteger", "nonPositiveInteger", "unsignedInt", "unsignedLong", "unsignedShort",
   "unsignedByte"].map (xsdNs ++ ·)

def numericDts : List String := integerDts ++ ["decimal", "double", "float"].map (xsdNs ++ ·)

/-- The value range of an integer datatype. -/
def intRangeOk (dt : String) (n : Int) : Bool :=
  let l := dt.drop xsdNs.length |>.toString
  match l with
  | "int" => -2147483648 ≤ n && n ≤ 2147483647
  | "long" => -9223372036854775808 ≤ n && n ≤ 9223372036854775807
  | "short" => -32768 ≤ n && n ≤ 32767
  | "byte" => -128 ≤ n && n ≤ 127
  | "nonNegativeInteger" => 0 ≤ n
  | "positiveInteger" => 0 < n
  | "negativeInteger" => n < 0
  | "nonPositiveInteger" => n ≤ 0
  | "unsignedInt" => 0 ≤ n && n ≤ 4294967295
  | "unsignedLong" => 0 ≤ n && n ≤ 18446744073709551615
  | "unsignedShort" => 0 ≤ n && n ≤ 65535
  | "unsignedByte" => 0 ≤ n && n ≤ 255
  | _ => true

/-- A floating point lexical form: a decimal with an optional exponent, or a special value. -/
def floatOk (s : String) : Bool :=
  if s == "INF" || s == "-INF" || s == "+INF" || s == "NaN" then true else
  let cs := s.toList
  let mant := cs.takeWhile (fun c => c != 'e' && c != 'E')
  let ex := cs.dropWhile (fun c => c != 'e' && c != 'E')
  (parseDec? (String.ofList mant)).isSome &&
    (match ex with
     | [] => true
     | _ :: e => (parseInt? (String.ofList e)).isSome)

/-- `YYYY-MM-DD`, then anything the caller allows. -/
def dateHead (cs : List Char) : Bool :=
  match cs with
  | y1 :: y2 :: y3 :: y4 :: '-' :: m1 :: m2 :: '-' :: d1 :: d2 :: _ =>
    [y1, y2, y3, y4, m1, m2, d1, d2].all Char.isDigit &&
      (let m := (String.ofList [m1, m2]).toNat!; 1 ≤ m && m ≤ 12) &&
      (let d := (String.ofList [d1, d2]).toNat!; 1 ≤ d && d ≤ 31)
  | _ => false

/-- The lexical form fits the datatype, for the XML Schema types the check
knows; any other datatype accepts every form. -/
def wellFormed (dt lex : String) : Bool :=
  if integerDts.contains dt then
    match parseInt? lex with
    | some n => intRangeOk dt n
    | none => false
  else if dt == xsdNs ++ "decimal" then (parseDec? lex).isSome
  else if dt == xsdNs ++ "double" || dt == xsdNs ++ "float" then floatOk lex
  else if dt == xsdNs ++ "boolean" then lex == "true" || lex == "false" || lex == "1" || lex == "0"
  else if dt == xsdNs ++ "date" then dateHead lex.toList
  else if dt == xsdNs ++ "dateTime" then dateHead lex.toList && (lex.toList.drop 10).head? == some 'T'
  else true

/-- `v` is a literal of datatype `d`, well formed. -/
def hasDatatype (d : String) : Val → Bool
  | .lit lex dt lang => dt == d && (if d == langString then lang != "" else lang == "") && wellFormed dt lex
  | _ => false

/-- The number a literal stands for, as `m / 10^k`; none for anything else. -/
def numOf : Val → Option (Int × Nat)
  | .lit lex dt _ => if numericDts.contains dt then parseDec? lex else none
  | _ => none

/-- `x ≤ y` (or `<` when `strict`) for two decimals. -/
def decLe (strict : Bool) (x y : Int × Nat) : Bool :=
  let a := x.1 * (10 : Int) ^ y.2
  let b := y.1 * (10 : Int) ^ x.2
  if strict then a < b else a ≤ b

/-- `sh:minInclusive`, `sh:maxInclusive`, `sh:minExclusive`, `sh:maxExclusive`. -/
inductive CmpOp where
  | minIncl | maxIncl | minExcl | maxExcl
  deriving DecidableEq, Repr, Inhabited

/-- `v` keeps the bound `b`; values that are not comparable numbers do not. -/
def cmpOk (op : CmpOp) (b v : Val) : Bool :=
  match numOf b, numOf v with
  | some x, some y =>
    match op with
    | .minIncl => decLe false x y
    | .minExcl => decLe true x y
    | .maxIncl => decLe false y x
    | .maxExcl => decLe true y x
  | _, _ => false

/-- The length of an IRI or a literal's lexical form; none for a blank node. -/
def lengthOf : Val → Option Nat
  | .iri s => some s.length
  | .lit lex _ _ => some lex.length
  | .blank _ => none

def langOf : Val → String
  | .lit _ _ l => l
  | _ => ""

/-- Basic language range matching (RFC 4647): `*`, the tag itself, or a prefix
of it ending at a `-`, ignoring case. -/
def langMatches (range tag : String) : Bool :=
  let r := range.toLower
  let t := tag.toLower
  tag != "" && (r == "*" || r == t || t.startsWith (r ++ "-"))

/-- A test every value must pass. -/
inductive Test where
  | cls (c : Val)
  | datatype (d : String)
  | inList (vs : List Val)
  | nodeKind (k : NodeKind)
  | minLength (n : Nat)
  | maxLength (n : Nat)
  | languageIn (ls : List String)
  | cmp (op : CmpOp) (b : Val)
  deriving DecidableEq, Repr, Inhabited

def Test.ok (g : Graph) : Test → Val → Bool
  | .cls c, v => decide (c ∈ classesOf g v)
  | .datatype d, v => hasDatatype d v
  | .inList vs, v => decide (v ∈ vs)
  | .nodeKind k, v => k.admits v
  | .minLength n, v => match lengthOf v with | some l => decide (n ≤ l) | none => false
  | .maxLength n, v => match lengthOf v with | some l => decide (l ≤ n) | none => false
  | .languageIn ls, v => ls.any (langMatches · (langOf v))
  | .cmp op b, v => cmpOk op b v

/-- One constraint of a shape. Shapes refer to other shapes by position. -/
inductive Comp where
  | minCount (n : Nat)
  | maxCount (n : Nat)
  | each (t : Test)
  | hasValue (v : Val)
  | node (j : Nat)
  | not_ (j : Nat)
  | and_ (js : List Nat)
  | or_ (js : List Nat)
  | uniqueLang
  | equals (p : String)
  | disjoint (p : String)
  | closed (allowed : List String)
  deriving DecidableEq, Repr, Inhabited

/-- Which nodes a shape is about. -/
inductive Target where
  | cls (c : Val)
  | node (n : Val)
  | subjectsOf (p : String)
  | objectsOf (p : String)
  deriving Repr, Inhabited

/-- A node shape (no path) or a property shape. -/
structure Shape where
  targets : List Target := []
  path : Option Path := none
  comps : List Comp := []
  /-- property shapes (`sh:property`) every value must keep -/
  props : List Nat := []
  deactivated : Bool := false
  deriving Repr, Inhabited

/-- One break: which shape, about which node, along which path, by which
constraint, and the value at fault when there is one. -/
structure Viol where
  shape : Nat
  focus : Val
  path : Option Path
  comp : Comp
  value : Option Val
  deriving DecidableEq, Repr, Inhabited

def targetNodes (g : Graph) : Target → List Val
  | .cls c => ((g.filter fun t => t.p = rdfType).map (·.s)).eraseDups.filter fun v => decide (c ∈ classesOf g v)
  | .node n => [n]
  | .subjectsOf p => ((g.filter fun t => t.p = p).map (·.s)).eraseDups
  | .objectsOf p => ((g.filter fun t => t.p = p).map (·.o)).eraseDups

def focusNodes (g : Graph) (s : Shape) : List Val := (s.targets.flatMap (targetNodes g)).eraseDups

/-! ## What conforming means -/

/-- A constraint holds of the values `vals` of a focus node `f`; `conf j v`
says that `v` keeps shape `j`. -/
def CompHolds (conf : Nat → Val → Prop) (g : Graph) (f : Val) (vals : List Val) : Comp → Prop
  | .minCount n => n ≤ vals.length
  | .maxCount n => vals.length ≤ n
  | .each t => ∀ v ∈ vals, t.ok g v = true
  | .hasValue x => x ∈ vals
  | .node j => ∀ v ∈ vals, conf j v
  | .not_ j => ∀ v ∈ vals, ¬ conf j v
  | .and_ js => ∀ v ∈ vals, ∀ j ∈ js, conf j v
  | .or_ js => ∀ v ∈ vals, ∃ j ∈ js, conf j v
  | .uniqueLang => ∀ v ∈ vals, ∀ w ∈ vals, langOf v ≠ "" → langOf v = langOf w → v = w
  | .equals p => (∀ v ∈ vals, v ∈ values g f (some (.fwd p))) ∧ ∀ v ∈ values g f (some (.fwd p)), v ∈ vals
  | .disjoint p => ∀ v ∈ vals, v ∉ values g f (some (.fwd p))
  | .closed allowed => ∀ v ∈ vals, ∀ t ∈ g, t.s = v → t.p ∈ allowed

/-- Node `f` keeps shape `i`, looking at most `n` shapes deep. -/
def Holds : Nat → Graph → List Shape → Nat → Val → Prop
  | 0, _, _, _, _ => True
  | n + 1, g, shapes, i, f =>
    match shapes[i]? with
    | none => True
    | some s =>
      s.deactivated = false →
        (∀ c ∈ s.comps, CompHolds (fun j v => Holds n g shapes j v) g f (values g f s.path) c) ∧
        (∀ j ∈ s.props, ∀ v ∈ values g f s.path, Holds n g shapes j v)

/-- How deep a check looks: deep enough for any shapes that do not refer to
themselves. -/
def depth (shapes : List Shape) : Nat := shapes.length + 1

/-- The facts conform: every focus node of every shape keeps it. -/
def Conforms (g : Graph) (shapes : List Shape) : Prop :=
  ∀ i s, shapes[i]? = some s → ∀ f ∈ focusNodes g s, Holds (depth shapes) g shapes i f

/-! ## The check -/

/-- The values that break one constraint (`none`: the break has no single value). -/
def compFails (conf : Nat → Val → Bool) (g : Graph) (f : Val) (vals : List Val) : Comp → List (Option Val)
  | .minCount n => if n ≤ vals.length then [] else [none]
  | .maxCount n => if vals.length ≤ n then [] else [none]
  | .each t => (vals.filter fun v => !t.ok g v).map some
  | .hasValue x => if x ∈ vals then [] else [none]
  | .node j => (vals.filter fun v => !conf j v).map some
  | .not_ j => (vals.filter fun v => conf j v).map some
  | .and_ js => (vals.filter fun v => !js.all (conf · v)).map some
  | .or_ js => (vals.filter fun v => !js.any (conf · v)).map some
  | .uniqueLang =>
    (vals.filter fun v => vals.any fun w => langOf v != "" && langOf v == langOf w && v != w).map some
  | .equals p =>
    let other := values g f (some (.fwd p))
    (vals.filter fun v => !decide (v ∈ other)).map some ++ (other.filter fun v => !decide (v ∈ vals)).map some
  | .disjoint p =>
    let other := values g f (some (.fwd p))
    (vals.filter fun v => decide (v ∈ other)).map some
  | .closed allowed =>
    vals.flatMap fun v => (g.filter fun t => t.s = v ∧ t.p ∉ allowed).map fun t => some t.o

/-- Every break of shape `i` at node `f`, looking at most `n` shapes deep. -/
def validate : Nat → Graph → List Shape → Nat → Val → List Viol
  | 0, _, _, _, _ => []
  | n + 1, g, shapes, i, f =>
    match shapes[i]? with
    | none => []
    | some s =>
      if s.deactivated then [] else
      let vals := values g f s.path
      (s.comps.flatMap fun c =>
          (compFails (fun j v => (validate n g shapes j v).isEmpty) g f vals c).map
            fun x => { shape := i, focus := f, path := s.path, comp := c, value := x }) ++
        s.props.flatMap fun j => vals.flatMap fun v => validate n g shapes j v

/-- Every break of the facts: the closed-world check the command line runs. -/
def violations (g : Graph) (shapes : List Shape) : List Viol :=
  (List.range shapes.length).flatMap fun i =>
    match shapes[i]? with
    | none => []
    | some s => (focusNodes g s).flatMap (validate (depth shapes) g shapes i)

/-! ## The check is exact -/

theorem compFails_nil_iff (confB : Nat → Val → Bool) (confP : Nat → Val → Prop)
    (h : ∀ j v, confB j v = true ↔ confP j v) (g : Graph) (f : Val) (vals : List Val) (c : Comp) :
    compFails confB g f vals c = [] ↔ CompHolds confP g f vals c := by
  cases c with
  | minCount n => simp [compFails, CompHolds]
  | maxCount n => simp [compFails, CompHolds]
  | each t => simp [compFails, CompHolds, List.filter_eq_nil_iff]
  | hasValue x => simp [compFails, CompHolds]
  | node j => simp [compFails, CompHolds, List.filter_eq_nil_iff, h]
  | not_ j => simp [compFails, CompHolds, List.filter_eq_nil_iff, h]
  | and_ js => simp [compFails, CompHolds, List.filter_eq_nil_iff, h]
  | or_ js => simp [compFails, CompHolds, List.filter_eq_nil_iff, h]
  | uniqueLang =>
    simp only [compFails, CompHolds, List.map_eq_nil_iff, List.filter_eq_nil_iff, List.any_eq_true,
      Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, not_exists, not_and]
    constructor
    · intro hv v hvm w hwm hl he
      exact Classical.byContradiction fun hne => hv v hvm w hwm ⟨hl, he⟩ hne
    · intro hv v hvm w hwm hlw hne
      exact hne (hv v hvm w hwm hlw.1 hlw.2)
  | equals p =>
    simp [compFails, CompHolds, List.filter_eq_nil_iff, List.append_eq_nil_iff]
  | disjoint p => simp [compFails, CompHolds, List.filter_eq_nil_iff]
  | closed allowed =>
    simp only [compFails, CompHolds, List.flatMap_eq_nil_iff, List.map_eq_nil_iff,
      List.filter_eq_nil_iff, decide_eq_true_eq, not_and, Decidable.not_not]

theorem validate_nil_iff : ∀ (n : Nat) (g : Graph) (shapes : List Shape) (i : Nat) (f : Val),
    validate n g shapes i f = [] ↔ Holds n g shapes i f
  | 0, g, shapes, i, f => by simp [validate, Holds]
  | n + 1, g, shapes, i, f => by
    have ih : ∀ j v, ((validate n g shapes j v).isEmpty = true) ↔ Holds n g shapes j v := by
      intro j v
      rw [List.isEmpty_iff]
      exact validate_nil_iff n g shapes j v
    simp only [validate, Holds]
    cases shapes[i]? with
    | none => simp
    | some s =>
      simp only
      cases hd : s.deactivated
      · simp only [Bool.false_eq_true, ↓reduceIte, List.append_eq_nil_iff, List.flatMap_eq_nil_iff,
          List.map_eq_nil_iff, forall_const]
        constructor
        · rintro ⟨hc, hp⟩
          refine ⟨fun c hcm => (compFails_nil_iff _ _ ih g f _ c).mp (hc c hcm), ?_⟩
          intro j hj v hv
          exact (validate_nil_iff n g shapes j v).mp (hp j hj v hv)
        · rintro ⟨hc, hp⟩
          refine ⟨fun c hcm => (compFails_nil_iff _ _ ih g f _ c).mpr (hc c hcm), ?_⟩
          intro j hj v hv
          exact (validate_nil_iff n g shapes j v).mpr (hp j hj v hv)
      · simp

theorem violations_nil_iff (g : Graph) (shapes : List Shape) :
    violations g shapes = [] ↔ Conforms g shapes := by
  simp only [violations, Conforms, List.flatMap_eq_nil_iff, List.mem_range]
  constructor
  · intro h i s hs f hf
    have hi : i < shapes.length := by
      rcases Nat.lt_or_ge i shapes.length with hlt | hge
      · exact hlt
      · rw [List.getElem?_eq_none hge] at hs; cases hs
    have := h i hi
    rw [hs] at this
    simp only [List.flatMap_eq_nil_iff] at this
    exact (validate_nil_iff _ g shapes i f).mp (this f hf)
  · intro h i _
    cases hs : shapes[i]? with
    | none => rfl
    | some s =>
      simp only [List.flatMap_eq_nil_iff]
      intro f hf
      exact (validate_nil_iff _ g shapes i f).mpr (h i s hs f hf)

/-- Soundness: a break the check lists means the facts do not conform. -/
theorem cw_check_sound (g : Graph) (shapes : List Shape) (x : Viol) (hx : x ∈ violations g shapes) :
    ¬ Conforms g shapes := by
  intro hc
  rw [← violations_nil_iff] at hc
  rw [hc] at hx
  cases hx

/-- Completeness: when the check lists no break, the facts conform. -/
theorem cw_check_complete (g : Graph) (shapes : List Shape) (h : violations g shapes = []) :
    Conforms g shapes :=
  (violations_nil_iff g shapes).mp h

/-! ## The whole list, and where each break sits

An equation `violations g shapes = vs` that the kernel checks (`decide
+kernel`) states the exact list of breaks: every listed break is real and no
break is left out. `cw_exact` reads both directions and the verdict off it.

A located break carries a witness of where it sits (`Loc`): the shape, the
position of the focus node among that shape's focus nodes, the position of
the break among those `validate` lists for that node, and, when the break is
about one value along the path, the position of the fact that links the focus
node to that value. The kernel checks a witness by looking these positions up
(`Loc.check`), without listing the breaks of the whole graph, and
`cw_located` turns a checked witness into a proof that the facts do not
conform. -/

/-- The list of breaks is exact: a break is in the check's list exactly when
it is in `vs`, and the facts conform exactly when `vs` is empty. -/
theorem cw_exact {g : Graph} {shapes : List Shape} {vs : List Viol}
    (h : violations g shapes = vs) :
    (∀ x, x ∈ violations g shapes ↔ x ∈ vs) ∧ (Conforms g shapes ↔ vs = []) := by
  subst h
  exact ⟨fun _ => Iff.rfl, (violations_nil_iff g shapes).symm⟩

/-- An empty list of breaks: the facts conform. -/
theorem cw_conforms_of_eq_nil {g : Graph} {shapes : List Shape}
    (h : violations g shapes = []) : Conforms g shapes :=
  cw_check_complete g shapes h

/-- A list with a first break: the facts do not conform. -/
theorem cw_breaks_of_eq_cons {g : Graph} {shapes : List Shape} {x : Viol} {xs : List Viol}
    (h : violations g shapes = x :: xs) : ¬ Conforms g shapes :=
  cw_check_sound g shapes x (by rw [h]; exact List.mem_cons_self ..)

/-- Where a break sits: shape `shape`, the focus node at position `focusAt`
of `focusNodes`, the break at position `pos` of what `validate` lists for that
node, and the fact at position `fact` of the facts, if the break has one. -/
structure Loc where
  shape : Nat
  focusAt : Nat
  pos : Nat
  fact : Option Nat := none
  deriving DecidableEq, Repr, Inhabited

/-- The break a witness points at, found by three lookups. -/
def Loc.find (g : Graph) (shapes : List Shape) (w : Loc) : Option Viol :=
  match shapes[w.shape]? with
  | none => none
  | some s =>
    match (focusNodes g s)[w.focusAt]? with
    | none => none
    | some f => (validate (depth shapes) g shapes w.shape f)[w.pos]?

/-- Fact `t` links the focus node of `x` to its value along its path. -/
def linksAt (x : Viol) (t : Fact) : Bool :=
  match x.path, x.value with
  | some (.fwd p), some v => t.s == x.focus && t.p == p && t.o == v
  | some (.inv p), some v => t.o == x.focus && t.p == p && t.s == v
  | _, _ => false

/-- The fact at position `n` is stated in `g` and links the focus node of `x`
to its value: along the path `p` it reads `focus p value`, against an inverse
path `value p focus`. -/
def Linked (g : Graph) (x : Viol) (n : Nat) : Prop :=
  ∃ t ∈ g, g[n]? = some t ∧
    ((x.path = some (.fwd t.p) ∧ t.s = x.focus ∧ x.value = some t.o) ∨
     (x.path = some (.inv t.p) ∧ t.o = x.focus ∧ x.value = some t.s))

/-- The witness checks out: it points at `x`, and its fact links `x`. -/
def Loc.check (g : Graph) (shapes : List Shape) (w : Loc) (x : Viol) : Bool :=
  decide (w.find g shapes = some x) &&
    match w.fact with
    | none => true
    | some n => match g[n]? with
      | some t => linksAt x t
      | none => false

/-- What a located break states: `x` is in the check's list, so the facts do
not conform, and the witness's fact, when there is one, links the focus node
to the value. -/
def BreakAt (g : Graph) (shapes : List Shape) (x : Viol) (fact : Option Nat) : Prop :=
  x ∈ violations g shapes ∧ ¬ Conforms g shapes ∧ ∀ n, fact = some n → Linked g x n

theorem Loc.find_mem {g : Graph} {shapes : List Shape} {w : Loc} {x : Viol}
    (h : w.find g shapes = some x) : x ∈ violations g shapes := by
  unfold Loc.find at h
  cases hs : shapes[w.shape]? with
  | none => rw [hs] at h; cases h
  | some s =>
    rw [hs] at h
    simp only at h
    cases hf : (focusNodes g s)[w.focusAt]? with
    | none => rw [hf] at h; cases h
    | some f =>
      rw [hf] at h
      have hi : w.shape < shapes.length := by
        rcases Nat.lt_or_ge w.shape shapes.length with hlt | hge
        · exact hlt
        · rw [List.getElem?_eq_none hge] at hs; cases hs
      simp only [violations, List.mem_flatMap, List.mem_range]
      refine ⟨w.shape, hi, ?_⟩
      rw [hs]
      exact List.mem_flatMap.mpr ⟨f, List.mem_of_getElem? hf, List.mem_of_getElem? h⟩

theorem linksAt_linked {g : Graph} {x : Viol} {n : Nat} {t : Fact}
    (hn : g[n]? = some t) (h : linksAt x t = true) : Linked g x n := by
  refine ⟨t, List.mem_of_getElem? hn, hn, ?_⟩
  unfold linksAt at h
  split at h
  next p v hp hv =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    exact Or.inl ⟨by rw [hp, h2], h1, by rw [hv, h3]⟩
  next p v hp hv =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    exact Or.inr ⟨by rw [hp, h2], h1, by rw [hv, h3]⟩
  next => cases h

/-- A witness the kernel checked locates a real break: the facts do not
conform, and the fact it names links the focus node to the value. -/
theorem cw_located {g : Graph} {shapes : List Shape} {w : Loc} {x : Viol}
    (h : w.check g shapes x = true) : BreakAt g shapes x w.fact := by
  unfold Loc.check at h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hf, hl⟩ := h
  have hm := Loc.find_mem hf
  refine ⟨hm, cw_check_sound g shapes x hm, ?_⟩
  intro n hn
  rw [hn] at hl
  simp only at hl
  cases ht : g[n]? with
  | none => rw [ht] at hl; cases hl
  | some t => rw [ht] at hl; exact linksAt_linked ht hl

/-- The position of the first fact that links the focus node of `x` to its value. -/
def factIndex (g : Graph) (x : Viol) : Option Nat := g.findIdx? (linksAt x)

/-- Every break with its witness, in the order `violations` lists them. This
is the generator's side: the kernel checks each witness on its own. -/
def locate (g : Graph) (shapes : List Shape) : List (Viol × Loc) :=
  (List.range shapes.length).flatMap fun i =>
    match shapes[i]? with
    | none => []
    | some s =>
      (focusNodes g s).zipIdx.flatMap fun (f, j) =>
        (validate (depth shapes) g shapes i f).zipIdx.map fun (x, k) =>
          (x, { shape := i, focusAt := j, pos := k, fact := factIndex g x })

end CW
end MetaOntology
