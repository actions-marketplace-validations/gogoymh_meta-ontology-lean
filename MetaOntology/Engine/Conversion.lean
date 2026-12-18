import MetaOntology.Engine.Report

/-!
# Checking a conversion: what it lost, what it added, what it kept

A converter (ohi, LinkML's generators, any other) turns an ontology into another
format and says the result is "as lossless as possible". `meta-ontology
conversion <original> <converted>` reads both files directly, each in its own
notation, into one rule model, and asks the judge about every rule of each side:

- a rule of the original that follows from the converted rules is **preserved**;
  one that does not is **lost**;
- a rule of the converted file that does not follow from the original is
  **added**: the conversion states something the original never said.

Terms are matched by IRI, else by name (`nameKey`: case, `_` and `-` do not
count, so `was_informed_by`, `WAS_INFORMED_BY` and `wasInformedBy` match), one
to one and class to class, property to property.

A rule about classes is asked as a claim of the judge. Rules that are not
claims themselves are asked through an internal class defined both ways
(`fresh_class_conservative`): `dom p A` holds exactly when the class
"has a `p` value" is inside `A`; `allVal A p D`, `someVal`, `minCard`,
`maxCard`, `domAny`, `rngAny`, `union` and `inter` alike. So a preserved rule
comes with a proof the kernel checks (`Entails rules claim`), and a lost or
added rule with a finite model of the other side's rules that breaks it (`Sat`
and `¬ holds`, `refuted_sound`). Property rules (`subProp`, `inv`, `symm`, …)
are compared by the judge's own property closure (`propUp`), and the rest as
the same rule; their level says so.

The original's unnamed class expressions keep their two-way definitions on
both sides of the question, so `Activity ⊑ ∃ p.D` is compared as a claim, never
as a string.
-/

namespace MetaOntology

namespace Conversion

open Lean

/-! ## ohi's own warnings -/

/-- One line of what the converter says it could not express. -/
structure Warning where
  title : String
  count : Nat := 0
  items : Array String := #[]
  /-- the list ends with "and N more": some items are not named -/
  truncated : Bool := false
  deriving Inhabited, Repr

/-- Undo Markdown's backslash escapes. -/
def unescape (s : String) : String := Id.run do
  let cs := s.toList.toArray
  let mut out := ""
  let mut i := 0
  while i < cs.size do
    if cs[i]! == '\\' && i + 1 < cs.size then
      out := out.push cs[i+1]!; i := i + 2
    else
      out := out.push cs[i]!; i := i + 1
  return out

/-- The `## Not imported …` list of an ohi.dev page (Markdown): lines
`- Title (N items): a; b; and K more`. -/
def parseOhiWarnings (md : String) : Array Warning := Id.run do
  let mut out : Array Warning := #[]
  let mut inside := false
  for raw in md.splitOn "\n" do
    let l := Yaml.rtrim raw
    if l.startsWith "## " then
      inside := (l.drop 3).toString.startsWith "Not imported" || (l.drop 3).toString.startsWith "Not converted"
      continue
    if !inside || !l.startsWith "- " then continue
    let body := unescape (l.drop 2).toString
    -- "Title (N items): rest" or "Title: rest"
    let (head, rest) := match body.splitOn "): " with
      | h :: r@(_ :: _) => (h ++ ")", "): ".intercalate r)
      | _ => match body.splitOn ": " with
        | h :: r@(_ :: _) => (h, ": ".intercalate r)
        | _ => (body, "")
    let (title, count) := match head.splitOn " (" with
      | [] => (head, 0)
      | parts =>
        let last := parts.getLast!
        let n := (last.takeWhile Char.isDigit).toString.toNat?
        if parts.length ≥ 2 && n.isSome && (last.splitOn "item").length > 1 then
          (" (".intercalate (parts.dropLast), n.getD 0)
        else (head, 0)
    let items0 := (rest.splitOn "; ").filter (!·.isEmpty)
    let truncated := items0.any fun x => x.startsWith "and " && (x.splitOn " more").length > 1
    let items := items0.filter fun x => !(x.startsWith "and " && (x.splitOn " more").length > 1)
    out := out.push { title := title, count := if count == 0 then items.length else count,
                      items := items.toArray, truncated := truncated }
  return out

def ruleKind : Rule → String
  | .sub .. => "sub" | .disj .. => "disj" | .subProp .. => "subProp" | .dom .. => "dom"
  | .rng .. => "rng" | .domAny .. => "domAny" | .rngAny .. => "rngAny" | .minCard .. => "minCard"
  | .maxCard .. => "maxCard" | .enum .. => "enum" | .key .. => "key" | .irrefl .. => "irrefl"
  | .defn .. => "defn" | .unit .. => "unit" | .sameUnit .. => "sameUnit" | .overlap .. => "overlap"
  | .isA .. => "isA" | .notA .. => "notA" | .edge .. => "edge" | .attr .. => "attr"
  | .someVal .. => "someVal" | .allVal .. => "allVal" | .inter .. => "inter" | .hasVal .. => "hasVal"
  | .hasLit .. => "hasLit" | .union .. => "union" | .comp .. => "comp" | .inv .. => "inv"
  | .trans .. => "trans" | .symm .. => "symm" | .someValRev .. => "someValRev"
  | .allValRev .. => "allValRev" | .hasValRev .. => "hasValRev" | .hasLitRev .. => "hasLitRev"
  | .minCardRev .. => "minCardRev" | .func .. => "func" | .maxCardRev .. => "maxCardRev"
  | .oneOf .. => "oneOf" | .diffInd .. => "diffInd" | .chain .. => "chain" | .disjProp .. => "disjProp"
  | .self .. => "self" | .selfRev .. => "selfRev" | .refl .. => "refl"

/-- Rule kinds a warning title speaks of, by its words. `none`: any kind (a
generic "axiom" or "expression" warning). -/
def warningKinds (title : String) : Option (List String) :=
  let t := title.toLower
  let has (w : String) := (t.splitOn w).length > 1
  if has "annotation" then some []
  else if has "chain" then some ["chain"]
  else if has "inverse functional" then some ["maxCard", "func"]
  else if has "functional" then some ["func", "maxCard"]
  else if has "domain" then some ["dom", "domAny"]
  else if has "range" then some ["rng", "rngAny", "allVal"]
  else if has "cardinality" then some ["minCard", "maxCard", "minCardRev", "maxCardRev", "func"]
  else if has "restriction" then some ["someVal", "allVal", "hasVal", "hasLit", "minCard", "maxCard",
    "someValRev", "allValRev", "hasValRev", "hasLitRev", "minCardRev", "maxCardRev", "self", "selfRev"]
  else if has "equivalent" then some ["sub", "inter", "union", "defn", "someValRev", "allValRev",
    "hasValRev", "hasLitRev", "comp", "oneOf", "minCardRev", "maxCardRev"]
  else if has "superclass" then some ["sub", "someVal", "allVal", "union", "inter", "comp", "hasVal",
    "hasLit", "minCard", "maxCard"]
  else if has "subproperty" || has "superproperty" then some ["subProp"]
  else if has "disjoint" then some ["disj", "disjProp"]
  else if has "inverse" then some ["inv"]
  else if has "individual" || has "value" then some ["isA", "edge", "attr", "oneOf", "diffInd", "notA", "enum"]
  else if has "axiom" || has "expression" then none
  else some []

/-- The words of a warning item, as name keys. -/
def itemKeys (item : String) : Array String :=
  let parts := item.splitOn " "
  let words := parts.flatMap fun w => (w.splitOn ":").flatMap (·.splitOn ";") |>.flatMap (·.splitOn "(")
    |>.flatMap (·.splitOn ")") |>.flatMap (·.splitOn "`") |>.flatMap (·.splitOn ",")
  (words.map nameKey).filter (!·.isEmpty) |>.toArray

/-! ## Terms, rules and claims -/

/-- Apply `f` to every class and property id of a rule (individuals and
literals stay). -/
def mapTerms (f : Nat → Nat) : Rule → Rule
  | .sub a b => .sub (f a) (f b) | .disj a b => .disj (f a) (f b)
  | .subProp p q => .subProp (f p) (f q) | .dom p a => .dom (f p) (f a) | .rng p a => .rng (f p) (f a)
  | .domAny p as => .domAny (f p) (as.map f) | .rngAny p as => .rngAny (f p) (as.map f)
  | .minCard a p n => .minCard (f a) (f p) n | .maxCard a p n => .maxCard (f a) (f p) n
  | .enum p vs => .enum (f p) vs | .key a p => .key (f a) (f p) | .irrefl p => .irrefl (f p)
  | .defn a b p v => .defn (f a) (f b) (f p) v | .unit p u => .unit (f p) u
  | .sameUnit p q => .sameUnit (f p) (f q) | .overlap a b => .overlap (f a) (f b)
  | .isA i a => .isA i (f a) | .notA i a => .notA i (f a) | .edge p i j => .edge (f p) i j
  | .attr p i v => .attr (f p) i v | .someVal a p d => .someVal (f a) (f p) (f d)
  | .allVal a p d => .allVal (f a) (f p) (f d) | .inter a bs => .inter (f a) (bs.map f)
  | .hasVal a p i => .hasVal (f a) (f p) i | .hasLit a p v => .hasLit (f a) (f p) v
  | .union a bs => .union (f a) (bs.map f) | .comp a b => .comp (f a) (f b)
  | .inv p q => .inv (f p) (f q) | .trans p => .trans (f p) | .symm p => .symm (f p)
  | .someValRev a p d => .someValRev (f a) (f p) (f d) | .allValRev a p d => .allValRev (f a) (f p) (f d)
  | .hasValRev a p i => .hasValRev (f a) (f p) i | .hasLitRev a p v => .hasLitRev (f a) (f p) v
  | .minCardRev a p n => .minCardRev (f a) (f p) n | .func p => .func (f p)
  | .maxCardRev a p n => .maxCardRev (f a) (f p) n | .oneOf a is => .oneOf (f a) is
  | .diffInd i j => .diffInd i j | .chain p q r => .chain (f p) (f q) (f r)
  | .disjProp p q => .disjProp (f p) (f q)
  | .self a p => .self (f a) (f p) | .selfRev a p => .selfRev (f a) (f p) | .refl p => .refl (f p)

/-- A rule that only defines an internal term: the two-way tie of an unnamed
expression (`isAux`) to what it stands for. -/
def isAuxDef (aux : Nat → Bool) (all : Array Rule) : Rule → Bool
  | .someVal a .. | .someValRev a .. | .allVal a .. | .allValRev a .. | .hasVal a .. | .hasValRev a ..
  | .hasLit a .. | .hasLitRev a .. | .minCard a .. | .minCardRev a .. | .maxCard a .. | .maxCardRev a ..
  | .self a _ | .selfRev a _ | .inter a _ | .union a _ | .comp a _ | .oneOf a _ | .defn a .. => aux a
  | .inv q _ => aux q
  | .chain _ _ r => aux r
  | .sub a b =>
    (aux a && all.any fun r => match r with | .inter x bs => x == a && bs.contains b | _ => false) ||
    (aux b && all.any fun r => match r with | .union x bs => x == b && bs.contains a | _ => false)
  | _ => false

/-- The defining rules of the internal terms a rule uses, followed through the
internal terms they use in turn. -/
def auxDefsOf (aux : Nat → Bool) (defs : Std.HashMap Nat (Array Rule)) (r : Rule) : Array Rule := Id.run do
  let mut todo := r.terms.filter aux
  let mut seen : Std.HashSet Nat := {}
  let mut out : Array Rule := #[]
  let mut fuel := 10000
  while !todo.isEmpty && fuel > 0 do
    fuel := fuel - 1
    let t := todo.head!
    todo := todo.tail
    if seen.contains t then continue
    seen := seen.insert t
    for d in defs.getD t #[] do
      if !out.contains d then
        out := out.push d
        todo := todo ++ (d.terms.filter fun x => aux x && !seen.contains x)
  return out

/-- A rule as a claim of the judge, with the internal classes its claim needs
(each defined both ways, fresh). `none`: not asked as a claim. -/
def encode (g0 : Sig) (k : Nat) (r : Rule) : Sig × Option (Array Rule × Claim) :=
  let fresh (g : Sig) (tag : String) : Sig × Nat := g.termId s!"_aux:conv:{k}:{tag}" "conversion"
  match r with
  | .sub a b => (g0, some (#[], .sub a b))
  | .disj a b => (g0, some (#[], .disj a b))
  | .dom p a =>
    let (g, x) := fresh g0 "x"
    (g, some (#[.minCard x p 1, .minCardRev x p 1], .sub x a))
  | .rng p a =>
    let (g, q) := fresh g0 "inv"
    let (g, y) := fresh g "y"
    (g, some (#[.inv q p, .minCard y q 1, .minCardRev y q 1], .sub y a))
  | .domAny p as =>
    let (g, x) := fresh g0 "x"
    let (g, u) := fresh g "u"
    (g, some (#[.minCard x p 1, .minCardRev x p 1, .union u as] ++ (as.map (.sub · u)).toArray, .sub x u))
  | .rngAny p as =>
    let (g, q) := fresh g0 "inv"
    let (g, y) := fresh g "y"
    let (g, u) := fresh g "u"
    (g, some (#[.inv q p, .minCard y q 1, .minCardRev y q 1, .union u as] ++ (as.map (.sub · u)).toArray, .sub y u))
  | .someVal a p d =>
    let (g, z) := fresh g0 "z"
    (g, some (#[.someVal z p d, .someValRev z p d], .sub a z))
  | .allVal a p d =>
    let (g, z) := fresh g0 "z"
    (g, some (#[.allVal z p d, .allValRev z p d], .sub a z))
  | .minCard a p n =>
    let (g, z) := fresh g0 "z"
    (g, some (#[.minCard z p n, .minCardRev z p n], .sub a z))
  | .maxCard a p n =>
    let (g, z) := fresh g0 "z"
    (g, some (#[.maxCard z p n, .maxCardRev z p n], .sub a z))
  | .union a bs =>
    let (g, u) := fresh g0 "u"
    (g, some (#[.union u bs] ++ (bs.map (.sub · u)).toArray, .sub a u))
  | .inter a bs =>
    let (g, i) := fresh g0 "i"
    (g, some ((bs.map (.sub i ·)).toArray.push (.inter i bs), .sub i a))
  | _ => (g0, none)

/-- A rule that is not a claim follows from `rs` by the judge's property
closure or as the same rule. -/
def followsByRule (rs : List Rule) (r : Rule) : Bool :=
  rs.contains r ||
  match r with
  | .subProp p q => (propUp rs p).contains q
  | .inv p q => rs.contains (.inv q p) || (propInv rs p).contains q
  | .symm p => (propInv rs p).contains p
  | .enum p vs => rs.any fun x => match x with
      | .enum q ws => (propUp rs p).contains q && ws.all vs.contains
      | _ => false
  | .chain p q t => rs.any fun x => match x with
      | .chain p' q' t' => p' == p && q' == q && (propUp rs t').contains t
      | _ => false
  | _ => false

/-! ## The comparison -/

/-- One rule of one side, and what the other side says of it. -/
structure Row where
  /-- "original" or "converted" -/
  side : String
  rule : Rule
  /-- original: preserved, lost, undecided; converted: follows, added, undecided -/
  status : String
  /-- judge, property closure, same rule -/
  method : String
  claim : Option Claim := none
  helpers : Array Rule := #[]
  /-- the rules a proof needs (for a rule that follows) -/
  proofRules : Array Rule := #[]
  depth : Nat := witnessDepth
  proof : Option Proof := none
  model : Option FinModel := none
  theoremName : String := ""
  kernel : Bool := false
  /-- the ohi warning that covers a lost rule -/
  warnedBy : String := ""
  deriving Inhabited

/-- Ask about every rule of `src` against the rules of `dst` (`dstAll`: with
their own internal definitions). -/
def compareSide (g0 : Sig) (side : String) (src : Array Rule) (srcAll : Array Rule)
    (dstAll : Array Rule) (aux : Nat → Bool) (k0 : Nat) : Sig × Array Row := Id.run do
  let mut g := g0
  let mut rows : Array Row := #[]
  let mut defs : Std.HashMap Nat (Array Rule) := {}
  for r in srcAll do
    if isAuxDef aux srcAll r then
      for t in r.terms.filter aux do
        defs := defs.insert t ((defs.getD t #[]).push r)
  let dstList := dstAll.toList
  let mut k := k0
  for r in src do
    if isAuxDef aux srcAll r then continue
    k := k + 1
    let (g1, enc) := encode g k r
    g := g1
    match enc with
    | some (h0, c) =>
      let h := auxDefsOf aux defs r ++ h0
      let rs := dstList ++ h.toList
      let ok (st : String) := if side == "original" then (if st == "yes" then "preserved" else "lost")
        else (if st == "yes" then "follows" else "added")
      let (v, d) := judgeProgressive rs c (affordableDepths rs progressiveDepths)
      match v with
      | .proved =>
        let recs := rs.toArray.map (⟨·, side⟩ : Rule → RuleRec)
        let (prs, pf, dd) := match minimizeWithProver recs c with
          | some (m, pf) => (m.map (·.rule), some pf, witnessDepth)
          | none => match minimizeWithDepth recs c [d] with
            | some (m, d') => (m.map (·.rule), none, d')
            | none => (#[], none, d)
        rows := rows.push { side, rule := r, status := ok "yes", method := "judge", claim := some c,
                            helpers := h, proofRules := prs, proof := pf, depth := dd }
      | .refuted m =>
        rows := rows.push { side, rule := r, status := ok "no", method := "judge", claim := some c,
                            helpers := h, model := some m }
      | .unknown =>
        rows := rows.push { side, rule := r, status := "undecided", method := "judge", claim := some c, helpers := h }
    | none =>
      let isProp := match r with
        | .subProp .. | .inv .. | .symm .. | .enum .. | .chain .. => true | _ => false
      let st := if followsByRule dstList r then "yes" else "no"
      let status := if side == "original" then (if st == "yes" then "preserved" else "lost")
        else (if st == "yes" then "follows" else "added")
      rows := rows.push { side, rule := r, status, method := if isProp then "property closure" else "same rule" }
  return (g, rows)

/-- One side as read. -/
structure SideInfo where
  file : String
  form : String
  sha256 : String
  terms : Nat
  rules : Nat
  unread : Array String
  deriving Inhabited

structure Result where
  original : SideInfo
  converted : SideInfo
  alignedByIri : Nat
  alignedByName : Array (String × String)
  unaligned : Array String
  rows : Array Row
  warnings : Array Warning
  kernelNote : String := ""
  kernelProved : Nat := 0
  kernelRefuted : Nat := 0
  audited : Nat := 0
  refusedAxioms : Nat := 0
  /-- every rule each side was asked against, internal definitions included -/
  oAll : Array Rule := #[]
  cAll : Array Rule := #[]
  /-- rules about built-in vocabulary terms, by side: listed, not compared -/
  notCompared : Array (String × Rule) := #[]
  deriving Inhabited

/-! ## Text -/

/-- A term for people: its name, or the expression an internal class stands for. -/
partial def termText (g : Sig) (defs : Array Rule) (aux : Nat → Bool) (fuel : Nat) (i : Nat) : String :=
  if !aux i || fuel == 0 then (g.term i).name
  else
    let t := termText g defs aux (fuel - 1)
    match defs.find? (fun r => match r with
      | .someVal a .. | .allVal a .. | .hasVal a .. | .hasLit a .. | .minCard a .. | .maxCard a ..
      | .inter a _ | .union a _ | .comp a _ | .oneOf a _ => a == i
      | .inv q _ => q == i
      | _ => false) with
    | some (.someVal _ p d) => s!"(some {t p} in {t d})"
    | some (.allVal _ p d) => s!"(only {t d} as {t p})"
    | some (.hasVal _ p _) => s!"(a given {t p} value)"
    | some (.hasLit _ p v) => s!"({t p} = {v})"
    | some (.minCard _ p n) => s!"(at least {n} {t p})"
    | some (.maxCard _ p n) => s!"(at most {n} {t p})"
    | some (.inter _ bs) => "(" ++ " and ".intercalate (bs.map t) ++ ")"
    | some (.union _ bs) => "(" ++ " or ".intercalate (bs.map t) ++ ")"
    | some (.comp _ b) => s!"(not {t b})"
    | some (.oneOf _ is) => s!"(one of {is.length} individuals)"
    | some (.inv _ p) => s!"(inverse of {t p})"
    | _ => (g.term i).name

/-- An individual for people: the local name of its IRI, else its key. -/
def indText (g : Sig) (i : Nat) : String :=
  let k := g.indNames.getD i ""
  if k.startsWith "iri:" then localName (k.drop 4).toString else k

/-- A literal for people: the text without the language and datatype marks. -/
def litText (v : String) : String :=
  let parts := v.splitOn "\x1f"
  let txt := if parts.length ≥ 3 then (parts.getLast!.drop 1).toString else v
  if txt.length > 60 then (txt.take 57).toString ++ "..." else txt

def ruleSentence (g : Sig) (defs : Array Rule) (aux : Nat → Bool) (r : Rule) : String :=
  let t := termText g defs aux 6
  match r with
  | .isA i a => s!"{indText g i} is a {t a}."
  | .notA i a => s!"{indText g i} is not a {t a}."
  | .edge p i j => s!"{indText g i} has {t p} {indText g j}."
  | .attr p i v => s!"{indText g i} has {t p} \"{litText v}\"."
  | .diffInd i j => s!"{indText g i} and {indText g j} are different."
  | .sub a b => s!"Every {t a} is a {t b}."
  | .disj a b => s!"Nothing is both {t a} and {t b}."
  | .subProp p q => s!"Every {t p} pair is a {t q} pair."
  | .dom p a => s!"Whatever has a {t p} is a {t a}."
  | .rng p a => s!"Every {t p} value is a {t a}."
  | .domAny p as => s!"Whatever has a {t p} is one of {", ".intercalate (as.map t)}."
  | .rngAny p as => s!"Every {t p} value is one of {", ".intercalate (as.map t)}."
  | .minCard a p n => s!"Every {t a} has at least {n} {t p}."
  | .maxCard a p n => s!"Every {t a} has at most {n} {t p}."
  | .enum p vs => s!"Every {t p} value is one of {vs.length} listed values."
  | .key a p => s!"No two {t a} share a {t p}."
  | .irrefl p => s!"Nothing is {t p} of itself."
  | .inv p q => s!"{t p} is the inverse of {t q}."
  | .trans p => s!"{t p} is transitive."
  | .symm p => s!"{t p} is symmetric."
  | .func p => s!"Everything has at most one {t p}."
  | .chain p q r => s!"A {t p} followed by a {t q} is a {t r}."
  | .disjProp p q => s!"No pair is both {t p} and {t q}."
  | .self a p => s!"Every {t a} is {t p} of itself."
  | .selfRev a p => s!"Whatever is {t p} of itself is a {t a}."
  | .refl p => s!"Everything is {t p} of itself."
  | .someVal a p d => s!"Every {t a} has some {t p} that is a {t d}."
  | .allVal a p d => s!"Every {t p} of a {t a} is a {t d}."
  | .union a bs => s!"Every {t a} is one of {", ".intercalate (bs.map t)}."
  | .inter a bs => s!"Whatever is all of {", ".intercalate (bs.map t)} is a {t a}."
  | .comp a b => s!"{t a} is exactly what is not {t b}."
  | .unit p u => s!"{t p} is measured in {u}."
  | .hasVal a p _ => s!"Every {t a} has a given {t p} value."
  | .hasLit a p v => s!"Every {t a} has {t p} = {v}."
  | .someValRev a p d => s!"Whatever has some {t p} that is a {t d} is a {t a}."
  | .allValRev a p d => s!"Whatever has only {t d} as {t p} is a {t a}."
  | .minCardRev a p n => s!"Whatever has at least {n} {t p} is a {t a}."
  | .maxCardRev a p n => s!"Whatever has at most {n} {t p} is a {t a}."
  | other => other.toLean

/-! ## Reading and checking -/

/-- Read one file as one ontology in a workspace. -/
def readOne (ws : Workspace) (name : String) (f : System.FilePath) : IO Workspace := do
  let dir := f.parent.getD "."
  loadOntology ws dir (some (name, #[f]))

/-- Both files read into one rule model and aligned: the original's rules, the
converted rules with their terms renamed to the original's where they match
(same IRI, else one name key), and what was matched. -/
structure Prepared where
  ws : Workspace
  sig : Sig
  o : Onto
  c : Onto
  byIri : Nat
  byName : Array (String × String)
  unaligned : Array String
  /-- converted term id -> original term id -/
  alignMap : Std.HashMap Nat Nat
  oAll : Array Rule
  cAll : Array Rule
  oRules : Array Rule
  cRules : Array Rule
  skipped : Array (String × Rule)

/-- Read `original` and `converted` (each in its own notation) and align them.
`extra` files are read too, each as an ontology of its own (`data<k>`). -/
def prepare (original converted : System.FilePath) (extra : Array System.FilePath := #[]) : IO Prepared := do
  let mut ws : Workspace := { root := (original.parent.getD ".").toString }
  ws ← readOne ws "original" original
  ws ← readOne ws "converted" converted
  let mut nData := 0
  for f in extra do
    nData := nData + 1
    ws ← readOne ws s!"data{nData}" f
  -- In RDF and OWL files, `subClassOf`, `subPropertyOf` and the equivalences
  -- with a term of another vocabulary are kept as declarations (`foaf:Agent`
  -- is not this ontology's term). Here they are rules: the converted file is
  -- asked to keep them like any other.
  let mut g := ws.sig
  let mut ontos := ws.ontos
  for oi in [0:ontos.size] do
    let on := ontos[oi]!
    if on.style == "linkml" || on.style == "neo4j_ogs" then continue
    let mut extra : Array RuleRec := #[]
    for d in on.decls do
      if d.viaIri then continue
      let k := (g.term d.src).kind
      let (g1, dst) := g.termId d.dstIri on.name
      g := g1.setTerm dst fun t => if t.onto == "" && t.kind != k then { t with kind := k } else t
      let mk (a b : Nat) : Option Rule :=
        if k.isClass then some (.sub a b) else if k.isProp then some (.subProp a b) else none
      match d.rel with
      | .narrower => if let some r := mk d.src dst then extra := extra.push ⟨r, on.name⟩
      | .same =>
        if let some r := mk d.src dst then extra := extra.push ⟨r, on.name⟩
        if let some r := mk dst d.src then extra := extra.push ⟨r, on.name⟩
      | _ => pure ()
    ontos := ontos.set! oi { on with rules := on.rules ++ extra }
  let o := ontos[0]!
  let c := ontos[1]!
  let sig0 := g
  let aux := sig0.isAux
  -- the original's own terms, and the terms its rules name
  let mut origTerms : Std.HashSet Nat := o.terms.foldl (·.insert ·) {}
  for r in o.rules do for t in r.rule.terms do origTerms := origTerms.insert t
  -- match converted terms to original ones: same IRI, else one name key
  let mut byKey : Std.HashMap (Bool × String) (Array Nat) := {}
  for t in origTerms.toArray.qsort (· < ·) do
    if aux t then continue
    let ti := sig0.term t
    let k := (ti.kind.isClass, nameKey ti.name)
    byKey := byKey.insert k ((byKey.getD k #[]).push t)
  let mut cTerms : Std.HashSet Nat := c.terms.foldl (·.insert ·) {}
  for r in c.rules do for t in r.rule.terms do cTerms := cTerms.insert t
  let mut alignMap : Std.HashMap Nat Nat := {}
  let mut byIri := 0
  let mut byName : Array (String × String) := #[]
  let mut unaligned : Array String := #[]
  let mut taken : Std.HashSet Nat := {}
  for t in cTerms.toArray.qsort (· < ·) do
    if aux t then continue
    if origTerms.contains t then byIri := byIri + 1; taken := taken.insert t; continue
    let ti := sig0.term t
    match byKey.get? (ti.kind.isClass, nameKey ti.name) with
    | some #[u] =>
      if !taken.contains u && !cTerms.contains u then
        alignMap := alignMap.insert t u
        taken := taken.insert u
        byName := byName.push (ti.name, (sig0.term u).name)
      else unaligned := unaligned.push ti.name
    | _ => unaligned := unaligned.push ti.name
  let f := fun i => alignMap.getD i i
  -- rules about OWL's, RDF's and XSD's own terms (`subClassOf owl:FunctionalProperty`)
  -- say what kind of term something is; the RDF reader reads those as kinds,
  -- not rules, so they are listed, never compared
  let builtin (i : Nat) : Bool :=
    let iri := (sig0.term i).iri
    [V.owl, V.rdf, V.rdfs, V.xsd].any fun (ns : String) => iri.startsWith ns
  let uniq (rs : Array Rule) := rs.foldl (fun acc r => if acc.contains r then acc else acc.push r) #[]
  let oAll := uniq (o.rules.map (·.rule))
  let cAll := uniq (c.rules.map (·.rule |> mapTerms f))
  let oRules := oAll.filter fun r => !r.terms.any builtin
  let cRules := cAll.filter fun r => !r.terms.any builtin
  let skipped := (oAll.filter fun r => r.terms.any builtin).map ("original", ·) ++
    (cAll.filter fun r => r.terms.any builtin).map ("converted", ·)
  return { ws := ws, sig := sig0, o := o, c := c, byIri := byIri, byName := byName, unaligned := unaligned,
           alignMap := alignMap, oAll := oAll, cAll := cAll, oRules := oRules, cRules := cRules, skipped := skipped }

/-- Compare `original` with `converted`; `warningsMd` is the converter's page of
what it could not express. -/
def run (original converted : System.FilePath) (warningsMd : Option String) : IO (Result × Sig) := do
  let pr ← prepare original converted
  let (ws, sig0, o, c, byIri, byName, unaligned, oRules, cRules, skipped) :=
    (pr.ws, pr.sig, pr.o, pr.c, pr.byIri, pr.byName, pr.unaligned, pr.oRules, pr.cRules, pr.skipped)
  let aux := sig0.isAux
  logLine s!"conversion: {oRules.size} original rules, {cRules.size} converted rules; {byIri} terms by IRI, {byName.size} by name, {unaligned.size} converted terms with no original term"
  let t0 ← IO.monoMsNow
  let (g1, rowsO) := compareSide sig0 "original" oRules oRules cRules aux 0
  let (g2, rowsC) := compareSide g1 "converted" cRules cRules oRules aux 100000
  logLine s!"conversion: judged {rowsO.size + rowsC.size} rules in {(← IO.monoMsNow) - t0} ms"
  -- which lost rules the converter warned about: an item names the rule's
  -- subject (`subject: detail`), and a list cut short ("and N more") covers at
  -- most N further rules of the kinds its title speaks of
  let warns := (warningsMd.map parseOhiWarnings).getD #[]
  let kindOk (w : Warning) (r : Rule) : Bool := match warningKinds w.title with
    | none => true
    | some ks => ks.contains (ruleKind r)
  let names (r : Rule) := (r.terms.filter (!aux ·)).map (fun i => nameKey (g2.term i).name)
  let subjectOf (it : String) : String := nameKey ((it.splitOn ": ").headD it)
  let mut spare : Array Nat := warns.map fun w => w.count - min w.count w.items.size
  let mut rows := rowsO ++ rowsC
  for idx in [0:rows.size] do
    let row := rows[idx]!
    if row.side != "original" || row.status != "lost" then continue
    match warns.find? (fun w => kindOk w row.rule && w.items.any (fun it => (names row.rule).contains (subjectOf it))) with
    | some w => rows := rows.set! idx { row with warnedBy := w.title }
    | none => pure ()
  for idx in [0:rows.size] do
    let row := rows[idx]!
    if row.side != "original" || row.status != "lost" || !row.warnedBy.isEmpty then continue
    match (List.range warns.size).find? (fun wi => spare[wi]! > 0 && kindOk warns[wi]! row.rule) with
    | some wi =>
      spare := spare.set! wi (spare[wi]! - 1)
      rows := rows.set! idx { row with warnedBy := warns[wi]!.title ++ " (unnamed item)" }
    | none => pure ()
  let info (on : Onto) (file : System.FilePath) : SideInfo :=
    let src := ws.sources.find? (fun s => s.file.endsWith (file.fileName.getD "")) |>.getD default
    { file := file.toString, form := src.form, sha256 := src.sha256, terms := on.terms.size,
      rules := on.rules.size, unread := on.unread }
  return ({ original := info o original, converted := info c converted, alignedByIri := byIri,
            alignedByName := byName, unaligned := unaligned, rows := rows, warnings := warns,
            oAll := oRules, cAll := cRules, notCompared := skipped }, g2)

/-- The longest countermodel (as Lean text) handed to the kernel. -/
def maxModelText : Nat := 3000

/-- Lean source with one theorem per decided rule: `Entails` for a rule that
follows, `Sat ∧ ¬ holds` for one that does not. -/
def kernelSource (rows : Array Row) (oAll cAll : Array Rule) : String × Array Row := Id.run do
  let mut s := "import MetaOntology\nopen MetaOntology\n\n"
  s := s ++ s!"def convOriginal : List Rule := [{", ".intercalate (oAll.toList.map Rule.toLean)}]\n\n"
  s := s ++ s!"def convConverted : List Rule := [{", ".intercalate (cAll.toList.map Rule.toLean)}]\n\n"
  let mut out : Array Row := #[]
  let mut k := 0
  for row in rows do
    k := k + 1
    match row.claim with
    | none => out := out.push row
    | some c =>
      if (row.status == "preserved" || row.status == "follows") && !row.proofRules.isEmpty then
        let nm := s!"conv_{row.side}_{k}_follows"
        let rs := ", ".intercalate (row.proofRules.toList.map Rule.toLean)
        let call := match row.proof with
          | some pf => s!"checkProof_sound (pf := {pf.toLean}) (by decide +kernel)"
          | none => s!"proved_sound_with' (d := {row.depth}) (by decide +kernel)"
        s := s ++ s!"theorem {nm} : Entails [{rs}] ({c.toLean}) :=\n  {call}\n\n"
        out := out.push { row with theoremName := nm }
      else if (row.status == "lost" || row.status == "added") && row.model.isSome then
        let m := row.model.get!
        let other := if row.side == "original" then "convConverted" else "convOriginal"
        let n := (if row.side == "original" then cAll.size else oAll.size) + row.helpers.size
        -- the kernel evaluates every string of the model: a countermodel
        -- holding long texts (an ontology's own description in five languages)
        -- stays at execution check
        if kernelWorkOk m n && m.toLean.length ≤ maxModelText then
          let nm := s!"conv_{row.side}_{k}_not"
          let hs := ", ".intercalate (row.helpers.toList.map Rule.toLean)
          s := s ++ s!"theorem {nm} : Sat {m.toLean}.toModel ({other} ++ [{hs}]) ∧ ¬ (({c.toLean} : Claim).holds {m.toLean}.toModel) :=\n  refuted_sound' (by decide +kernel)\n\n"
          out := out.push { row with theoremName := nm }
        else out := out.push row
      else out := out.push row
  return (s, out)

/-- Have the kernel check every theorem; a row counts as kernel-proved only when
its theorem passed and its axiom audit is clean. -/
def runKernel (res : Result) (outDir : System.FilePath) (oAll cAll : Array Rule) : IO Result := do
  let (src, rows) := kernelSource res.rows oAll cAll
  IO.FS.createDirAll outDir
  let file := outDir / "ConversionProofs.lean"
  let some root ← toolRoot | do
    IO.FS.writeFile file (withAxiomPrints src)
    return { res with rows := rows, kernelNote := "tool folder not found: results stay at execution check" }
  let t0 ← IO.monoMsNow
  match ← checkWithLean root file src with
  | .ok (ok, audit) =>
    let rows := rows.map fun r => if !r.theoremName.isEmpty && ok.contains r.theoremName then { r with kernel := true } else r
    let p := (rows.filter fun r => r.kernel && (r.status == "preserved" || r.status == "follows")).size
    let n := (rows.filter fun r => r.kernel && (r.status == "lost" || r.status == "added")).size
    logLine s!"conversion: kernel checked {p} proofs and {n} countermodels in {(← IO.monoMsNow) - t0} ms; axiom audit read {audit.audited}, refused {audit.refused.size}"
    return { res with rows := rows, kernelProved := p, kernelRefuted := n, audited := audit.audited,
                      refusedAxioms := audit.refused.size }
  | .error note => return { res with rows := rows, kernelNote := note }

/-! ## JSON -/

def countBy (rows : Array Row) (p : Row → Bool) : Json :=
  let m := (rows.filter p).foldl (fun (acc : Std.HashMap String Nat) r =>
    acc.insert (ruleKind r.rule) (acc.getD (ruleKind r.rule) 0 + 1)) {}
  Json.mkObj ((m.toArray.qsort (fun a b => a.1 < b.1)).toList.map fun (k, v) => (k, Lean.toJson v))

/-- The terms of a rule by role, for a reasoner to ask the same question
(`bench/run.py` hands them to HermiT): only kinds a classifier can answer. -/
def ruleRoles : Rule → Option (List (String × List Nat) × Nat)
  | .sub a b => some ([("a", [a]), ("b", [b])], 0)
  | .disj a b => some ([("a", [a]), ("b", [b])], 0)
  | .dom p a => some ([("p", [p]), ("b", [a])], 0)
  | .rng p a => some ([("p", [p]), ("b", [a])], 0)
  | .domAny p as => some ([("p", [p]), ("bs", as)], 0)
  | .rngAny p as => some ([("p", [p]), ("bs", as)], 0)
  | .someVal a p d => some ([("a", [a]), ("p", [p]), ("b", [d])], 0)
  | .allVal a p d => some ([("a", [a]), ("p", [p]), ("b", [d])], 0)
  | .minCard a p n => some ([("a", [a]), ("p", [p])], n)
  | .maxCard a p n => some ([("a", [a]), ("p", [p])], n)
  | .union a bs => some ([("a", [a]), ("bs", bs)], 0)
  | _ => none

def roleJson (g : Sig) (aux : Nat → Bool) (r : Rule) : Json :=
  match ruleRoles r with
  | none => Json.null
  | some (roles, n) =>
    if roles.any (fun (_, ids) => ids.any aux) then Json.null else
    let iri (i : Nat) := Json.str (g.term i).iri
    Json.mkObj (roles.map (fun (k, ids) => if k == "bs" then (k, Json.arr (ids.toArray.map iri)) else (k, iri ids.head!)) ++
      [("n", Lean.toJson n),
       ("data", Lean.toJson (roles.any fun (k, ids) => k == "p" && ids.any fun i => (g.term i).kind == .data))])

def level (r : Row) : String :=
  if r.kernel then "kernel proof"
  else if r.method == "judge" then "execution check"
  else r.method

def Result.toJson (res : Result) (g : Sig) (oAll cAll : Array Rule) : Json :=
  let aux := g.isAux
  let defs := oAll ++ cAll
  let rowJ (r : Row) : Json := Json.mkObj ([
    ("side", Json.str r.side), ("status", Json.str r.status), ("kind", Json.str (ruleKind r.rule)),
    ("text", Json.str (ruleSentence g defs aux r.rule)), ("rule", r.rule.toJson),
    ("level", Json.str (level r)), ("terms", roleJson g aux r.rule)] ++
    (if r.theoremName.isEmpty then [] else [("theorem", Json.str r.theoremName)]) ++
    (if r.status == "lost" then [("warned_by", if r.warnedBy.isEmpty then Json.null else Json.str r.warnedBy)] else []))
  let side (s : SideInfo) : Json := Json.mkObj [
    ("file", Json.str s.file), ("notation", Json.str s.form), ("sha256", Json.str s.sha256),
    ("terms", Lean.toJson s.terms), ("rules", Lean.toJson s.rules), ("unread_count", Lean.toJson s.unread.size),
    ("unread", Json.arr (s.unread.map Json.str))]
  let o := res.rows.filter (·.side == "original")
  let c := res.rows.filter (·.side == "converted")
  let lost := o.filter (·.status == "lost")
  let added := c.filter (·.status == "added")
  let unwarned := lost.filter (·.warnedBy.isEmpty)
  Json.mkObj [
    ("original", side res.original), ("converted", side res.converted),
    ("aligned_by_iri", Lean.toJson res.alignedByIri),
    ("aligned_by_name", Lean.toJson res.alignedByName.size),
    ("aligned_by_name_pairs", Json.arr (res.alignedByName.map fun (a, b) => Json.arr #[Json.str a, Json.str b])),
    ("converted_terms_without_original", Json.arr (res.unaligned.map Json.str)),
    ("original_rules", Lean.toJson o.size),
    ("preserved", Lean.toJson (o.filter (·.status == "preserved")).size),
    ("lost", Lean.toJson lost.size),
    ("original_undecided", Lean.toJson (o.filter (·.status == "undecided")).size),
    ("converted_rules", Lean.toJson c.size),
    ("added", Lean.toJson added.size),
    ("follows", Lean.toJson (c.filter (·.status == "follows")).size),
    ("converted_undecided", Lean.toJson (c.filter (·.status == "undecided")).size),
    ("lost_by_kind", countBy o (·.status == "lost")),
    ("added_by_kind", countBy c (·.status == "added")),
    ("kernel", Json.mkObj [
      ("proofs", Lean.toJson res.kernelProved), ("countermodels", Lean.toJson res.kernelRefuted),
      ("axiom_audit_read", Lean.toJson res.audited), ("axiom_audit_refused", Lean.toJson res.refusedAxioms),
      ("note", Json.str res.kernelNote)]),
    ("converter_warnings", Json.arr (res.warnings.map fun w => Json.mkObj [
      ("title", Json.str w.title), ("count", Lean.toJson w.count), ("items_named", Lean.toJson w.items.size),
      ("truncated", Lean.toJson w.truncated)])),
    ("lost_warned", Lean.toJson (lost.size - unwarned.size)),
    ("lost_not_warned", Lean.toJson unwarned.size),
    ("lost_not_warned_by_kind", countBy unwarned (fun _ => true)),
    ("not_compared_builtin_vocabulary", Json.arr (res.notCompared.map fun (sd, r) => Json.mkObj [
      ("side", Json.str sd), ("text", Json.str (ruleSentence g defs aux r))])),
    ("rows", Json.arr (res.rows.map rowJ))]

end Conversion

end MetaOntology
