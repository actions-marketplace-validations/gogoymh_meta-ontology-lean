import MetaOntology.Logic.Regex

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
says exactly what these theorems are about. The definitions cover SHACL Core:
targets, `sh:path` (a property, an inverse, a sequence, alternatives, and the
three repetitions), counts, value tests (`sh:class`, `sh:datatype`, `sh:in`,
`sh:nodeKind`, lengths, languages, `sh:pattern`, bounds on numbers, strings,
booleans and dates), `sh:hasValue`, `sh:node`, `sh:not`, `sh:and`, `sh:or`,
`sh:xone`, qualified value shapes, `sh:uniqueLang`, `sh:equals`,
`sh:disjoint`, `sh:lessThan`, `sh:lessThanOrEquals`, `sh:closed` and
`sh:deactivated`.

Paths are computed as a fixed point on the finite facts (`img`, `close`:
repetition stops when nothing new is reached, and the number of nodes bounds
the rounds). What a path means is defined apart, by `Reach` with the
inductive closure `Star`, and `values_path_reach` proves the two agree both
ways. Bounds and `sh:lessThan` follow SPARQL's `<`: numbers, plain strings,
booleans and date-times compare among themselves; values it cannot compare
(an IRI, a string against a number, a time without a zone within fourteen
hours of one with a zone) break the constraint.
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

/-- `sh:path`: a property, the inverse of a path, a sequence of two paths,
either of two, and a path repeated zero or more, one or more, or zero or one
times. A list path `( a b c )` is `seq a (seq b c)`; an alternative list the
same with `alt`. -/
inductive Path where
  | fwd (p : String)
  | inv (q : Path)
  | seq (a b : Path)
  | alt (a b : Path)
  | zeroOrMore (q : Path)
  | oneOrMore (q : Path)
  | zeroOrOne (q : Path)
  deriving DecidableEq, Repr, Inhabited

/-- Zero or more steps of a relation: the reflexive and transitive closure. -/
inductive Star (r : Val → Val → Prop) : Val → Val → Prop
  | refl (x : Val) : Star r x x
  | step {x y z : Val} : r x y → Star r y z → Star r x z

/-- What a path means, apart from how it is computed: `Reach g q x y` says
`y` is reached from `x` along `q` in the facts `g` (SPARQL property paths). -/
def Reach (g : Graph) : Path → Val → Val → Prop
  | .fwd p, x, y => { s := x, p := p, o := y } ∈ g
  | .inv q, x, y => Reach g q y x
  | .seq a b, x, z => ∃ y, Reach g a x y ∧ Reach g b y z
  | .alt a b, x, y => Reach g a x y ∨ Reach g b x y
  | .zeroOrMore q, x, y => Star (Reach g q) x y
  | .oneOrMore q, x, z => ∃ y, Reach g q x y ∧ Star (Reach g q) y z
  | .zeroOrOne q, x, y => x = y ∨ Reach g q x y

/-- Every subject and value of the facts. -/
def nodes (g : Graph) : List Val := g.flatMap fun t => [t.s, t.o]

/-- One step along property `p` from any of `xs`: forwards (`d`) or backwards. -/
def edge (g : Graph) (d : Bool) (p : String) (xs : List Val) : List Val :=
  g.filterMap fun t =>
    if t.p = p ∧ (if d then t.s else t.o) ∈ xs then some (if d then t.o else t.s) else none

/-- `acc` grown by `step` until nothing new comes, at most `n` times: a fixed
point when `n` is at least the number of nodes outside `acc`. -/
def close (step : List Val → List Val) : Nat → List Val → List Val
  | 0, acc => acc
  | n + 1, acc =>
    let nw := (step acc).filter fun v => !decide (v ∈ acc)
    if nw.isEmpty then acc else close step n (acc ++ nw.eraseDups)

/-- The nodes reached from any of `xs` along a path, forwards (`d`) or
backwards; repetition is a fixed point bounded by the size of the facts. -/
def img (g : Graph) : Bool → Path → List Val → List Val
  | d, .fwd p, xs => edge g d p xs
  | d, .inv q, xs => img g (!d) q xs
  | true, .seq a b, xs => img g true b (img g true a xs)
  | false, .seq a b, xs => img g false a (img g false b xs)
  | d, .alt a b, xs => (img g d a xs ++ img g d b xs).eraseDups
  | d, .zeroOrMore q, xs => close (img g d q) (2 * g.length) xs
  | d, .oneOrMore q, xs => close (img g d q) (2 * g.length) (img g d q xs)
  | d, .zeroOrOne q, xs => (xs ++ img g d q xs).eraseDups

/-- The values reached from `f` along a path; a node shape (no path) has `f`
itself as its only value. -/
def values (g : Graph) (f : Val) : Option Path → List Val
  | none => [f]
  | some q => (img g true q [f]).eraseDups

/-! ## Paths: the computed values are exactly the reached nodes -/

/-- A relation read forwards (`true`) or backwards. -/
def dirRel (r : Val → Val → Prop) : Bool → Val → Val → Prop
  | true, x, y => r x y
  | false, x, y => r y x

theorem star_tail {r : Val → Val → Prop} {x y z : Val} (h1 : Star r x y) (h2 : r y z) : Star r x z := by
  induction h1 with
  | refl _ => exact .step h2 (.refl _)
  | step hxy _ ih => exact .step hxy (ih h2)

theorem star_flip {r : Val → Val → Prop} {x y : Val} (h : Star (fun a b => r b a) x y) : Star r y x := by
  induction h with
  | refl _ => exact .refl _
  | step hxy _ ih => exact star_tail ih hxy

theorem star_dir {r : Val → Val → Prop} (d : Bool) (x y : Val) :
    Star (dirRel r d) x y ↔ dirRel (Star r) d x y := by
  cases d
  · exact ⟨fun h => star_flip h, fun h => star_flip (r := fun a b => r b a) h⟩
  · exact Iff.rfl

/-- The last step of a repetition can be taken first. -/
theorem star_last_first {r : Val → Val → Prop} {x m y : Val} (h1 : Star r x m) (h2 : r m y) :
    ∃ m', r x m' ∧ Star r m' y := by
  induction h1 with
  | refl _ => exact ⟨_, h2, .refl _⟩
  | step hxa _ ih =>
    obtain ⟨m', h3, h4⟩ := ih h2
    exact ⟨_, hxa, .step h3 h4⟩

theorem star_first_last {r : Val → Val → Prop} {x m y : Val} (h1 : r x m) (h2 : Star r m y) :
    ∃ m', Star r x m' ∧ r m' y := by
  induction h2 generalizing x with
  | refl _ => exact ⟨x, .refl _, h1⟩
  | step hma _ ih =>
    obtain ⟨m', h3, h4⟩ := ih hma
    exact ⟨m', .step h1 h3, h4⟩

theorem mem_nodes {g : Graph} {t : Fact} (h : t ∈ g) : t.s ∈ nodes g ∧ t.o ∈ nodes g := by
  simp only [nodes, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  exact ⟨⟨t, h, Or.inl rfl⟩, ⟨t, h, Or.inr rfl⟩⟩

theorem nodes_length (g : Graph) : (nodes g).length = 2 * g.length := by
  induction g with
  | nil => rfl
  | cons t ts ih =>
    simp only [nodes, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at ih ⊢
    omega

/-- Two moves that each stay put or stay among the nodes. -/
theorem stay_trans {U : List Val} {x m y : Val} (h1 : x = m ∨ (x ∈ U ∧ m ∈ U))
    (h2 : m = y ∨ (m ∈ U ∧ y ∈ U)) : x = y ∨ (x ∈ U ∧ y ∈ U) := by
  rcases h1 with rfl | ⟨hx, hm⟩
  · exact h2
  · rcases h2 with rfl | ⟨_, hy⟩
    · exact Or.inr ⟨hx, hm⟩
    · exact Or.inr ⟨hx, hy⟩

theorem star_stays {U : List Val} {r : Val → Val → Prop}
    (hr : ∀ a b, r a b → a = b ∨ (a ∈ U ∧ b ∈ U)) {x y : Val} (h : Star r x y) :
    x = y ∨ (x ∈ U ∧ y ∈ U) := by
  induction h with
  | refl _ => exact Or.inl rfl
  | step hxy _ ih => exact stay_trans (hr _ _ hxy) ih

/-- A path never leaves the nodes of the facts, unless it stays put. -/
theorem reach_stays (g : Graph) : ∀ (q : Path) (x y : Val), Reach g q x y → x = y ∨ (x ∈ nodes g ∧ y ∈ nodes g)
  | .fwd p, x, y, h => Or.inr (mem_nodes (t := { s := x, p := p, o := y }) h)
  | .inv q, x, y, h => by
    rcases reach_stays g q y x h with rfl | ⟨hy, hx⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hx, hy⟩
  | .seq a b, x, y, ⟨m, h1, h2⟩ => stay_trans (reach_stays g a x m h1) (reach_stays g b m y h2)
  | .alt a b, x, y, h => h.elim (reach_stays g a x y) (reach_stays g b x y)
  | .zeroOrMore q, x, y, h => star_stays (reach_stays g q) h
  | .oneOrMore q, x, y, ⟨m, h1, h2⟩ => stay_trans (reach_stays g q x m h1) (star_stays (reach_stays g q) h2)
  | .zeroOrOne q, x, y, h => h.elim Or.inl (reach_stays g q x y)

theorem mem_edge (g : Graph) (d : Bool) (p : String) (xs : List Val) (y : Val) :
    y ∈ edge g d p xs ↔ ∃ x ∈ xs, dirRel (Reach g (.fwd p)) d x y := by
  cases d
  · simp only [edge, List.mem_filterMap, Bool.false_eq_true, ↓reduceIte, Option.ite_none_right_eq_some,
      Option.some.injEq, dirRel, Reach]
    constructor
    · rintro ⟨⟨s, p', o⟩, hm, ⟨hp, ho⟩, rfl⟩
      simp only at hp ho
      subst hp
      exact ⟨o, ho, hm⟩
    · rintro ⟨x, hx, hm⟩
      exact ⟨_, hm, ⟨rfl, hx⟩, rfl⟩
  · simp only [edge, List.mem_filterMap, ↓reduceIte, Option.ite_none_right_eq_some,
      Option.some.injEq, dirRel, Reach]
    constructor
    · rintro ⟨⟨s, p', o⟩, hm, ⟨hp, hs⟩, rfl⟩
      simp only at hp hs
      subst hp
      exact ⟨s, hs, hm⟩
    · rintro ⟨x, hx, hm⟩
      exact ⟨_, hm, ⟨rfl, hx⟩, rfl⟩

/-- How many of `us` are not in `acc` yet. -/
def outside (acc : List Val) : List Val → Nat
  | [] => 0
  | u :: us => (if u ∈ acc then 0 else 1) + outside acc us

theorem outside_le_length (acc : List Val) : ∀ us : List Val, outside acc us ≤ us.length
  | [] => Nat.le_refl 0
  | u :: us => by
    have := outside_le_length acc us
    simp only [outside, List.length_cons]
    split <;> omega

theorem outside_zero {acc : List Val} : ∀ {us : List Val}, outside acc us = 0 → ∀ u ∈ us, u ∈ acc
  | [], _, _, h => nomatch h
  | u :: us, h, v, hv => by
    simp only [outside] at h
    by_cases hu : u ∈ acc
    · simp only [hu, ↓reduceIte, Nat.zero_add] at h
      rcases List.mem_cons.mp hv with rfl | hv
      · exact hu
      · exact outside_zero h v hv
    · simp only [hu, ↓reduceIte] at h
      omega

theorem outside_mono {acc acc' : List Val} (hs : ∀ v ∈ acc, v ∈ acc') :
    ∀ us : List Val, outside acc' us ≤ outside acc us
  | [] => Nat.le_refl 0
  | u :: us => by
    have := outside_mono hs us
    simp only [outside]
    by_cases h1 : u ∈ acc
    · simp only [h1, hs u h1, ↓reduceIte]; omega
    · by_cases h2 : u ∈ acc' <;> simp only [h1, h2, ↓reduceIte] <;> omega

theorem outside_lt {acc acc' : List Val} (hs : ∀ v ∈ acc, v ∈ acc') {w : Val} (hw : w ∉ acc)
    (hw' : w ∈ acc') : ∀ {us : List Val}, w ∈ us → outside acc' us < outside acc us
  | u :: us, hu => by
    have hm := outside_mono hs us
    simp only [outside]
    rcases List.mem_cons.mp hu with rfl | hu
    · simp only [hw, hw', ↓reduceIte]; omega
    · have := outside_lt hs hw hw' hu
      by_cases h1 : u ∈ acc
      · simp only [h1, hs u h1, ↓reduceIte]; omega
      · by_cases h2 : u ∈ acc' <;> simp only [h1, h2, ↓reduceIte] <;> omega

section Close
variable (step : List Val → List Val) (R : Val → Val → Prop) (U : List Val)
  (hs : ∀ ys y, y ∈ step ys ↔ ∃ x ∈ ys, R x y) (hU : ∀ x y, R x y → x = y ∨ y ∈ U)

include step in
theorem close_sub : ∀ (n : Nat) (acc : List Val) (v : Val), v ∈ acc → v ∈ close step n acc
  | 0, _, _, h => h
  | n + 1, acc, v, h => by
    simp only [close]
    split
    · exact h
    · exact close_sub n _ v (List.mem_append_left _ h)

include hs in
theorem close_sound : ∀ (n : Nat) (acc : List Val) (y : Val), y ∈ close step n acc → ∃ x ∈ acc, Star R x y
  | 0, _, y, h => ⟨y, h, .refl y⟩
  | n + 1, acc, y, h => by
    simp only [close] at h
    split at h
    · exact ⟨y, h, .refl y⟩
    · obtain ⟨x, hx, hxy⟩ := close_sound n _ y h
      rcases List.mem_append.mp hx with hx | hx
      · exact ⟨x, hx, hxy⟩
      · rw [List.mem_eraseDups, List.mem_filter] at hx
        obtain ⟨x0, hx0, hr⟩ := (hs acc x).mp hx.1
        exact ⟨x0, hx0, .step hr hxy⟩

include hs hU in
theorem close_closed : ∀ (n : Nat) (acc : List Val), outside acc U ≤ n →
    ∀ y, y ∈ close step n acc → ∀ z, R y z → z ∈ close step n acc
  | 0, acc, hn, y, hy, z, hr => by
    simp only [close] at hy ⊢
    rcases hU y z hr with rfl | hz
    · exact hy
    · exact outside_zero (Nat.le_zero.mp hn) z hz
  | n + 1, acc, hn, y, hy, z, hr => by
    by_cases he : ((step acc).filter fun v => !decide (v ∈ acc)).isEmpty
    · simp only [close, he, ↓reduceIte] at hy ⊢
      by_cases hz : z ∈ acc
      · exact hz
      · rw [List.isEmpty_iff, List.filter_eq_nil_iff] at he
        have := he z ((hs acc z).mpr ⟨y, hy, hr⟩)
        simp [hz] at this
    · simp only [close, he, Bool.false_eq_true, ↓reduceIte] at hy ⊢
      rw [List.isEmpty_iff] at he
      obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ he
      have hw2 := List.mem_filter.mp hw
      have hwa : w ∉ acc := by simpa using hw2.2
      have hwU : w ∈ U := by
        obtain ⟨x, hx, hxw⟩ := (hs acc w).mp hw2.1
        rcases hU x w hxw with rfl | h
        · exact absurd hx hwa
        · exact h
      have hlt := outside_lt (acc' := acc ++ _) (fun v hv => List.mem_append_left _ hv) hwa
        (List.mem_append_right _ (List.mem_eraseDups.mpr hw)) hwU
      exact close_closed n _ (by omega) y hy z hr

include hs hU in
theorem close_iff (n : Nat) (acc : List Val) (hn : outside acc U ≤ n) (y : Val) :
    y ∈ close step n acc ↔ ∃ x ∈ acc, Star R x y := by
  refine ⟨close_sound step R hs n acc y, ?_⟩
  rintro ⟨x, hx, hxy⟩
  have key : ∀ a b, Star R a b → a ∈ close step n acc → b ∈ close step n acc := by
    intro a b hab
    induction hab with
    | refl _ => exact id
    | step hr _ ih => exact fun ha => ih (close_closed step R U hs hU n acc hn _ ha _ hr)
  exact key x y hxy (close_sub step n acc x hx)

end Close

/-- The image of a path computed by `img` is exactly the nodes `Reach` relates. -/
theorem img_iff (g : Graph) : ∀ (q : Path) (d : Bool) (xs : List Val) (y : Val),
    y ∈ img g d q xs ↔ ∃ x ∈ xs, dirRel (Reach g q) d x y
  | .fwd p, d, xs, y => by simp only [img]; exact mem_edge g d p xs y
  | .inv q, d, xs, y => by
    simp only [img]
    rw [img_iff g q]
    cases d <;> exact Iff.rfl
  | .seq a b, true, xs, y => by
    simp only [img, img_iff g b, img_iff g a, dirRel, Reach]
    constructor
    · rintro ⟨m, ⟨x, hx, h1⟩, h2⟩
      exact ⟨x, hx, m, h1, h2⟩
    · rintro ⟨x, hx, m, h1, h2⟩
      exact ⟨m, ⟨x, hx, h1⟩, h2⟩
  | .seq a b, false, xs, y => by
    simp only [img, img_iff g b, img_iff g a, dirRel, Reach]
    constructor
    · rintro ⟨m, ⟨x, hx, h1⟩, h2⟩
      exact ⟨x, hx, m, h2, h1⟩
    · rintro ⟨x, hx, m, h1, h2⟩
      exact ⟨m, ⟨x, hx, h2⟩, h1⟩
  | .alt a b, d, xs, y => by
    simp only [img, List.mem_eraseDups, List.mem_append, img_iff g a, img_iff g b]
    cases d <;> simp only [dirRel, Reach] <;>
      exact ⟨fun h => h.elim (fun ⟨x, hx, h⟩ => ⟨x, hx, Or.inl h⟩) (fun ⟨x, hx, h⟩ => ⟨x, hx, Or.inr h⟩),
        fun ⟨x, hx, h⟩ => h.elim (fun h => Or.inl ⟨x, hx, h⟩) (fun h => Or.inr ⟨x, hx, h⟩)⟩
  | .zeroOrMore q, d, xs, y => by
    simp only [img]
    have hU : ∀ x y, dirRel (Reach g q) d x y → x = y ∨ y ∈ nodes g := by
      intro x y h
      cases d
      · rcases reach_stays g q y x h with rfl | ⟨hy, _⟩
        · exact Or.inl rfl
        · exact Or.inr hy
      · exact (reach_stays g q x y h).imp id And.right
    have hn : outside xs (nodes g) ≤ 2 * g.length := nodes_length g ▸ outside_le_length xs (nodes g)
    rw [close_iff (img g d q) (dirRel (Reach g q) d) (nodes g) (img_iff g q d) hU _ xs hn]
    cases d
    · exact ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, star_flip h⟩, fun ⟨x, hx, h⟩ => ⟨x, hx, (star_dir false x y).mpr h⟩⟩
    · exact Iff.rfl
  | .oneOrMore q, d, xs, y => by
    simp only [img]
    have hU : ∀ x y, dirRel (Reach g q) d x y → x = y ∨ y ∈ nodes g := by
      intro x y h
      cases d
      · rcases reach_stays g q y x h with rfl | ⟨hy, _⟩
        · exact Or.inl rfl
        · exact Or.inr hy
      · exact (reach_stays g q x y h).imp id And.right
    have hn : outside (img g d q xs) (nodes g) ≤ 2 * g.length :=
      nodes_length g ▸ outside_le_length _ (nodes g)
    rw [close_iff (img g d q) (dirRel (Reach g q) d) (nodes g) (img_iff g q d) hU _ _ hn]
    simp only [img_iff g q]
    cases d
    · simp only [dirRel, Reach]
      constructor
      · rintro ⟨m, ⟨x, hx, h1⟩, h2⟩
        exact ⟨x, hx, star_last_first (star_flip h2) h1⟩
      · rintro ⟨x, hx, m, h1, h2⟩
        obtain ⟨m', h3, h4⟩ := star_first_last h1 h2
        exact ⟨m', ⟨x, hx, h4⟩, (star_dir false m' y).mpr h3⟩
    · simp only [dirRel, Reach]
      constructor
      · rintro ⟨m, ⟨x, hx, h1⟩, h2⟩
        exact ⟨x, hx, m, h1, h2⟩
      · rintro ⟨x, hx, m, h1, h2⟩
        exact ⟨m, ⟨x, hx, h1⟩, h2⟩
  | .zeroOrOne q, d, xs, y => by
    simp only [img, List.mem_eraseDups, List.mem_append, img_iff g q]
    cases d <;> simp only [dirRel, Reach] <;>
      exact ⟨fun h => h.elim (fun hy => ⟨y, hy, Or.inl rfl⟩) (fun ⟨x, hx, h⟩ => ⟨x, hx, Or.inr h⟩),
        fun ⟨x, hx, h⟩ => h.elim (fun e => Or.inl (e ▸ hx)) (fun h => Or.inr ⟨x, hx, h⟩)⟩

/-- The values the check computes along any path are exactly the nodes the
path reaches: sound (every value is reached) and complete (every reached node
is a value), for sequences, alternatives, inverses and the three repetitions. -/
theorem values_path_reach (g : Graph) (f : Val) (q : Path) (v : Val) :
    v ∈ values g f (some q) ↔ Reach g q f v := by
  simp only [values, List.mem_eraseDups, img_iff, List.mem_singleton, dirRel]
  exact ⟨fun ⟨_, rfl, h⟩ => h, fun h => ⟨f, rfl, h⟩⟩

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

/-- The number decimal digits spell, read character by character (the kernel
reduces this, where it cannot reduce `String.toNat!`). -/
def digitsVal (cs : List Char) : Nat := cs.foldl (fun n c => 10 * n + (c.toNat - 48)) 0

/-- An integer in decimal digits, with an optional sign. -/
def parseInt? (s : String) : Option Int :=
  match s.toList with
  | '-' :: cs => if isDigitList cs then some (-(Int.ofNat (digitsVal cs))) else none
  | '+' :: cs => if isDigitList cs then some (Int.ofNat (digitsVal cs)) else none
  | cs => if isDigitList cs then some (Int.ofNat (digitsVal cs)) else none

/-- A decimal `m / 10^k`, read from `[+-]digits[.digits]`. -/
def parseDec? (s : String) : Option (Int × Nat) :=
  let (sign, cs) : Int × List Char := match s.toList with
    | '-' :: cs => (-1, cs) | '+' :: cs => (1, cs) | cs => (1, cs)
  let whole := cs.takeWhile (· != '.')
  let rest := cs.dropWhile (· != '.')
  match rest with
  | [] => if isDigitList whole then some (sign * Int.ofNat (digitsVal whole), 0) else none
  | _ :: frac =>
    if (isDigitList whole || (whole.isEmpty && !frac.isEmpty)) && (frac.isEmpty || isDigitList frac) then
      some (sign * Int.ofNat (digitsVal (whole ++ frac)), frac.length)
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
      (let m := digitsVal [m1, m2]; 1 ≤ m && m ≤ 12) &&
      (let d := digitsVal [d1, d2]; 1 ≤ d && d ≤ 31)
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

/-- A number with an optional exponent (`1.5E3`), as `m / 10^k`. -/
def parseSci? (s : String) : Option (Int × Nat) :=
  let cs := s.toList
  let mant := cs.takeWhile (fun c => c != 'e' && c != 'E')
  match cs.dropWhile (fun c => c != 'e' && c != 'E') with
  | [] => parseDec? s
  | _ :: e =>
    match parseDec? (String.ofList mant), parseInt? (String.ofList e) with
    | some (m, k), some x =>
      if x.natAbs > 400 then none
      else if 0 ≤ x then some (m * (10 : Int) ^ x.toNat, k) else some (m, k + x.natAbs)
    | _, _ => none

/-- The number a literal stands for, as `m / 10^k`; none for anything else. -/
def numOf : Val → Option (Int × Nat)
  | .lit lex dt _ => if numericDts.contains dt then parseSci? lex else none
  | _ => none

/-- Compare two decimals. -/
def decCmp (x y : Int × Nat) : Ordering :=
  compare (x.1 * (10 : Int) ^ y.2) (y.1 * (10 : Int) ^ x.2)

/-- Days from 1970-01-01 to a date of the proleptic Gregorian calendar. -/
def daysFromCivil (y : Int) (m d : Nat) : Int :=
  let y := if m ≤ 2 then y - 1 else y
  let era := y / 400
  let yoe := y - era * 400
  let mp : Int := (m + 9) % 12
  let doy := (153 * mp + 2) / 5 + d - 1
  let doe := yoe * 365 + yoe / 4 - yoe / 100 + doy
  era * 146097 + doe - 719468

def natOfDigits (cs : List Char) : Option Nat :=
  if isDigitList cs then some (digitsVal cs) else none

/-- A time zone: `Z`, `+hh:mm` or `-hh:mm` as minutes, or none; `none` inside for a bad one. -/
def parseTz : List Char → Option (Option Int)
  | [] => some none
  | ['Z'] => some (some 0)
  | [sg, h1, h2, ':', m1, m2] =>
    match natOfDigits [h1, h2], natOfDigits [m1, m2] with
    | some h, some m =>
      if (sg == '+' || sg == '-') && h ≤ 14 && m ≤ 59 then
        some (some ((if sg == '-' then -1 else 1) * (h * 60 + m : Nat)))
      else none
    | _, _ => none
  | _ => none

/-- An `xsd:dateTime` (`withTime`) or `xsd:date` as seconds since 1970 in UTC
(or local time when it has no time zone), and whether it has a time zone. -/
def parseMoment (withTime : Bool) (s : String) : Option ((Int × Nat) × Bool) := do
  let cs := s.toList
  let (sign, cs) : Int × List Char := match cs with | '-' :: r => (-1, r) | r => (1, r)
  let yd := cs.takeWhile Char.isDigit
  if yd.length < 4 then none
  let y := sign * Int.ofNat (← natOfDigits yd)
  match cs.drop yd.length with
  | '-' :: m1 :: m2 :: '-' :: d1 :: d2 :: rest =>
    let mo ← natOfDigits [m1, m2]
    let d ← natOfDigits [d1, d2]
    if mo < 1 || mo > 12 || d < 1 || d > 31 then none
    let days := daysFromCivil y mo d
    let (secs, frac, k, tzPart) ← if withTime then
        match rest with
        | 'T' :: h1 :: h2 :: ':' :: n1 :: n2 :: ':' :: s1 :: s2 :: r2 => do
          let h ← natOfDigits [h1, h2]
          let mi ← natOfDigits [n1, n2]
          let se ← natOfDigits [s1, s2]
          if h > 24 || mi > 59 || se > 59 || (h == 24 && (mi != 0 || se != 0)) then none
          let (fr, r3) := match r2 with
            | '.' :: r => (r.takeWhile Char.isDigit, r.dropWhile Char.isDigit)
            | r => ([], r)
          if h == 24 && fr.any (· != '0') then none
          let f ← if fr.isEmpty then pure 0 else natOfDigits fr
          pure ((h * 3600 + mi * 60 + se : Nat), f, fr.length, r3)
        | _ => none
      else pure (0, 0, 0, rest)
    let tz ← parseTz tzPart
    let total : Int := (days * 86400 + secs - (tz.getD 0) * 60) * (10 : Int) ^ k + frac
    pure ((total, k), tz.isSome)
  | _ => none

/-- What a literal is compared by: SPARQL's `<` orders numbers, plain strings,
booleans, and date-times (dates) among themselves, and nothing else. -/
inductive Key where
  | num (x : Int × Nat)
  | str (s : String)
  | bool (b : Bool)
  | moment (dt : String) (t : Int × Nat) (tz : Bool)
  deriving Repr

def keyOf : Val → Option Key
  | .lit lex dt lang =>
    if numericDts.contains dt then (parseSci? lex).map .num
    else if dt == xsdNs ++ "string" && lang == "" then some (.str lex)
    else if dt == xsdNs ++ "boolean" then
      if lex == "true" || lex == "1" then some (.bool true)
      else if lex == "false" || lex == "0" then some (.bool false) else none
    else if dt == xsdNs ++ "dateTime" || dt == xsdNs ++ "dateTimeStamp" then
      (parseMoment true lex).map fun (t, z) => .moment (xsdNs ++ "dateTime") t z
    else if dt == xsdNs ++ "date" then (parseMoment false lex).map fun (t, z) => .moment dt t z
    else none
  | _ => none

/-- Fourteen hours, the widest time zone, in seconds. -/
def tzSpan : Int := 50400

/-- The order of two keys, none when SPARQL cannot compare them. A time with a
time zone and one without are ordered only when they lie more than fourteen
hours apart (XML Schema's rule); closer, the order is unknown. -/
def keyCmp : Key → Key → Option Ordering
  | .num x, .num y => some (decCmp x y)
  | .str a, .str b => some (compare a b)
  | .bool a, .bool b => some (compare a b)
  | .moment d1 (a, ka) z1, .moment d2 (b, kb) z2 =>
    if d1 != d2 then none else
    let a' := a * (10 : Int) ^ kb
    let b' := b * (10 : Int) ^ ka
    if z1 == z2 then some (compare a' b') else
    let span := tzSpan * (10 : Int) ^ (ka + kb)
    -- the one without a time zone may lie anywhere within fourteen hours
    let (lo, hi) := if z1 then (a', a') else (a' - span, a' + span)
    let (lo', hi') := if z1 then (b' - span, b' + span) else (b', b')
    if hi < lo' then some .lt else if hi' < lo then some .gt else none
  | _, _ => none

/-- `v < w` (or `v ≤ w` with `orEq`) by SPARQL's operators; values it cannot
compare are not in order. -/
def lessOk (orEq : Bool) (v w : Val) : Bool :=
  match keyOf v, keyOf w with
  | some a, some b =>
    match keyCmp a b with
    | some .lt => true
    | some .eq => orEq
    | _ => false
  | _, _ => false

theorem keyCmp_self (k : Key) : keyCmp k k = some .eq ∨ keyCmp k k = none := by
  cases k with
  | num x => left; simp [keyCmp, decCmp]
  | str s => left; simp [keyCmp]
  | bool b => left; cases b <;> rfl
  | moment d t z =>
    obtain ⟨a, k⟩ := t
    left; simp [keyCmp]

/-- `sh:lessThan` is strict: no value is below itself, so a property compared
with itself always breaks it. -/
theorem lessOk_strict_irrefl (v : Val) : lessOk false v v = false := by
  unfold lessOk
  cases h : keyOf v with
  | none => rfl
  | some k => rcases keyCmp_self k with e | e <;> simp [e]

/-- `sh:minInclusive`, `sh:maxInclusive`, `sh:minExclusive`, `sh:maxExclusive`. -/
inductive CmpOp where
  | minIncl | maxIncl | minExcl | maxExcl
  deriving DecidableEq, Repr, Inhabited

/-- `v` keeps the bound `b`; values that cannot be compared with it do not. -/
def cmpOk (op : CmpOp) (b v : Val) : Bool :=
  match op with
  | .minIncl => lessOk true b v
  | .minExcl => lessOk false b v
  | .maxIncl => lessOk true v b
  | .maxExcl => lessOk false v b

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
  /-- `sh:pattern` with `sh:flags`, kept as written for the report -/
  | pattern (re : RX.Regex) (src : String)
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
  | .pattern re _, v => match v with
    | .iri s => re.test s
    | .lit lex _ _ => re.test lex
    | .blank _ => false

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
  /-- `sh:qualifiedValueShape j` with `sh:qualifiedMinCount n`: at least `n`
  values keep `j` and none of `sibs` (the sibling shapes, when
  `sh:qualifiedValueShapesDisjoint` is on) -/
  | qualMin (j : Nat) (sibs : List Nat) (n : Nat)
  /-- the same with `sh:qualifiedMaxCount`: at most `n` such values -/
  | qualMax (j : Nat) (sibs : List Nat) (n : Nat)
  /-- `sh:xone`: every value keeps exactly one of the listed shapes, a shape
  listed twice counting twice -/
  | xone (js : List Nat)
  /-- `sh:lessThan p` (`sh:lessThanOrEquals p` with `orEq`): every value is
  below every value of `p` of the focus node -/
  | lessThan (p : String) (orEq : Bool)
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

open Classical in
/-- A constraint holds of the values `vals` of a focus node `f`; `conf j v`
says that `v` keeps shape `j`. Counting values that keep a shape is counting
by a proposition, so it decides classically; the check counts by its own
answers, and `compFails_nil_iff` shows the two agree. -/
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
  | .qualMin j sibs n => n ≤ (vals.filter fun v => decide (conf j v ∧ ∀ k ∈ sibs, ¬ conf k v)).length
  | .qualMax j sibs n => (vals.filter fun v => decide (conf j v ∧ ∀ k ∈ sibs, ¬ conf k v)).length ≤ n
  | .xone js => ∀ v ∈ vals, (js.filter fun j => decide (conf j v)).length = 1
  | .lessThan p orEq => ∀ v ∈ vals, ∀ w ∈ values g f (some (.fwd p)), lessOk orEq v w = true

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
  | .qualMin j sibs n =>
    if n ≤ (vals.filter fun v => conf j v && !sibs.any (conf · v)).length then [] else [none]
  | .qualMax j sibs n =>
    if (vals.filter fun v => conf j v && !sibs.any (conf · v)).length ≤ n then [] else [none]
  | .xone js => (vals.filter fun v => (js.filter (conf · v)).length != 1).map some
  | .lessThan p orEq =>
    let other := values g f (some (.fwd p))
    vals.flatMap fun v => (other.filter fun w => !lessOk orEq v w).map fun _ => some v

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

open Classical in
/-- Counting values that keep shape `j` and no sibling: by the check's answers
and by the propositions they decide, the same count. -/
theorem qual_count (confB : Nat → Val → Bool) (confP : Nat → Val → Prop)
    (h : ∀ j v, confB j v = true ↔ confP j v) (vals : List Val) (j : Nat) (sibs : List Nat) :
    (vals.filter fun v => confB j v && !sibs.any (confB · v)).length =
      (vals.filter fun v => decide (confP j v ∧ ∀ k ∈ sibs, ¬ confP k v)).length := by
  congr 1
  apply List.filter_congr
  intro v _
  rw [Bool.eq_iff_iff]
  simp [h]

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
  | qualMin j sibs n =>
    simp only [compFails, CompHolds]
    rw [qual_count confB confP h]
    split <;> simp_all
  | qualMax j sibs n =>
    simp only [compFails, CompHolds]
    rw [qual_count confB confP h]
    split <;> simp_all
  | xone js =>
    simp only [compFails, CompHolds, List.map_eq_nil_iff, List.filter_eq_nil_iff, bne_iff_ne, ne_eq,
      Decidable.not_not]
    constructor
    · intro hv v hvm
      rw [← hv v hvm]
      exact congrArg List.length (List.filter_congr fun j _ => by rw [Bool.eq_iff_iff, h]; simp)
    · intro hv v hvm
      rw [← hv v hvm]
      exact congrArg List.length (List.filter_congr fun j _ => by rw [Bool.eq_iff_iff, h]; simp)
  | lessThan p orEq =>
    simp only [compFails, CompHolds, List.flatMap_eq_nil_iff, List.map_eq_nil_iff, List.filter_eq_nil_iff,
      Bool.not_eq_true', Bool.not_eq_false]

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
  | some (.inv (.fwd p)), some v => t.o == x.focus && t.p == p && t.s == v
  | _, _ => false

/-- The fact at position `n` is stated in `g` and links the focus node of `x`
to its value: along the path `p` it reads `focus p value`, against an inverse
path `value p focus`. -/
def Linked (g : Graph) (x : Viol) (n : Nat) : Prop :=
  ∃ t ∈ g, g[n]? = some t ∧
    ((x.path = some (.fwd t.p) ∧ t.s = x.focus ∧ x.value = some t.o) ∨
     (x.path = some (.inv (.fwd t.p)) ∧ t.o = x.focus ∧ x.value = some t.s))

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
