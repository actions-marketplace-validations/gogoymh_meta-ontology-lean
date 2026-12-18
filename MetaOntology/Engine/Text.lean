import MetaOntology.Engine.Check

/-!
# Sentences from rules and claims

Every sentence in a report is produced here from a `Rule` or a `Claim`, by one
template per constructor. No Lean syntax and no logic symbols reach the reader.
Korean templates use particles that do not depend on the last syllable of a
name (names are quoted).
-/

namespace MetaOntology

inductive Lang where | en | ko deriving BEq, Inhabited

def Lang.code : Lang → String | .en => "en" | .ko => "ko"

def q (s : String) : String := s!"'{s}'"

/-- A term as the reader sees it: `Name (ontology)`. -/
def Ctx.disp (c : Ctx) (i : Nat) : String :=
  let t := c.term i
  if t.onto == "" then t.iri else s!"{t.name} ({t.onto})"

def Ctx.indDisp (c : Ctx) (i : Nat) : String :=
  let k := c.ws.sig.indNames.getD i ""
  if k.startsWith "key:" then s!"case {shortHash k}" else if k.startsWith "iri:" then (localName (k.drop 4).toString)
  else if k.startsWith "held:" then s!"'{(k.splitOn "|").getLast!}'"
  else s!"case {shortHash k}"

def Ctx.ruleText (c : Ctx) (l : Lang) (r : Rule) : String :=
  let d := c.disp
  match l, r with
  | .en, .sub a b => s!"Every member of {d a} is a member of {d b}."
  | .ko, .sub a b => s!"{q (d a)}에 속하는 것은 모두 {q (d b)}에도 속한다."
  | .en, .disj a b => s!"Nothing is a member of both {d a} and {d b}."
  | .ko, .disj a b => s!"{q (d a)}, {q (d b)} 둘 다에 속하는 것은 없다."
  | .en, .subProp p q' => s!"Every {d p} link is also a {d q'} link."
  | .ko, .subProp p q' => s!"{q (d p)} 관계는 모두 {q (d q')} 관계이기도 하다."
  | .en, .dom p a => s!"Anything with a {d p} value is a member of {d a}."
  | .ko, .dom p a => s!"{q (d p)} 값을 가진 것은 {q (d a)}에 속한다."
  | .en, .rng p a => s!"Every {d p} value is a member of {d a}."
  | .ko, .rng p a => s!"{q (d p)} 값은 모두 {q (d a)}에 속한다."
  | .en, .domAny p as => s!"Anything with a {d p} value is a member of at least one of: {", ".intercalate (as.map d)}."
  | .ko, .domAny p as => s!"{q (d p)} 값을 가진 것은 {", ".intercalate (as.map (q ∘ d))} 중 하나에 속한다."
  | .en, .rngAny p as => s!"Every {d p} value is a member of at least one of: {", ".intercalate (as.map d)}."
  | .ko, .rngAny p as => s!"{q (d p)} 값은 {", ".intercalate (as.map (q ∘ d))} 중 하나에 속한다."
  | .en, .minCard a p n => s!"Every member of {d a} has at least {n} {d p} value{if n == 1 then "" else "s"}."
  | .ko, .minCard a p n => s!"{q (d a)}에 속하는 것은 {q (d p)} 값을 {n}개 이상 가진다."
  | .en, .maxCard a p n => s!"Every member of {d a} has at most {n} {d p} value{if n == 1 then "" else "s"}."
  | .ko, .maxCard a p n => s!"{q (d a)}에 속하는 것은 {q (d p)} 값을 {n}개 이하로 가진다."
  | .en, .enum p vals => s!"Every {d p} value is one of: {", ".intercalate vals}."
  | .ko, .enum p vals => s!"{q (d p)} 값은 다음 가운데 하나다: {", ".intercalate vals}"
  | .en, .key a p => s!"Two members of {d a} with the same {d p} value are the same thing."
  | .ko, .key a p => s!"{q (d p)} 값이 같은 {q (d a)} 두 개는 같은 대상이다."
  | .en, .irrefl p => s!"Nothing has itself as its {d p}."
  | .ko, .irrefl p => s!"자기 자신을 {q (d p)} 값으로 가지는 것은 없다."
  | .en, .defn a b p v => s!"The members of {d a} are exactly the members of {d b} whose {d p} value is {v}."
  | .ko, .defn a b p v => s!"{q (d a)}에 속하는 것은 {q (d p)} 값이 {v}인 {q (d b)}에 해당하는 것과 정확히 같다."
  | .en, .unit p u => s!"{d p} is measured in {u}."
  | .ko, .unit p u => s!"{q (d p)}의 단위: {u}"
  | .en, .sameUnit p q' => s!"{d p} and {d q'} use the same unit."
  | .ko, .sameUnit p q' => s!"{q (d p)}, {q (d q')} 두 속성은 같은 단위를 쓴다."
  | .en, .overlap a b => s!"Something is a member of both {d a} and {d b}."
  | .ko, .overlap a b => s!"{q (d a)}, {q (d b)} 둘 다에 속하는 것이 있다."
  | .en, .isA i a => s!"{c.indDisp i} is a member of {d a}."
  | .ko, .isA i a => s!"{c.indDisp i}: {q (d a)}에 속한다."
  | .en, .notA i a => s!"{c.indDisp i} is not a member of {d a}."
  | .ko, .notA i a => s!"{c.indDisp i}: {q (d a)}에 속하지 않는다."
  | .en, .edge p i j => s!"{c.indDisp i} has {c.indDisp j} as its {d p}."
  | .ko, .edge p i j => s!"{c.indDisp i}의 {q (d p)} 값: {c.indDisp j}"
  | .en, .attr p i v => s!"{c.indDisp i} has {d p} {v}."
  | .ko, .attr p i v => s!"{c.indDisp i}의 {q (d p)} 값: {v}"
  | .en, .someVal a p v => s!"Every member of {d a} has a {d p} value that is a member of {d v}."
  | .ko, .someVal a p v => s!"{q (d a)}에 속하는 것은 {q (d v)}에 속하는 {q (d p)} 값을 하나 이상 가진다."
  | .en, .allVal a p v => s!"Every {d p} value of a member of {d a} is a member of {d v}."
  | .ko, .allVal a p v => s!"{q (d a)}에 속하는 것의 {q (d p)} 값은 모두 {q (d v)}에 속한다."
  | .en, .inter a bs => s!"Anything that is a member of all of {", ".intercalate (bs.map d)} is a member of {d a}."
  | .ko, .inter a bs => s!"{", ".intercalate (bs.map (q ∘ d))}에 모두 속하는 것은 {q (d a)}에 속한다."
  | .en, .hasVal a p i => s!"Every member of {d a} has {c.indDisp i} as its {d p} value."
  | .ko, .hasVal a p i => s!"{q (d a)}에 속하는 것은 {q (d p)} 값으로 {c.indDisp i}를 가진다."
  | .en, .hasLit a p v => s!"Every member of {d a} has {d p} value {v}."
  | .ko, .hasLit a p v => s!"{q (d a)}에 속하는 것은 {q (d p)} 값으로 {v}를 가진다."
  | .en, .union a bs => s!"Every member of {d a} is a member of at least one of: {", ".intercalate (bs.map d)}."
  | .ko, .union a bs => s!"{q (d a)}에 속하는 것은 {", ".intercalate (bs.map (q ∘ d))} 중 하나에 속한다."
  | .en, .comp a b => s!"The members of {d a} are exactly the things that are not members of {d b}."
  | .ko, .comp a b => s!"{q (d a)}에 속하는 것은 {q (d b)}에 속하지 않는 것과 정확히 같다."
  | .en, .inv p q' => s!"{d p} and {d q'} are inverses of each other."
  | .ko, .inv p q' => s!"{q (d p)}와 {q (d q')}는 서로 역관계다."
  | .en, .trans p => s!"{d p} is transitive."
  | .ko, .trans p => s!"{q (d p)}는 추이 관계다."
  | .en, .symm p => s!"{d p} is symmetric."
  | .ko, .symm p => s!"{q (d p)}는 대칭 관계다."
  | .en, .someValRev a p v => s!"Anything with a {d p} value in {d v} is a member of {d a}."
  | .ko, .someValRev a p v => s!"{q (d v)}에 속하는 {q (d p)} 값을 가진 것은 {q (d a)}에 속한다."
  | .en, .allValRev a p v => s!"Anything whose {d p} values are all in {d v} is a member of {d a}."
  | .ko, .allValRev a p v => s!"{q (d p)} 값이 모두 {q (d v)}에 속하는 것은 {q (d a)}에 속한다."
  | .en, .hasValRev a p i => s!"Anything with {c.indDisp i} as its {d p} value is a member of {d a}."
  | .ko, .hasValRev a p i => s!"{q (d p)} 값으로 {c.indDisp i}를 가진 것은 {q (d a)}에 속한다."
  | .en, .hasLitRev a p v => s!"Anything with {d p} value {v} is a member of {d a}."
  | .ko, .hasLitRev a p v => s!"{q (d p)} 값으로 {v}를 가진 것은 {q (d a)}에 속한다."
  | .en, .minCardRev a p n => s!"Anything with at least {n} {d p} value{if n == 1 then "" else "s"} is a member of {d a}."
  | .ko, .minCardRev a p n => s!"{q (d p)} 값을 {n}개 이상 가진 것은 {q (d a)}에 속한다."
  | .en, .func p => s!"Nothing has more than one {d p} value."
  | .ko, .func p => s!"{q (d p)} 값은 하나 이하만 가질 수 있다."
  | .en, .maxCardRev a p n => s!"Anything with at most {n} {d p} value{if n == 1 then "" else "s"} is a member of {d a}."
  | .ko, .maxCardRev a p n => s!"{q (d p)} 값을 {n}개 이하로 가진 것은 {q (d a)}에 속한다."
  | .en, .oneOf a is => s!"The members of {d a} are exactly: {", ".intercalate (is.map c.indDisp)}."
  | .ko, .oneOf a is => s!"{q (d a)}에 속하는 것은 다음 대상과 정확히 같다: {", ".intercalate (is.map c.indDisp)}"
  | .en, .diffInd i j => s!"{c.indDisp i} and {c.indDisp j} are different individuals."
  | .ko, .diffInd i j => s!"{c.indDisp i}와 {c.indDisp j}는 서로 다른 개체다."
  | .en, .chain p q' r => s!"A {d q'} value of a {d p} value is a {d r} value."
  | .ko, .chain p q' r => s!"{q (d p)} 관계 뒤에 {q (d q')} 관계가 이어지면 처음과 끝은 {q (d r)} 관계다."
  | .en, .disjProp p q' => s!"No pair is linked by both {d p} and {d q'}."
  | .ko, .disjProp p q' => s!"{q (d p)} 관계와 {q (d q')} 관계를 함께 맺는 쌍은 없다."
  | .en, .self a p => s!"Every member of {d a} is related to itself by {d p}."
  | .ko, .self a p => s!"{q (d a)}에 속하는 것은 {q (d p)}로 자기 자신과 이어진다."
  | .en, .selfRev a p => s!"Anything related to itself by {d p} is a member of {d a}."
  | .ko, .selfRev a p => s!"{q (d p)}로 자기 자신과 이어진 것은 {q (d a)}에 속한다."
  | .en, .refl p => s!"Everything is related to itself by {d p}."
  | .ko, .refl p => s!"모든 것은 {q (d p)}로 자기 자신과 이어진다."

/-- A property rule as the report asks or states it. -/
def Ctx.propText (c : Ctx) (l : Lang) (r : PropRule) : String :=
  let d := c.disp
  match l, r with
  | .en, .dom p a => s!"Every subject of {d p} is a member of {d a}."
  | .ko, .dom p a => s!"{q (d p)}의 주어는 모두 {q (d a)}에 속한다."
  | .en, .rng p a => s!"Every {d p} value is a member of {d a}."
  | .ko, .rng p a => s!"{q (d p)}의 값은 모두 {q (d a)}에 속한다."
  | .en, .subProp p q' => s!"Every {d p} link is also a {d q'} link."
  | .ko, .subProp p q' => s!"{q (d p)} 관계는 모두 {q (d q')} 관계이기도 하다."
  | .en, .func p => s!"Nothing has more than one {d p} value."
  | .ko, .func p => s!"{q (d p)} 값은 하나 이하만 가질 수 있다."
  | .en, .invFunc p => s!"No two things share a {d p} value."
  | .ko, .invFunc p => s!"같은 {q (d p)} 값을 가진 것은 둘 이상 있을 수 없다."
  | .en, .symm p => s!"Every {d p} link holds in both directions."
  | .ko, .symm p => s!"{q (d p)} 관계는 언제나 양쪽 방향으로 성립한다."
  | .en, .trans p => s!"Two {d p} links in a row always make one {d p} link."
  | .ko, .trans p => s!"{q (d p)} 관계가 두 번 이어지면 처음과 끝도 {q (d p)} 관계다."
  | .en, .irrefl p => s!"Nothing has itself as its {d p}."
  | .ko, .irrefl p => s!"자기 자신을 {q (d p)} 값으로 가지는 것은 없다."
  | .en, .disjProp p q' => s!"No pair is linked by both {d p} and {d q'}."
  | .ko, .disjProp p q' => s!"{q (d p)} 관계와 {q (d q')} 관계를 함께 맺는 쌍은 없다."
  | .en, .unusable p => s!"No pair can be linked by {d p}."
  | .ko, .unusable p => s!"{q (d p)} 관계로 이어지는 쌍은 하나도 있을 수 없다."

def Ctx.claimText (c : Ctx) (l : Lang) (cl : Claim) : String :=
  let d := c.disp
  match l, cl with
  | .en, .sub a b => s!"Every member of {d a} is a member of {d b}."
  | .ko, .sub a b => s!"{q (d a)}에 속하는 것은 모두 {q (d b)}에도 속한다."
  | .en, .disj a b => s!"Nothing can be a member of both {d a} and {d b}."
  | .ko, .disj a b => s!"{q (d a)}, {q (d b)} 둘 다에 속할 수 있는 것은 없다."
  | .en, .empty a => s!"Nothing can be a member of {d a}."
  | .ko, .empty a => s!"{q (d a)}에는 아무것도 속할 수 없다."
  | .en, .incons => "The rules contradict each other."
  | .ko, .incons => "규칙끼리 서로 모순된다."
  | l, .prop r => c.propText l r

def Ctx.relText (c : Ctx) (l : Lang) (x y : Nat) (rel : Rel) : String :=
  let d := c.disp
  match l, rel with
  | .en, .same => s!"{d x} is the same as {d y}"
  | .ko, .same => s!"{q (d x)}, {q (d y)}: 같은 개념"
  | .en, .narrower => s!"{d x} is narrower than {d y}"
  | .ko, .narrower => s!"{q (d x)}에 속하는 것은 모두 {q (d y)}에도 속한다"
  | .en, .broader => s!"{d x} is broader than {d y}"
  | .ko, .broader => s!"{q (d y)}에 속하는 것은 모두 {q (d x)}에도 속한다"
  | .en, .overlaps => s!"{d x} overlaps {d y}"
  | .ko, .overlaps => s!"{q (d x)}, {q (d y)} 둘 다에 속하는 것이 있다"
  | .en, .disjoint => s!"{d x} and {d y} do not overlap"
  | .ko, .disjoint => s!"{q (d x)}, {q (d y)} 둘 다에 속하는 것은 없다"

/-- Rule as Lean source, for generated kernel proofs. -/
def Rule.toLean : Rule → String
  | .sub a b => s!".sub {a} {b}"
  | .disj a b => s!".disj {a} {b}"
  | .subProp p q => s!".subProp {p} {q}"
  | .dom p a => s!".dom {p} {a}"
  | .rng p a => s!".rng {p} {a}"
  | .domAny p as => s!".domAny {p} {as}"
  | .rngAny p as => s!".rngAny {p} {as}"
  | .minCard a p n => s!".minCard {a} {p} {n}"
  | .maxCard a p n => s!".maxCard {a} {p} {n}"
  | .enum p vals => s!".enum {p} {repr vals}"
  | .key a p => s!".key {a} {p}"
  | .irrefl p => s!".irrefl {p}"
  | .defn a b p v => s!".defn {a} {b} {p} {repr v}"
  | .unit p u => s!".unit {p} {repr u}"
  | .sameUnit p q => s!".sameUnit {p} {q}"
  | .overlap a b => s!".overlap {a} {b}"
  | .isA i a => s!".isA {i} {a}"
  | .notA i a => s!".notA {i} {a}"
  | .edge p i j => s!".edge {p} {i} {j}"
  | .attr p i v => s!".attr {p} {i} {repr v}"
  | .someVal a p d => s!".someVal {a} {p} {d}"
  | .allVal a p d => s!".allVal {a} {p} {d}"
  | .inter a bs => s!".inter {a} {bs}"
  | .hasVal a p i => s!".hasVal {a} {p} {i}"
  | .hasLit a p v => s!".hasLit {a} {p} {repr v}"
  | .union a bs => s!".union {a} {bs}"
  | .comp a b => s!".comp {a} {b}"
  | .inv p q => s!".inv {p} {q}"
  | .trans p => s!".trans {p}"
  | .symm p => s!".symm {p}"
  | .someValRev a p d => s!".someValRev {a} {p} {d}"
  | .allValRev a p d => s!".allValRev {a} {p} {d}"
  | .hasValRev a p i => s!".hasValRev {a} {p} {i}"
  | .hasLitRev a p v => s!".hasLitRev {a} {p} {repr v}"
  | .minCardRev a p n => s!".minCardRev {a} {p} {n}"
  | .func p => s!".func {p}"
  | .maxCardRev a p n => s!".maxCardRev {a} {p} {n}"
  | .oneOf a is => s!".oneOf {a} {is}"
  | .diffInd i j => s!".diffInd {i} {j}"
  | .chain p q r => s!".chain {p} {q} {r}"
  | .disjProp p q => s!".disjProp {p} {q}"
  | .self a p => s!".self {a} {p}"
  | .selfRev a p => s!".selfRev {a} {p}"
  | .refl p => s!".refl {p}"

def PropRule.toLean : PropRule → String
  | .dom p a => s!".dom {p} {a}"
  | .rng p a => s!".rng {p} {a}"
  | .subProp p q => s!".subProp {p} {q}"
  | .func p => s!".func {p}"
  | .invFunc p => s!".invFunc {p}"
  | .symm p => s!".symm {p}"
  | .trans p => s!".trans {p}"
  | .irrefl p => s!".irrefl {p}"
  | .disjProp p q => s!".disjProp {p} {q}"
  | .unusable p => s!".unusable {p}"

/-- The name of a property rule in the JSON report, and its terms. -/
def PropRule.form : PropRule → String × List Nat
  | .dom p a => ("dom", [p, a])
  | .rng p a => ("rng", [p, a])
  | .subProp p q => ("subProp", [p, q])
  | .func p => ("func", [p])
  | .invFunc p => ("invFunc", [p])
  | .symm p => ("symm", [p])
  | .trans p => ("trans", [p])
  | .irrefl p => ("irrefl", [p])
  | .disjProp p q => ("disjProp", [p, q])
  | .unusable p => ("unusable", [p])

/-- Read back `PropRule.form`. -/
def PropRule.ofForm? : String → List Nat → Option PropRule
  | "dom", [p, a] => some (.dom p a)
  | "rng", [p, a] => some (.rng p a)
  | "subProp", [p, q] => some (.subProp p q)
  | "func", [p] => some (.func p)
  | "invFunc", [p] => some (.invFunc p)
  | "symm", [p] => some (.symm p)
  | "trans", [p] => some (.trans p)
  | "irrefl", [p] => some (.irrefl p)
  | "disjProp", [p, q] => some (.disjProp p q)
  | "unusable", [p] => some (.unusable p)
  | _, _ => none

def Claim.toLean : Claim → String
  | .prop r => s!".prop ({r.toLean})"
  | .sub a b => s!".sub {a} {b}"
  | .disj a b => s!".disj {a} {b}"
  | .empty a => s!".empty {a}"
  | .incons => ".incons"

/-- Structured form of a rule for the JSON report, so a reader can rebuild it. -/
def Rule.toJson (r : Rule) : Lean.Json :=
  let n (k : Nat) : Lean.Json := Lean.Json.num k
  let s (x : String) : Lean.Json := Lean.Json.str x
  let mk (kind : String) (args : List Lean.Json) : Lean.Json :=
    Lean.Json.mkObj [("kind", s kind), ("args", Lean.Json.arr args.toArray)]
  match r with
  | .sub a b => mk "sub" [n a, n b]
  | .disj a b => mk "disj" [n a, n b]
  | .subProp p q => mk "subProp" [n p, n q]
  | .dom p a => mk "dom" [n p, n a]
  | .rng p a => mk "rng" [n p, n a]
  | .domAny p as => mk "domAny" [n p, Lean.Json.arr (as.map n).toArray]
  | .rngAny p as => mk "rngAny" [n p, Lean.Json.arr (as.map n).toArray]
  | .minCard a p k => mk "minCard" [n a, n p, n k]
  | .maxCard a p k => mk "maxCard" [n a, n p, n k]
  | .enum p vals => mk "enum" [n p, Lean.Json.arr (vals.map s).toArray]
  | .key a p => mk "key" [n a, n p]
  | .irrefl p => mk "irrefl" [n p]
  | .defn a b p v => mk "defn" [n a, n b, n p, s v]
  | .unit p u => mk "unit" [n p, s u]
  | .sameUnit p q => mk "sameUnit" [n p, n q]
  | .overlap a b => mk "overlap" [n a, n b]
  | .isA i a => mk "isA" [n i, n a]
  | .notA i a => mk "notA" [n i, n a]
  | .edge p i j => mk "edge" [n p, n i, n j]
  | .attr p i v => mk "attr" [n p, n i, s v]
  | .someVal a p d => mk "someVal" [n a, n p, n d]
  | .allVal a p d => mk "allVal" [n a, n p, n d]
  | .inter a bs => mk "inter" [n a, Lean.Json.arr (bs.map n).toArray]
  | .hasVal a p i => mk "hasVal" [n a, n p, n i]
  | .hasLit a p v => mk "hasLit" [n a, n p, s v]
  | .union a bs => mk "union" [n a, Lean.Json.arr (bs.map n).toArray]
  | .comp a b => mk "comp" [n a, n b]
  | .inv p q => mk "inv" [n p, n q]
  | .trans p => mk "trans" [n p]
  | .symm p => mk "symm" [n p]
  | .someValRev a p d => mk "someValRev" [n a, n p, n d]
  | .allValRev a p d => mk "allValRev" [n a, n p, n d]
  | .hasValRev a p i => mk "hasValRev" [n a, n p, n i]
  | .hasLitRev a p v => mk "hasLitRev" [n a, n p, s v]
  | .minCardRev a p k => mk "minCardRev" [n a, n p, n k]
  | .func p => mk "func" [n p]
  | .maxCardRev a p k => mk "maxCardRev" [n a, n p, n k]
  | .oneOf a is => mk "oneOf" [n a, Lean.Json.arr (is.map n).toArray]
  | .diffInd i j => mk "diffInd" [n i, n j]
  | .chain p q r => mk "chain" [n p, n q, n r]
  | .disjProp p q => mk "disjProp" [n p, n q]
  | .self a p => mk "self" [n a, n p]
  | .selfRev a p => mk "selfRev" [n a, n p]
  | .refl p => mk "refl" [n p]

def Claim.toJson (c : Claim) : Lean.Json :=
  let n (k : Nat) : Lean.Json := Lean.Json.num k
  match c with
  | .sub a b => Lean.Json.mkObj [("kind", "sub"), ("args", Lean.Json.arr #[n a, n b])]
  | .disj a b => Lean.Json.mkObj [("kind", "disj"), ("args", Lean.Json.arr #[n a, n b])]
  | .empty a => Lean.Json.mkObj [("kind", "empty"), ("args", Lean.Json.arr #[n a])]
  | .incons => Lean.Json.mkObj [("kind", "incons"), ("args", Lean.Json.arr #[])]
  | .prop r => Lean.Json.mkObj [("kind", Lean.Json.str ("prop:" ++ r.form.1)),
      ("args", Lean.Json.arr (r.form.2.map n).toArray)]

/-- Read back a rule written by `Rule.toJson`. -/
def Rule.ofJson? (j : Lean.Json) : Option Rule := do
  let kind ← (jStr j "kind")
  let args := jArr j "args"
  let n (i : Nat) : Option Nat := match args[i]? with
    | some (.num k) => some k.mantissa.toNat
    | _ => none
  let s (i : Nat) : Option String := match args[i]? with
    | some (.str x) => some x
    | _ => none
  let ns (i : Nat) : Option (List Nat) := match args[i]? with
    | some (.arr xs) => some (xs.toList.filterMap fun x => match x with | .num k => some k.mantissa.toNat | _ => none)
    | _ => none
  let ss (i : Nat) : Option (List String) := match args[i]? with
    | some (.arr xs) => some (xs.toList.filterMap fun x => match x with | .str k => some k | _ => none)
    | _ => none
  match kind with
  | "sub" => return .sub (← n 0) (← n 1)
  | "disj" => return .disj (← n 0) (← n 1)
  | "subProp" => return .subProp (← n 0) (← n 1)
  | "dom" => return .dom (← n 0) (← n 1)
  | "rng" => return .rng (← n 0) (← n 1)
  | "domAny" => return .domAny (← n 0) (← ns 1)
  | "rngAny" => return .rngAny (← n 0) (← ns 1)
  | "minCard" => return .minCard (← n 0) (← n 1) (← n 2)
  | "maxCard" => return .maxCard (← n 0) (← n 1) (← n 2)
  | "enum" => return .enum (← n 0) (← ss 1)
  | "key" => return .key (← n 0) (← n 1)
  | "irrefl" => return .irrefl (← n 0)
  | "defn" => return .defn (← n 0) (← n 1) (← n 2) (← s 3)
  | "unit" => return .unit (← n 0) (← s 1)
  | "sameUnit" => return .sameUnit (← n 0) (← n 1)
  | "overlap" => return .overlap (← n 0) (← n 1)
  | "isA" => return .isA (← n 0) (← n 1)
  | "notA" => return .notA (← n 0) (← n 1)
  | "edge" => return .edge (← n 0) (← n 1) (← n 2)
  | "attr" => return .attr (← n 0) (← n 1) (← s 2)
  | "someVal" => return .someVal (← n 0) (← n 1) (← n 2)
  | "allVal" => return .allVal (← n 0) (← n 1) (← n 2)
  | "inter" => return .inter (← n 0) (← ns 1)
  | "hasVal" => return .hasVal (← n 0) (← n 1) (← n 2)
  | "hasLit" => return .hasLit (← n 0) (← n 1) (← s 2)
  | "union" => return .union (← n 0) (← ns 1)
  | "comp" => return .comp (← n 0) (← n 1)
  | "inv" => return .inv (← n 0) (← n 1)
  | "trans" => return .trans (← n 0)
  | "symm" => return .symm (← n 0)
  | "someValRev" => return .someValRev (← n 0) (← n 1) (← n 2)
  | "allValRev" => return .allValRev (← n 0) (← n 1) (← n 2)
  | "hasValRev" => return .hasValRev (← n 0) (← n 1) (← n 2)
  | "hasLitRev" => return .hasLitRev (← n 0) (← n 1) (← s 2)
  | "minCardRev" => return .minCardRev (← n 0) (← n 1) (← n 2)
  | "func" => return .func (← n 0)
  | "maxCardRev" => return .maxCardRev (← n 0) (← n 1) (← n 2)
  | "oneOf" => return .oneOf (← n 0) (← ns 1)
  | "diffInd" => return .diffInd (← n 0) (← n 1)
  | "chain" => return .chain (← n 0) (← n 1) (← n 2)
  | "disjProp" => return .disjProp (← n 0) (← n 1)
  | "self" => return .self (← n 0) (← n 1)
  | "selfRev" => return .selfRev (← n 0) (← n 1)
  | "refl" => return .refl (← n 0)
  | _ => none

def Claim.ofJson? (j : Lean.Json) : Option Claim := do
  let kind ← jStr j "kind"
  let args := jArr j "args"
  let n (i : Nat) : Option Nat := match args[i]? with
    | some (.num k) => some k.mantissa.toNat
    | _ => none
  match kind with
  | "sub" => return .sub (← n 0) (← n 1)
  | "disj" => return .disj (← n 0) (← n 1)
  | "empty" => return .empty (← n 0)
  | "incons" => return .incons
  | k =>
    if !k.startsWith "prop:" then none
    else
      let ts ← (List.range args.size).mapM n
      (PropRule.ofForm? (k.drop 5).toString ts).map .prop

end MetaOntology
