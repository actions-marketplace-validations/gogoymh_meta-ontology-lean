import MetaOntology.Read.Types

/-!
# Relations with properties and relations with more than two roles

The rule model has binary properties only. A relation that carries its own
properties (an `EMPLOYS` edge with a `since` date) or that joins more than two
things (`PRESCRIBES`: a doctor, a patient, a drug) is held the way OWL and LinkML
hold it: **reification**. The relation becomes a class, each role a property from
that class to the role's type, and each relation property a property of that
class. One reading is shared by the `property_graph`, Neo4j OGS and LinkML readers:

| What | Rules |
|---|---|
| the relationship class `R̂` | a class term (named class, so it can be mapped) |
| role `ρ` of type `T` | `dom ρ R̂`, `rng ρ T`; `minCard R̂ ρ 1` and `maxCard R̂ ρ 1` unless the role says otherwise |
| relation property `π` | `dom π R̂`; `minCard R̂ π 1` when required; `maxCard R̂ π 1` when single-valued; `enum π vals` |
| a binary relation `R` with properties (roles `source`, `target`) | all of the above, and `chain ρₛ⁻ ρₜ R`: the source of a relationship is `R`-related to its target |

`ρₛ⁻` is an internal inverse of the source role (`inv ρₛ⁻ ρₛ`), never shown or
mapped. The binary relation keeps its own rules (`dom`, `rng`, cardinalities), so
a relation that gains properties keeps every verdict it had. A relation without
properties and with two roles is not reified at all.
-/

namespace MetaOntology

/-- One role of a reified relation. `min`/`max` bound how many fillers one
relationship has in this role (`none`: no bound). -/
structure RoleSpec where
  name : String
  type? : Option Nat := none
  min : Option Nat := some 1
  max : Option Nat := some 1
  deriving Inhabited, Repr

/-- One property of a reified relation. -/
structure RelPropSpec where
  name : String
  required : Bool := false
  single : Bool := true
  enum : List String := []
  text : String := ""
  deriving Inhabited, Repr

/-- What reifying a relation made: the class, the role properties by role name,
the relation properties by name, the new terms and the rules. -/
structure Reified where
  cls : Nat
  roles : Array (String × Nat) := #[]
  props : Array (String × Nat) := #[]
  terms : Array Nat := #[]
  rules : Array Rule := #[]
  deriving Inhabited

/-- Reify a relation: class `clsIri` named `clsName`, its roles and properties
(terms `<clsIri>.<role>`, `<clsIri>.<prop>`), and, for a binary relation
`binary` whose roles are source then target, the chain tying it to the class. -/
def reifyRelation (g0 : Sig) (onto clsIri clsName : String) (binary : Option Nat)
    (roles : Array RoleSpec) (props : Array RelPropSpec) (text : String := "") : Sig × Reified := Id.run do
  let mut g := g0
  let (g1, c) := g.termId clsIri onto clsName
  g := g1.setTerm c fun x => { x with onto := onto, kind := .cls, text := if text.isEmpty then x.text else text }
  let mut r : Reified := { cls := c, terms := #[c] }
  for ro in roles do
    let (g2, p) := g.termId s!"{clsIri}.{ro.name}" onto s!"{clsName}.{ro.name}"
    g := g2.setTerm p fun x => { x with onto := onto, kind := .prop }
    r := { r with roles := r.roles.push (ro.name, p), terms := r.terms.push p }
    r := { r with rules := r.rules.push (.dom p c) }
    if let some t := ro.type? then r := { r with rules := r.rules.push (.rng p t) }
    if let some n := ro.min then
      if n > 0 then r := { r with rules := r.rules.push (.minCard c p n) }
    if let some n := ro.max then r := { r with rules := r.rules.push (.maxCard c p n) }
  for pr in props do
    let (g2, p) := g.termId s!"{clsIri}.{pr.name}" onto s!"{clsName}.{pr.name}"
    g := g2.setTerm p fun x => { x with onto := onto, kind := .data, text := if pr.text.isEmpty then x.text else pr.text }
    r := { r with props := r.props.push (pr.name, p), terms := r.terms.push p }
    r := { r with rules := r.rules.push (.dom p c) }
    if pr.required then r := { r with rules := r.rules.push (.minCard c p 1) }
    if pr.single then r := { r with rules := r.rules.push (.maxCard c p 1) }
    if !pr.enum.isEmpty then r := { r with rules := r.rules.push (.enum p pr.enum) }
  if let some b := binary then
    if r.roles.size == 2 then
      let s := r.roles[0]!.2
      let t := r.roles[1]!.2
      let (g2, q) := g.termId ("_aux:inv:" ++ iriKey s!"{clsIri}.{r.roles[0]!.1}") onto s!"inverse of {clsName}.{r.roles[0]!.1}"
      g := g2
      r := { r with rules := r.rules.push (.inv q s) |>.push (.chain q t b) }
  return (g, r)

end MetaOntology
