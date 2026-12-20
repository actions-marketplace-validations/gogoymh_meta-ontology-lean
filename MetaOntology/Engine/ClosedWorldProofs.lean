import MetaOntology.Read.Workspace

/-!
# Kernel proofs of the closed-world check

For every closed-world source small enough (`CwSource.kernelOk`) this writes,
into `Proofs.lean`:

* the facts and the shapes, as Lean terms (`<name>_g`, `<name>_s`);
* `<name>_list`: the exact list of breaks, `CW.violations g s = [...]`, by
  `decide +kernel`, so no break is missing and none is extra;
* `<name>`: the verdict read off that list, `CW.Conforms g s` or its negation;
* `<name>_b<k>`: break `k` located by its witness (`CW.Loc`: shape, position
  of the focus node, position in the list, position of the fact), checked by
  lookups (`CW.cw_located`).
-/

namespace MetaOntology
namespace CwLean

def str (s : String) : String := s.quote

def list (xs : List String) : String := "[" ++ ", ".intercalate xs ++ "]"

def val : CW.Val → String
  | .iri s => s!"(.iri {str s})"
  | .blank s => s!"(.blank {str s})"
  | .lit l d g => s!"(.lit {str l} {str d} {str g})"

def optVal : Option CW.Val → String
  | none => "none"
  | some v => s!"(some {val v})"

def optNat : Option Nat → String
  | none => "none"
  | some n => s!"(some {n})"

def path : CW.Path → String
  | .fwd p => s!"(.fwd {str p})"
  | .inv q => s!"(.inv {path q})"
  | .seq a b => s!"(.seq {path a} {path b})"
  | .alt a b => s!"(.alt {path a} {path b})"
  | .zeroOrMore q => s!"(.zeroOrMore {path q})"
  | .oneOrMore q => s!"(.oneOrMore {path q})"
  | .zeroOrOne q => s!"(.zeroOrOne {path q})"

def char (c : Char) : String := s!"(Char.ofNat {c.toNat})"

def rxItem : RX.Item → String
  | .range lo hi => s!"(.range {char lo} {char hi})"
  | .notIn rs => s!"(.notIn {list (rs.map fun r => s!"({char r.1}, {char r.2})")})"

def rxCls (k : RX.Cls) : String := s!"(\{ neg := {k.neg}, items := {list (k.items.map rxItem)} } : RX.Cls)"

/-- A compiled pattern as its syntax tree, so the kernel does not parse it again. -/
def rxRe : RX.Re → String
  | .nothing => ".nothing"
  | .eps => ".eps"
  | .chr k => s!"(.chr {rxCls k})"
  | .bol => ".bol"
  | .eol => ".eol"
  | .cat a b => s!"(.cat {rxRe a} {rxRe b})"
  | .alt a b => s!"(.alt {rxRe a} {rxRe b})"
  | .star a => s!"(.star {rxRe a})"

def regex (r : RX.Regex) : String :=
  s!"(\{ re := {rxRe r.re}, icase := {r.icase}, multiline := {r.multiline} } : RX.Regex)"

def optPath : Option CW.Path → String
  | none => "none"
  | some p => s!"(some {path p})"

def fact (t : CW.Fact) : String := s!"⟨{val t.s}, {str t.p}, {val t.o}⟩"

def nodeKind : CW.NodeKind → String
  | .iri => ".iri" | .blank => ".blank" | .lit => ".lit"
  | .blankOrIri => ".blankOrIri" | .blankOrLit => ".blankOrLit" | .iriOrLit => ".iriOrLit"

def cmpOp : CW.CmpOp → String
  | .minIncl => ".minIncl" | .maxIncl => ".maxIncl" | .minExcl => ".minExcl" | .maxExcl => ".maxExcl"

def test : CW.Test → String
  | .cls c => s!"(.cls {val c})"
  | .datatype d => s!"(.datatype {str d})"
  | .inList vs => s!"(.inList {list (vs.map val)})"
  | .nodeKind k => s!"(.nodeKind {nodeKind k})"
  | .minLength n => s!"(.minLength {n})"
  | .maxLength n => s!"(.maxLength {n})"
  | .languageIn ls => s!"(.languageIn {list (ls.map str)})"
  | .cmp op b => s!"(.cmp {cmpOp op} {val b})"
  | .pattern re src => s!"(.pattern {regex re} {str src})"

def comp : CW.Comp → String
  | .minCount n => s!"(.minCount {n})"
  | .maxCount n => s!"(.maxCount {n})"
  | .each t => s!"(.each {test t})"
  | .hasValue v => s!"(.hasValue {val v})"
  | .node j => s!"(.node {j})"
  | .not_ j => s!"(.not_ {j})"
  | .and_ js => s!"(.and_ {js})"
  | .or_ js => s!"(.or_ {js})"
  | .uniqueLang => ".uniqueLang"
  | .equals p => s!"(.equals {str p})"
  | .disjoint p => s!"(.disjoint {str p})"
  | .closed ls => s!"(.closed {list (ls.map str)})"
  | .qualMin j sibs n => s!"(.qualMin {j} {sibs} {n})"
  | .qualMax j sibs n => s!"(.qualMax {j} {sibs} {n})"
  | .xone js => s!"(.xone {js})"
  | .lessThan p orEq => s!"(.lessThan {str p} {orEq})"

def target : CW.Target → String
  | .cls c => s!"(.cls {val c})"
  | .node n => s!"(.node {val n})"
  | .subjectsOf p => s!"(.subjectsOf {str p})"
  | .objectsOf p => s!"(.objectsOf {str p})"

def shape (s : CW.Shape) : String :=
  s!"\{ targets := {list (s.targets.map target)}, path := {optPath s.path}, comps := {list (s.comps.map comp)}, props := {s.props}, deactivated := {s.deactivated} }"

def viol (x : CW.Viol) : String :=
  s!"\{ shape := {x.shape}, focus := {val x.focus}, path := {optPath x.path}, comp := {comp x.comp}, value := {optVal x.value} }"

def loc (w : CW.Loc) : String :=
  s!"\{ shape := {w.shape}, focusAt := {w.focusAt}, pos := {w.pos}, fact := {optNat w.fact} }"

end CwLean

/-- The theorems of one source, in `Proofs.lean`. -/
def CwSource.listTheorem (s : CwSource) : String := s!"{s.name}_list"
def CwSource.breakTheorem (s : CwSource) (k : Nat) : String := s!"{s.name}_b{k}"

/-- Sanitize free text placed inside a generated `/-! ... -/` comment line so
newlines or nested block-comment delimiters in a file or ontology name cannot
break comment syntax or line-based theorem scanning. -/
def cwCommentText (s : String) : String :=
  (((s.replace "\r" "\\r").replace "\n" "\\n").replace "/-" "/ -").replace "-/" "- /"

/-- Self-contained kernel proof units for the closed-world sources Lean can take
(one unit per source: definitions plus all its theorems). -/
def cwKernelUnits (srcs : Array CwSource) : Array String := Id.run do
  let mut out : Array String := #[]
  for src in srcs do
    if !src.kernelOk then continue
    let g := s!"{src.name}_g"
    let sh := s!"{src.name}_s"
    let mut u := s!"/-! Closed world: {cwCommentText src.ontology} ({cwCommentText src.label}), {src.graph.length} facts, {src.shapes.length} shapes, {src.located.length} break(s) -/\n\n"
    u := u ++ s!"noncomputable def {g} : CW.Graph := {CwLean.list (src.graph.map CwLean.fact)}\n\n"
    u := u ++ s!"noncomputable def {sh} : List CW.Shape := {CwLean.list (src.shapes.map CwLean.shape)}\n\n"
    u := u ++ s!"set_option maxRecDepth 100000 in\ntheorem {src.listTheorem} : CW.violations {g} {sh} = {CwLean.list (src.located.map fun (x, _) => CwLean.viol x)} :=\n  by decide +kernel\n\n"
    if src.located.isEmpty then
      u := u ++ s!"theorem {src.name} : CW.Conforms {g} {sh} :=\n  CW.cw_conforms_of_eq_nil {src.listTheorem}\n\n"
    else
      u := u ++ s!"theorem {src.name} : ¬ CW.Conforms {g} {sh} :=\n  CW.cw_breaks_of_eq_cons {src.listTheorem}\n\n"
    let mut k := 0
    for (x, w) in src.located do
      u := u ++ s!"set_option maxRecDepth 100000 in\ntheorem {src.breakTheorem k} : CW.BreakAt {g} {sh} {CwLean.viol x} {CwLean.optNat w.fact} :=\n  CW.cw_located (w := {CwLean.loc w}) (by decide +kernel)\n\n"
      k := k + 1
    out := out.push u
  return out

/-- Lean source of the kernel proofs of the sources Lean can take. -/
def cwKernelSource (srcs : Array CwSource) : String :=
  String.join (cwKernelUnits srcs).toList

/-- The theorems `cwKernelSource` writes for one source. -/
def CwSource.theorems (src : CwSource) : Array String := Id.run do
  if !src.kernelOk then return #[]
  let mut out := #[src.listTheorem, src.name]
  for k in [0:src.located.length] do out := out.push (src.breakTheorem k)
  return out

end MetaOntology
