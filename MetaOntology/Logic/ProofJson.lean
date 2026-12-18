import Lean.Data.Json
import MetaOntology.Logic.Proof
import MetaOntology.Logic.Judge

/-!
# JSON form of a `Proof` and a `FinModel`

`Proof.toJson` / `proofFromJson` and `FinModel.toJson` / `finModelFromJson`
are inverses on the values the prover and the model finder emit. The
certificate stores these objects and `cert-verify` runs `checkProof` and
`FinModel.checkAll` on what it reads back.
-/

namespace MetaOntology

open Lean (Json)

private def n (x : Nat) : Json := Json.num x
private def b (x : Bool) : Json := Json.bool x
private def s (x : String) : Json := Json.str x
private def ns (xs : List Nat) : Json := Json.arr (xs.map n).toArray
private def ss (xs : List String) : Json := Json.arr (xs.map Json.str).toArray

private def node (k : String) (args : List Json) : Json :=
  Json.mkObj [("k", Json.str k), ("a", Json.arr args.toArray)]

private def kindOf (j : Json) : Except String String :=
  match j.getObjVal? "k" with
  | .ok (.str k) => return k
  | _ => throw "proof node is missing a string kind"

private def argsOf (j : Json) : Except String (Array Json) :=
  match j.getObjVal? "a" with
  | .ok (.arr a) => return a
  | _ => throw "proof node is missing an argument array"

private def natAt (a : Array Json) (i : Nat) : Except String Nat :=
  match a[i]? with
  | some (.num num) =>
    if num.exponent == 0 && num.mantissa ≥ 0 then return num.mantissa.toNat
    else throw s!"argument {i} is not a non-negative integer"
  | _ => throw s!"argument {i} is not a number"

private def boolAt (a : Array Json) (i : Nat) : Except String Bool :=
  match a[i]? with
  | some (.bool b) => return b
  | _ => throw s!"argument {i} is not a boolean"

private def strAt (a : Array Json) (i : Nat) : Except String String :=
  match a[i]? with
  | some (.str s) => return s
  | _ => throw s!"argument {i} is not a string"

private def natListAt (a : Array Json) (i : Nat) : Except String (List Nat) :=
  match a[i]? with
  | some (.arr xs) => xs.toList.mapM fun x =>
      match x with
      | .num num =>
        if num.exponent == 0 && num.mantissa ≥ 0 then return num.mantissa.toNat
        else throw "list contains a non-integer"
      | _ => throw "list contains a non-number"
  | _ => throw s!"argument {i} is not a number list"

private def strListAt (a : Array Json) (i : Nat) : Except String (List String) :=
  match a[i]? with
  | some (.arr xs) => xs.toList.mapM fun x =>
      match x with
      | .str s => return s
      | _ => throw "list contains a non-string"
  | _ => throw s!"argument {i} is not a string list"

def PropStep.toJson : PropStep → Json
  | .subProp p q rev => node "subProp" [n p, n q, b rev]
  | .invL p q rev => node "invL" [n p, n q, b rev]
  | .invR p q rev => node "invR" [n p, n q, b rev]
  | .symm p rev => node "symm" [n p, b rev]

def propStepFromJson (j : Json) : Except String PropStep := do
  let k ← kindOf j
  let a ← argsOf j
  match k with
  | "subProp" => return .subProp (← natAt a 0) (← natAt a 1) (← boolAt a 2)
  | "invL" => return .invL (← natAt a 0) (← natAt a 1) (← boolAt a 2)
  | "invR" => return .invR (← natAt a 0) (← natAt a 1) (← boolAt a 2)
  | "symm" => return .symm (← natAt a 0) (← boolAt a 1)
  | other => throw s!"unknown property step '{other}'"

private def chainJson (xs : List PropStep) : Json :=
  Json.arr (xs.map PropStep.toJson).toArray

private def chainFrom (j : Json) : Except String (List PropStep) :=
  match j with
  | .arr xs => xs.toList.mapM propStepFromJson
  | _ => throw "property chain is not an array"

private def chainAt (a : Array Json) (i : Nat) : Except String (List PropStep) :=
  match a[i]? with
  | some j => chainFrom j
  | none => throw s!"argument {i} is missing"

def UnitStep.toJson (st : UnitStep) : Json :=
  node "unit" [n st.p, n st.q, b st.rev]

def unitStepFromJson (j : Json) : Except String UnitStep := do
  let a ← argsOf j
  return { p := ← natAt a 0, q := ← natAt a 1, rev := ← boolAt a 2 }

private def unitsJson (xs : List UnitStep) : Json :=
  Json.arr (xs.map UnitStep.toJson).toArray

private def unitsAt (a : Array Json) (i : Nat) : Except String (List UnitStep) :=
  match a[i]? with
  | some (.arr xs) => xs.toList.mapM unitStepFromJson
  | _ => throw s!"argument {i} is not a unit chain"

private def arg (a : Array Json) (i : Nat) : Except String Json :=
  match a[i]? with
  | some j => return j
  | none => throw s!"argument {i} is missing"

def Step.toJson : Step → Json
  | .sub u a b => node "sub" [n u, n a, n b]
  | .subPropRel p q u v => node "subPropRel" [n p, n q, n u, n v]
  | .subPropOut p q u => node "subPropOut" [n p, n q, n u]
  | .subPropIn p q u => node "subPropIn" [n p, n q, n u]
  | .subPropLit p q u s => node "subPropLit" [n p, n q, n u, Json.str s]
  | .domRel p a u v => node "domRel" [n p, n a, n u, n v]
  | .domOut p a u => node "domOut" [n p, n a, n u]
  | .domLit p a u s => node "domLit" [n p, n a, n u, Json.str s]
  | .rngRel p a u v => node "rngRel" [n p, n a, n u, n v]
  | .rngIn p a v => node "rngIn" [n p, n a, n v]
  | .relOut p u v => node "relOut" [n p, n u, n v]
  | .relIn p u v => node "relIn" [n p, n u, n v]
  | .litOut p u s => node "litOut" [n p, n u, Json.str s]
  | .inter u a bs => node "inter" [n u, n a, ns bs]
  | .invRel p q u v rev => node "invRel" [n p, n q, n u, n v, b rev]
  | .invOutIn p q u rev => node "invOutIn" [n p, n q, n u, b rev]
  | .invInOut p q u rev => node "invInOut" [n p, n q, n u, b rev]
  | .symmRel p u v => node "symmRel" [n p, n u, n v]
  | .symmOutIn p u => node "symmOutIn" [n p, n u]
  | .symmInOut p u => node "symmInOut" [n p, n u]
  | .trans p u v w => node "trans" [n p, n u, n v, n w]
  | .allVal a p d u v => node "allVal" [n a, n p, n d, n u, n v]
  | .hasLit a p u s => node "hasLit" [n a, n p, n u, Json.str s]
  | .defnCls a b p u s => node "defnCls" [n a, n b, n p, n u, Json.str s]
  | .defnLit a b p u s => node "defnLit" [n a, n b, n p, n u, Json.str s]
  | .defnRev a b p u s => node "defnRev" [n a, n b, n p, n u, Json.str s]
  | .someValOut a p d u => node "someValOut" [n a, n p, n d, n u]
  | .minCardOut a p n_ u => node "minCardOut" [n a, n p, n n_, n u]
  | .someValRev a p d u v => node "someValRev" [n a, n p, n d, n u, n v]
  | .hasValRev a p i u v => node "hasValRev" [n a, n p, n i, n u, n v]
  | .hasLitRev a p u s => node "hasLitRev" [n a, n p, n u, Json.str s]
  | .minCardRevZero a p u => node "minCardRevZero" [n a, n p, n u]
  | .minCardRevOne a p u => node "minCardRevOne" [n a, n p, n u]
  | .minCardRevSub a p n_ c q m u ch => node "minCardRevSub" [n a, n p, n n_, n c, n q, n m, n u, chainJson ch]
  | .minCardRevWitnesses a p n_ u vs => node "minCardRevWitnesses" [n a, n p, n n_, n u, ns vs]
  | .maxCardRevSub a p n_ c q m u ch => node "maxCardRevSub" [n a, n p, n n_, n c, n q, n m, n u, chainJson ch]
  | .maxCardRevFunc a p n_ q u ch => node "maxCardRevFunc" [n a, n p, n n_, n q, n u, chainJson ch]
  | .funcEq p u v w => node "funcEq" [n p, n u, n v, n w]
  | .maxCard1Eq a p m u v w => node "maxCard1Eq" [n a, n p, n m, n u, n v, n w]
  | .keyEq a p u v w => node "keyEq" [n a, n p, n u, n v, n w]
  | .indEq u v i => node "indEq" [n u, n v, n i]
  | .eqSymm u v => node "eqSymm" [n u, n v]
  | .eqSubstCls u v a => node "eqSubstCls" [n u, n v, n a]
  | .eqSubstNegCls u v a => node "eqSubstNegCls" [n u, n v, n a]
  | .eqSubstRelL p u v w => node "eqSubstRelL" [n p, n u, n v, n w]
  | .eqSubstRelR p u v w => node "eqSubstRelR" [n p, n u, n v, n w]
  | .eqSubstLit p u v s => node "eqSubstLit" [n p, n u, n v, Json.str s]
  | .eqSubstInd u v i => node "eqSubstInd" [n u, n v, n i]
  | .isA u i a => node "isA" [n u, n i, n a]
  | .notA u i a => node "notA" [n u, n i, n a]
  | .edge p i j u v => node "edge" [n p, n i, n j, n u, n v]
  | .attr p i u s => node "attr" [n p, n i, n u, Json.str s]
  | .oneOfRev a u i is => node "oneOfRev" [n a, n u, n i, ns is]
  | .compNeg a b u rev => node "compNeg" [n a, n b, n u, Json.bool rev]
  | .compPos a b u rev => node "compPos" [n a, n b, n u, Json.bool rev]
  | .diffInd i j u v => node "diffInd" [n i, n j, n u, n v]
  | .chain p q r u v w => node "chain" [n p, n q, n r, n u, n v, n w]

def stepFromJson (j : Json) : Except String Step := do
  let k ← kindOf j
  let a ← argsOf j
  match k with
  | "sub" => return .sub (← natAt a 0) (← natAt a 1) (← natAt a 2)
  | "subPropRel" => return .subPropRel (← natAt a 0) (← natAt a 1) (← natAt a 2) (← natAt a 3)
  | "subPropOut" => return .subPropOut (← natAt a 0) (← natAt a 1) (← natAt a 2)
  | "subPropIn" => return .subPropIn (← natAt a 0) (← natAt a 1) (← natAt a 2)
  | "subPropLit" => return .subPropLit (← natAt a 0) (← natAt a 1) (← natAt a 2) (← strAt a 3)
  | "domRel" => return .domRel (← natAt a 0) (← natAt a 1) (← natAt a 2) (← natAt a 3)
  | "domOut" => return .domOut (← natAt a 0) (← natAt a 1) (← natAt a 2)
  | "domLit" => return .domLit (← natAt a 0) (← natAt a 1) (← natAt a 2) (← strAt a 3)
  | "rngRel" => return .rngRel (← natAt a 0) (← natAt a 1) (← natAt a 2) (← natAt a 3)
  | "rngIn" => return .rngIn (← natAt a 0) (← natAt a 1) (← natAt a 2)
  | "relOut" => return .relOut (← natAt a 0) (← natAt a 1) (← natAt a 2)
  | "relIn" => return .relIn (← natAt a 0) (← natAt a 1) (← natAt a 2)
  | "litOut" => return .litOut (← natAt a 0) (← natAt a 1) (← strAt a 2)
  | "inter" => return .inter (← natAt a 0) (← natAt a 1) (← natListAt a 2)
  | "invRel" => return .invRel (← natAt a 0) (← natAt a 1) (← natAt a 2) (← natAt a 3) (← boolAt a 4)
  | "invOutIn" => return .invOutIn (← natAt a 0) (← natAt a 1) (← natAt a 2) (← boolAt a 3)
  | "invInOut" => return .invInOut (← natAt a 0) (← natAt a 1) (← natAt a 2) (← boolAt a 3)
  | "symmRel" => return .symmRel (← natAt a 0) (← natAt a 1) (← natAt a 2)
  | "symmOutIn" => return .symmOutIn (← natAt a 0) (← natAt a 1)
  | "symmInOut" => return .symmInOut (← natAt a 0) (← natAt a 1)
  | "trans" => return .trans (← natAt a 0) (← natAt a 1) (← natAt a 2) (← natAt a 3)
  | "allVal" => return .allVal (← natAt a 0) (← natAt a 1) (← natAt a 2) (← natAt a 3) (← natAt a 4)
  | "hasLit" => return .hasLit (← natAt a 0) (← natAt a 1) (← natAt a 2) (← strAt a 3)
  | "defnCls" => return .defnCls (← natAt a 0) (← natAt a 1) (← natAt a 2) (← natAt a 3) (← strAt a 4)
  | "defnLit" => return .defnLit (← natAt a 0) (← natAt a 1) (← natAt a 2) (← natAt a 3) (← strAt a 4)
  | "defnRev" => return .defnRev (← natAt a 0) (← natAt a 1) (← natAt a 2) (← natAt a 3) (← strAt a 4)
  | "someValOut" => return .someValOut (← natAt a 0) (← natAt a 1) (← natAt a 2) (← natAt a 3)
  | "minCardOut" => return .minCardOut (← natAt a 0) (← natAt a 1) (← natAt a 2) (← natAt a 3)
  | "someValRev" => return .someValRev (← natAt a 0) (← natAt a 1) (← natAt a 2) (← natAt a 3) (← natAt a 4)
  | "hasValRev" => return .hasValRev (← natAt a 0) (← natAt a 1) (← natAt a 2) (← natAt a 3) (← natAt a 4)
  | "hasLitRev" => return .hasLitRev (← natAt a 0) (← natAt a 1) (← natAt a 2) (← strAt a 3)
  | "minCardRevZero" => return .minCardRevZero (← natAt a 0) (← natAt a 1) (← natAt a 2)
  | "minCardRevOne" => return .minCardRevOne (← natAt a 0) (← natAt a 1) (← natAt a 2)
  | "minCardRevSub" => return .minCardRevSub (← natAt a 0) (← natAt a 1) (← natAt a 2) (← natAt a 3) (← natAt a 4) (← natAt a 5) (← natAt a 6) (← chainAt a 7)
  | "minCardRevWitnesses" => return .minCardRevWitnesses (← natAt a 0) (← natAt a 1) (← natAt a 2) (← natAt a 3) (← natListAt a 4)
  | "maxCardRevSub" => return .maxCardRevSub (← natAt a 0) (← natAt a 1) (← natAt a 2) (← natAt a 3) (← natAt a 4) (← natAt a 5) (← natAt a 6) (← chainAt a 7)
  | "maxCardRevFunc" => return .maxCardRevFunc (← natAt a 0) (← natAt a 1) (← natAt a 2) (← natAt a 3) (← natAt a 4) (← chainAt a 5)
  | "funcEq" => return .funcEq (← natAt a 0) (← natAt a 1) (← natAt a 2) (← natAt a 3)
  | "maxCard1Eq" => return .maxCard1Eq (← natAt a 0) (← natAt a 1) (← natAt a 2) (← natAt a 3) (← natAt a 4) (← natAt a 5)
  | "keyEq" => return .keyEq (← natAt a 0) (← natAt a 1) (← natAt a 2) (← natAt a 3) (← natAt a 4)
  | "indEq" => return .indEq (← natAt a 0) (← natAt a 1) (← natAt a 2)
  | "eqSymm" => return .eqSymm (← natAt a 0) (← natAt a 1)
  | "eqSubstCls" => return .eqSubstCls (← natAt a 0) (← natAt a 1) (← natAt a 2)
  | "eqSubstNegCls" => return .eqSubstNegCls (← natAt a 0) (← natAt a 1) (← natAt a 2)
  | "eqSubstRelL" => return .eqSubstRelL (← natAt a 0) (← natAt a 1) (← natAt a 2) (← natAt a 3)
  | "eqSubstRelR" => return .eqSubstRelR (← natAt a 0) (← natAt a 1) (← natAt a 2) (← natAt a 3)
  | "eqSubstLit" => return .eqSubstLit (← natAt a 0) (← natAt a 1) (← natAt a 2) (← strAt a 3)
  | "eqSubstInd" => return .eqSubstInd (← natAt a 0) (← natAt a 1) (← natAt a 2)
  | "isA" => return .isA (← natAt a 0) (← natAt a 1) (← natAt a 2)
  | "notA" => return .notA (← natAt a 0) (← natAt a 1) (← natAt a 2)
  | "edge" => return .edge (← natAt a 0) (← natAt a 1) (← natAt a 2) (← natAt a 3) (← natAt a 4)
  | "attr" => return .attr (← natAt a 0) (← natAt a 1) (← natAt a 2) (← strAt a 3)
  | "oneOfRev" => return .oneOfRev (← natAt a 0) (← natAt a 1) (← natAt a 2) (← natListAt a 3)
  | "compNeg" => return .compNeg (← natAt a 0) (← natAt a 1) (← natAt a 2) (← boolAt a 3)
  | "compPos" => return .compPos (← natAt a 0) (← natAt a 1) (← natAt a 2) (← boolAt a 3)
  | "diffInd" => return .diffInd (← natAt a 0) (← natAt a 1) (← natAt a 2) (← natAt a 3)
  | "chain" => return .chain (← natAt a 0) (← natAt a 1) (← natAt a 2) (← natAt a 3) (← natAt a 4) (← natAt a 5)
  | other => throw s!"unknown proof step '{other}'"

def Proof.toJson : Proof → Json
  | .step st rest => node "step" [st.toJson, rest.toJson]
  | .someValIntro a p d u rest => node "someValIntro" [n a, n p, n d, n u, rest.toJson]
  | .minCardIntro a p n_ u rest => node "minCardIntro" [n a, n p, n n_, n u, rest.toJson]
  | .hasValIntro a p i u rest => node "hasValIntro" [n a, n p, n i, n u, rest.toJson]
  | .indIntro i rest => node "indIntro" [n i, rest.toJson]
  | .overlapIntro a b rest => node "overlapIntro" [n a, n b, rest.toJson]
  | .allValRevIntro a p d u sub rest => node "allValRevIntro" [n a, n p, n d, n u, sub.toJson, rest.toJson]
  | .neqIntro u v sub rest => node "neqIntro" [n u, n v, sub.toJson, rest.toJson]
  | .unionBranch a u bs branches => node "unionBranch" [n a, n u, ns bs, Json.arr (branches.map Proof.toJson).toArray]
  | .oneOfBranch a u is branches => node "oneOfBranch" [n a, n u, ns is, Json.arr (branches.map Proof.toJson).toArray]
  | .domAnyBranch p u as branches => node "domAnyBranch" [n p, n u, ns as, Json.arr (branches.map Proof.toJson).toArray]
  | .rngAnyBranch p v as branches => node "rngAnyBranch" [n p, n v, ns as, Json.arr (branches.map Proof.toJson).toArray]
  | .compBranch a b u pfA pfB => node "compBranch" [n a, n b, n u, pfA.toJson, pfB.toJson]
  | .clashNeg u a => node "clashNeg" [n u, n a]
  | .clashDisj a b u => node "clashDisj" [n a, n b, n u]
  | .clashComp a b u => node "clashComp" [n a, n b, n u]
  | .clashNeq u v => node "clashNeq" [n u, n v]
  | .clashNegRel p u v => node "clashNegRel" [n p, n u, n v]
  | .clashIrrefl p u => node "clashIrrefl" [n p, n u]
  | .clashDisjProp p q u v => node "clashDisjProp" [n p, n q, n u, n v]
  | .clashMaxCardZero a p u => node "clashMaxCardZero" [n a, n p, n u]
  | .clashCard a p n_ b_ q m u ch => node "clashCard" [n a, n p, n n_, n b_, n q, n m, n u, chainJson ch]
  | .clashCardFunc a p n_ q u ch => node "clashCardFunc" [n a, n p, n n_, n q, n u, chainJson ch]
  | .clashEnum p u s vals => node "clashEnum" [n p, n u, Json.str s, ss vals]
  | .clashUnit p q u1 u2 ch => node "clashUnit" [n p, n q, Json.str u1, Json.str u2, unitsJson ch]
  | .clashFuncLit p1 p2 q u s1 s2 ch1 ch2 =>
    node "clashFuncLit" [n p1, n p2, n q, n u, Json.str s1, Json.str s2, chainJson ch1, chainJson ch2]
  | .clashMaxCardLit a p1 p2 q m u s1 s2 ch1 ch2 =>
    node "clashMaxCardLit" [n a, n p1, n p2, n q, n m, n u, Json.str s1, Json.str s2, chainJson ch1, chainJson ch2]

mutual

partial def proofFromJson (j : Json) : Except String Proof := do
  let k ← kindOf j
  let a ← argsOf j
  match k with
  | "step" => return .step (← stepFromJson (← arg a 0)) (← proofFromJson (← arg a 1))
  | "someValIntro" => return .someValIntro (← natAt a 0) (← natAt a 1) (← natAt a 2) (← natAt a 3) (← proofFromJson (← arg a 4))
  | "minCardIntro" => return .minCardIntro (← natAt a 0) (← natAt a 1) (← natAt a 2) (← natAt a 3) (← proofFromJson (← arg a 4))
  | "hasValIntro" => return .hasValIntro (← natAt a 0) (← natAt a 1) (← natAt a 2) (← natAt a 3) (← proofFromJson (← arg a 4))
  | "indIntro" => return .indIntro (← natAt a 0) (← proofFromJson (← arg a 1))
  | "overlapIntro" => return .overlapIntro (← natAt a 0) (← natAt a 1) (← proofFromJson (← arg a 2))
  | "allValRevIntro" => return .allValRevIntro (← natAt a 0) (← natAt a 1) (← natAt a 2) (← natAt a 3) (← proofFromJson (← arg a 4)) (← proofFromJson (← arg a 5))
  | "neqIntro" => return .neqIntro (← natAt a 0) (← natAt a 1) (← proofFromJson (← arg a 2)) (← proofFromJson (← arg a 3))
  | "unionBranch" => return .unionBranch (← natAt a 0) (← natAt a 1) (← natListAt a 2) (← proofsAt a 3)
  | "oneOfBranch" => return .oneOfBranch (← natAt a 0) (← natAt a 1) (← natListAt a 2) (← proofsAt a 3)
  | "domAnyBranch" => return .domAnyBranch (← natAt a 0) (← natAt a 1) (← natListAt a 2) (← proofsAt a 3)
  | "rngAnyBranch" => return .rngAnyBranch (← natAt a 0) (← natAt a 1) (← natListAt a 2) (← proofsAt a 3)
  | "compBranch" => return .compBranch (← natAt a 0) (← natAt a 1) (← natAt a 2) (← proofFromJson (← arg a 3)) (← proofFromJson (← arg a 4))
  | "clashNeg" => return .clashNeg (← natAt a 0) (← natAt a 1)
  | "clashDisj" => return .clashDisj (← natAt a 0) (← natAt a 1) (← natAt a 2)
  | "clashComp" => return .clashComp (← natAt a 0) (← natAt a 1) (← natAt a 2)
  | "clashNeq" => return .clashNeq (← natAt a 0) (← natAt a 1)
  | "clashNegRel" => return .clashNegRel (← natAt a 0) (← natAt a 1) (← natAt a 2)
  | "clashIrrefl" => return .clashIrrefl (← natAt a 0) (← natAt a 1)
  | "clashDisjProp" => return .clashDisjProp (← natAt a 0) (← natAt a 1) (← natAt a 2) (← natAt a 3)
  | "clashMaxCardZero" => return .clashMaxCardZero (← natAt a 0) (← natAt a 1) (← natAt a 2)
  | "clashCard" => return .clashCard (← natAt a 0) (← natAt a 1) (← natAt a 2) (← natAt a 3) (← natAt a 4) (← natAt a 5) (← natAt a 6) (← chainAt a 7)
  | "clashCardFunc" => return .clashCardFunc (← natAt a 0) (← natAt a 1) (← natAt a 2) (← natAt a 3) (← natAt a 4) (← chainAt a 5)
  | "clashEnum" => return .clashEnum (← natAt a 0) (← natAt a 1) (← strAt a 2) (← strListAt a 3)
  | "clashUnit" => return .clashUnit (← natAt a 0) (← natAt a 1) (← strAt a 2) (← strAt a 3) (← unitsAt a 4)
  | "clashFuncLit" => return .clashFuncLit (← natAt a 0) (← natAt a 1) (← natAt a 2) (← natAt a 3) (← strAt a 4) (← strAt a 5) (← chainAt a 6) (← chainAt a 7)
  | "clashMaxCardLit" => return .clashMaxCardLit (← natAt a 0) (← natAt a 1) (← natAt a 2) (← natAt a 3) (← natAt a 4) (← natAt a 5) (← strAt a 6) (← strAt a 7) (← chainAt a 8) (← chainAt a 9)
  | other => throw s!"unknown proof node '{other}'"

partial def proofsFromJson (j : Json) : Except String (List Proof) :=
  match j with
  | .arr xs => xs.toList.mapM proofFromJson
  | _ => throw "proof list is not an array"

partial def proofsAt (a : Array Json) (i : Nat) : Except String (List Proof) :=
  match a[i]? with
  | some j => proofsFromJson j
  | none => throw s!"argument {i} is missing"

end

private def eltToJson : Elt → Json
  | .node k => node "node" [n k]
  | .val s => node "val" [Json.str s]

private def eltFromJson (j : Json) : Except String Elt := do
  let k ← kindOf j
  let a ← argsOf j
  match k with
  | "node" => return .node (← natAt a 0)
  | "val" => return .val (← strAt a 0)
  | other => throw s!"unknown element '{other}'"

private def pairNatElt (p : Nat × Elt) : Json :=
  Json.arr #[n p.1, eltToJson p.2]

private def tripleNatElt (p : Nat × Elt × Elt) : Json :=
  Json.arr #[n p.1, eltToJson p.2.1, eltToJson p.2.2]

private def pairNatStr (p : Nat × String) : Json :=
  Json.arr #[n p.1, Json.str p.2]

def FinModel.toJson (m : FinModel) : Json :=
  Json.mkObj [
    ("cls", Json.arr (m.cls.map pairNatElt).toArray),
    ("rel", Json.arr (m.rel.map tripleNatElt).toArray),
    ("inds", Json.arr (m.inds.map pairNatElt).toArray),
    ("units", Json.arr (m.units.map pairNatStr).toArray),
    ("cofin", ns m.cofin)]

private def readNatElt (j : Json) : Except String (Nat × Elt) :=
  match j with
  | .arr a => return (← natAt a 0, ← eltFromJson (← arg a 1))
  | _ => throw "class entry is not an array"

private def readTriple (j : Json) : Except String (Nat × Elt × Elt) :=
  match j with
  | .arr a => return (← natAt a 0, ← eltFromJson (← arg a 1), ← eltFromJson (← arg a 2))
  | _ => throw "relation entry is not an array"

private def readNatStr (j : Json) : Except String (Nat × String) :=
  match j with
  | .arr a => return (← natAt a 0, ← strAt a 1)
  | _ => throw "unit entry is not an array"

def finModelFromJson (j : Json) : Except String FinModel := do
  let clsJ ← match j.getObjVal? "cls" with | .ok v => pure v | .error e => throw e
  let relJ ← match j.getObjVal? "rel" with | .ok v => pure v | .error e => throw e
  let indJ ← match j.getObjVal? "inds" with | .ok v => pure v | .error e => throw e
  let unitJ ← match j.getObjVal? "units" with | .ok v => pure v | .error e => throw e
  let cofJ ← match j.getObjVal? "cofin" with | .ok v => pure v | .error e => throw e
  let cls ← match clsJ with | .arr xs => xs.toList.mapM readNatElt | _ => throw "cls is not an array"
  let rel ← match relJ with | .arr xs => xs.toList.mapM readTriple | _ => throw "rel is not an array"
  let inds ← match indJ with | .arr xs => xs.toList.mapM readNatElt | _ => throw "inds is not an array"
  let units ← match unitJ with | .arr xs => xs.toList.mapM readNatStr | _ => throw "units is not an array"
  let cofin ← match cofJ with
    | .arr xs => xs.toList.mapM fun x => natAt #[x] 0
    | _ => throw "cofin is not an array"
  return { cls := cls, rel := rel, inds := inds, units := units, cofin := cofin }

end MetaOntology
