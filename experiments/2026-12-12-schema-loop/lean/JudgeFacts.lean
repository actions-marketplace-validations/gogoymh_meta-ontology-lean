import MetaOntology
open MetaOntology
open Lean (Json toJson)

/-!
Reads schema rules and, per case, a few facts. For each case it asks the verified
judge whether the schema rules and the facts together have no model, and returns
every minimal rule set it finds (one per broken relation rule).
Input: {"schema": [rule], "cases": [{"id": .., "facts": [rule]}]}
A rule is {"k": "dom", "a": [ids], "s": [strings]}.
-/

def natArr (j : Json) (k : String) : Array Nat :=
  match j.getObjValD k with
  | .arr xs => xs.filterMap fun x => (x.getNat?).toOption
  | _ => #[]

def strArr (j : Json) (k : String) : Array String :=
  match j.getObjValD k with
  | .arr xs => xs.filterMap fun x => (x.getStr?).toOption
  | _ => #[]

def ruleOf (j : Json) : Option Rule :=
  let a := natArr j "a"
  let s := strArr j "s"
  match (j.getObjValD "k").getStr?.toOption with
  | some "sub" => some (.sub a[0]! a[1]!)
  | some "disj" => some (.disj a[0]! a[1]!)
  | some "dom" => some (.dom a[0]! a[1]!)
  | some "rng" => some (.rng a[0]! a[1]!)
  | some "isA" => some (.isA a[0]! a[1]!)
  | some "edge" => some (.edge a[0]! a[1]! a[2]!)
  | some "attr" => some (.attr a[0]! a[1]! s[0]!)
  | some "enum" => some (.enum a[0]! s.toList)
  | _ => none

/-- Take rules out one at a time while the judge still proves the claim. -/
def minimize (rules : Array Rule) (c : Claim) : Array Nat := Id.run do
  let mut keep : Array Nat := Array.range rules.size
  for i in [0:rules.size] do
    let cand := keep.filter (· != i)
    if (judge (cand.toList.map (rules[·]!)) c).isProved then keep := cand
  return keep

def main (args : List String) : IO UInt32 := do
  let txt ← IO.FS.readFile args.head!
  let j ← IO.ofExcept (Json.parse txt)
  let schema := (match j.getObjValD "schema" with | .arr xs => xs | _ => #[]).filterMap ruleOf
  let cases := match j.getObjValD "cases" with | .arr xs => xs | _ => #[]
  let mut out : Array Json := #[]
  for cs in cases do
    let facts := (match cs.getObjValD "facts" with | .arr xs => xs | _ => #[]).filterMap ruleOf
    let mut blocked : Array Nat := #[]
    let mut sets : Array Json := #[]
    for _ in [0:4] do
      let sIdx := (Array.range schema.size).filter (!blocked.contains ·)
      let rules := sIdx.map (schema[·]!) ++ facts
      if !(judge rules.toList .incons).isProved then break
      let keep := minimize rules .incons
      let sch := (keep.filter (· < sIdx.size)).map (sIdx[·]!)
      let fct := (keep.filter (· ≥ sIdx.size)).map (· - sIdx.size)
      sets := sets.push (Json.mkObj [("schema", toJson sch), ("facts", toJson fct)])
      let blk := sch.filter fun i => match schema[i]! with
        | .dom .. | .rng .. | .enum .. => true
        | _ => false
      if blk.isEmpty then break
      blocked := blocked ++ blk
    out := out.push (Json.mkObj [("id", cs.getObjValD "id"), ("sets", Json.arr sets)])
  IO.println (Json.arr out).compress
  return 0
