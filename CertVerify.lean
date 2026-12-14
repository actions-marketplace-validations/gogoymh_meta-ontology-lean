import MetaOntology.Engine.Certificate

/-!
# `cert-verify`: Independent Lean certificate verifier

Usage:
  cert-verify --cert <certificate.json> [--workspace <folder>]

Independently verifies a verification certificate produced by `meta-ontology`:
1. Recomputes the canonical integrity hash and rejects any tampering.
2. When `--workspace` is provided, recomputes every ontology's version and
   canonical content hash and rejects any mismatch.
3. Re-runs Lean's sound judge (`MetaOntology.judge`) on every certified proved
   claim and rejects any invalid proof.

Exits 0 when valid, 1 when rejected, 2 on usage/IO error.
-/

open MetaOntology
open Lean (Json)

def certUsage : String :=
  "usage: cert-verify --cert <certificate.json> [--workspace <folder>]\n"

def main (args : List String) : IO UInt32 := do
  let mut certPath : Option String := none
  let mut wsPath : Option String := none
  let mut i := 0
  let arr := args.toArray
  while i < arr.size do
    let a := arr[i]!
    if a == "--cert" && i + 1 < arr.size then
      certPath := some arr[i + 1]!
      i := i + 2
    else if a == "--workspace" && i + 1 < arr.size then
      wsPath := some arr[i + 1]!
      i := i + 2
    else
      IO.eprint certUsage
      return 2
  let some cp := certPath | IO.eprint certUsage; return 2
  let cert ← match ← (readJsonFile cp).toBaseIO with
    | .ok (.ok j) => pure j
    | .ok (.error e) => IO.eprintln s!"cert-verify: invalid JSON in {cp}: {e}"; return 2
    | .error e => IO.eprintln s!"cert-verify: cannot read {cp}: {e}"; return 2
  let ws? ← match wsPath with
    | some wp =>
      match ← (loadWorkspace wp).toBaseIO with
      | .ok ws => pure (some ws)
      | .error e => IO.eprintln s!"cert-verify: cannot load workspace {wp}: {e}"; return 2
    | none => pure none
  let res := verifyCertificate cert ws?
  let out := Json.mkObj [
    ("valid", Json.bool res.valid),
    ("checked_ontologies", Json.num res.checkedOntologies),
    ("checked_proofs", Json.num res.checkedProofs),
    ("errors", jsonStrs res.errors)]
  IO.println (out.pretty 100)
  return if res.valid then 0 else 1
