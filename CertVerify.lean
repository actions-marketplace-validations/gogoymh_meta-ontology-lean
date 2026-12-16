import MetaOntology.Engine.Certificate

/-!
# `cert-verify`: Independent Lean certificate verifier

Usage:
  cert-verify --cert <certificate.json> [--workspace <folder>]

Independently verifies a verification certificate produced by `meta-ontology`:
1. Recomputes the SHA-256 of the key-sorted compact body and rejects a mismatch.
2. Rejects a number that is not a non-negative integer, including decimals,
   negatives, and exponent spellings.
3. Rechecks every proved entry with `acceptCertEntry` (`cert_entry_sound`).
4. When `--workspace` is provided, rebuilds the certificate from that folder and
   names every ontology, mapping, scope field, assumption, rule, proof,
   fact conflict, or consistency witness that was added, removed, or changed.
   Without `--workspace` the source folder is not checked: the output field
   `source_checked` is false, and a forged body whose hash was recomputed is
   not rejected.

Exits 0 when valid, 1 when rejected, 2 on usage/IO error.
-/

open MetaOntology
open Lean (Json)

def certUsage : String :=
  "usage: cert-verify --cert <certificate.json> [--workspace <folder>]\n" ++
  "Without --workspace the source folder is not checked (source_checked: false).\n" ++
  "A forged certificate whose hash was recomputed is rejected only when --workspace is given.\n"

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
  let raw ← IO.FS.readFile cp
  let mut res ← verifyCertificate cert ws?
  match scanJsonNumberSpellings raw with
  | .error e =>
    res := { res with valid := false, errors := res.errors.push e }
  | .ok () => pure ()
  let out := Json.mkObj [
    ("valid", Json.bool res.valid),
    ("source_checked", Json.bool res.sourceChecked),
    ("checked_ontologies", Json.num res.checkedOntologies),
    ("checked_proofs", Json.num res.checkedProofs),
    ("errors", jsonStrs res.errors)]
  IO.println (out.pretty 100)
  return if res.valid then 0 else 1
