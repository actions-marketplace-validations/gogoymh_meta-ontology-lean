#!/bin/sh
# Mutation test: every fault in bench/mutants.json must make `lake build` or
# `lake test` fail. Writes bench/results/mutation.json; exits 0 only when all
# faults are caught. Runs on a copy, so the working tree is never changed.
set -eu
cd "$(dirname "$0")/.."
export PATH="/opt/homebrew/bin:$HOME/.elan/bin:$PATH"
lake build MetaOntology meta-ontology tests >/dev/null
python3 -I bench/mutate.py "$(pwd)"
