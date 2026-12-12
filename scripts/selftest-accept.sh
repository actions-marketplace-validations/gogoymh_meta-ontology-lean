#!/bin/sh
# Shows that scripts/accept.sh trusts bench/results/ only for the source it was
# made from: a copy of the repository passes as it is, and fails once one Lean
# file changes without running the benchmarks again.
set -eu
cd "$(dirname "$0")/.."
T="$(mktemp -d "${TMPDIR:-/tmp}/meta-ontology-selftest.XXXXXX")"
trap 'rm -rf "$T"' EXIT
git -c core.quotepath=off ls-files --cached --others --exclude-standard | while IFS= read -r f; do [ -f "$f" ] && printf '%s\n' "$f"; done > "$T/.files"
tar -cf - -T "$T/.files" | tar -xf - -C "$T"
rm "$T/.files"
( cd "$T" && git init -q && git add -A )
if ! sh "$T/scripts/accept.sh" > "$T/same.txt" 2>&1; then
  echo "selftest: accept.sh fails on an unchanged copy"; head -3 "$T/same.txt"; exit 1
fi
echo "-- a change after the benchmarks ran" >> "$T/MetaOntology/Logic/Judge.lean"
if sh "$T/scripts/accept.sh" > "$T/changed.txt" 2>&1; then
  echo "selftest: accept.sh passes although MetaOntology/Logic/Judge.lean changed"; exit 1
fi
if ! grep -q '^evidence: STALE' "$T/changed.txt"; then
  echo "selftest: accept.sh failed without saying the evidence is stale"; head -3 "$T/changed.txt"; exit 1
fi
echo "selftest: accept.sh passes on an unchanged copy and reports stale evidence after a change to the judge"
