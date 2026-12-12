#!/bin/sh
# Shows that scripts/accept.sh trusts bench/results/ only for the source it was
# made from: a copy of the repository passes as it is, and fails once one Lean
# file changes without running the benchmarks again.
set -eu
cd "$(dirname "$0")/.."
W="$(mktemp -d "${TMPDIR:-/tmp}/meta-ontology-selftest.XXXXXX")"
trap 'rm -rf "$W"' EXIT
# the copy in $W/repo, what accept.sh prints next to it (a file inside the copy would be hashed)
T="$W/repo"
mkdir "$T"
git -c core.quotepath=off ls-files --cached --others --exclude-standard | while IFS= read -r f; do [ -f "$f" ] && printf '%s\n' "$f"; done > "$W/files"
tar -cf - -T "$W/files" | tar -xf - -C "$T"
( cd "$T" && git init -q && git add -A )
if ! sh "$T/scripts/accept.sh" > "$W/same.txt" 2>&1; then
  echo "selftest: accept.sh fails on an unchanged copy"; head -3 "$W/same.txt"; exit 1
fi
echo "-- a change after the benchmarks ran" >> "$T/MetaOntology/Logic/Judge.lean"
if sh "$T/scripts/accept.sh" > "$W/changed.txt" 2>&1; then
  echo "selftest: accept.sh passes although MetaOntology/Logic/Judge.lean changed"; exit 1
fi
if ! grep -q '^evidence: STALE' "$W/changed.txt"; then
  echo "selftest: accept.sh failed without saying the evidence is stale"; head -3 "$W/changed.txt"; exit 1
fi
echo "selftest: accept.sh passes on an unchanged copy and reports stale evidence after a change to the judge"
