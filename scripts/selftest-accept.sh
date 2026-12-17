#!/bin/sh
# Shows that scripts/accept.sh trusts bench/results/ only for the source it was
# made from: a copy of the repository passes as it is and after an edit of
# README prose, fails when the README badge counts other theorems than the
# source, and fails once one Lean file changes without running the benchmarks
# again. A theorem added to the library fails scripts/readme_counts.py --check
# until scripts/readme_counts.py moves the badge one up.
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
# prose in the README is read by no test: changing it keeps the evidence current
printf '\nA sentence added after the benchmarks ran.\n' >> "$T/README.md"
if ! sh "$T/scripts/accept.sh" > "$W/prose.txt" 2>&1; then
  echo "selftest: accept.sh fails after a change to README prose only"; head -3 "$W/prose.txt"; exit 1
fi
# a theorem count in the README that differs from the source fails, and says so
cp "$T/README.md" "$W/README.md"
sed 's/Kernel_Proofs-[0-9]*_Theorems/Kernel_Proofs-8_Theorems/' "$W/README.md" > "$T/README.md"
if sh "$T/scripts/accept.sh" > "$W/badge.txt" 2>&1; then
  echo "selftest: accept.sh passes although the README badge counts 8 theorems"; exit 1
fi
if ! grep -q '^readme: STALE' "$W/badge.txt"; then
  echo "selftest: accept.sh failed without saying the README counts are stale"; head -3 "$W/badge.txt"; exit 1
fi
cp "$W/README.md" "$T/README.md"
echo "-- a change after the benchmarks ran" >> "$T/MetaOntology/Logic/Judge.lean"
if sh "$T/scripts/accept.sh" > "$W/changed.txt" 2>&1; then
  echo "selftest: accept.sh passes although MetaOntology/Logic/Judge.lean changed"; exit 1
fi
if ! grep -q '^evidence: STALE' "$W/changed.txt"; then
  echo "selftest: accept.sh failed without saying the evidence is stale"; head -3 "$W/changed.txt"; exit 1
fi
# a new theorem in the library: the README check fails until readme_counts.py rewrites the counts
n0=$(sed -n 's/.*Kernel_Proofs-\([0-9]*\)_Theorems.*/\1/p' "$T/README.md")
printf '\ntheorem selftest_extra : True := trivial\n' >> "$T/MetaOntology/Theorems.lean"
if python3 -I "$T/scripts/readme_counts.py" --check > "$W/count.txt" 2>&1; then
  echo "selftest: readme_counts.py --check passes although the library has one more theorem"; exit 1
fi
python3 -I "$T/scripts/readme_counts.py" > "$W/count.txt" 2>&1 || { echo "selftest: readme_counts.py could not rewrite the counts"; cat "$W/count.txt"; exit 1; }
n1=$(sed -n 's/.*Kernel_Proofs-\([0-9]*\)_Theorems.*/\1/p' "$T/README.md")
if [ "$n1" != "$((n0 + 1))" ] || ! python3 -I "$T/scripts/readme_counts.py" --check >/dev/null 2>&1; then
  echo "selftest: the badge went from $n0 to $n1 theorems after one was added"; exit 1
fi
echo "selftest: accept.sh passes on an unchanged copy and after a README prose edit, reports a stale README theorem count, reports stale evidence after a change to the judge, and moves the badge from $n0 to $n1 theorems when one is added"
