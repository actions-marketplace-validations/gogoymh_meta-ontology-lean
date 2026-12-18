#!/bin/sh
# Fails on any `sorry`, any declared `axiom`, any `native_decide`, or any axiom
# other than propext, Classical.choice and Quot.sound behind the theorems
# of requirement 2, including cert_entry_sound, chain_sound and
# fresh_class_conservative, and behind the closed-world check of requirement 1
# (cw_check_sound, cw_check_complete), of its paths (values_path_reach) and of
# its kernel proofs (cw_exact, cw_conforms_of_eq_nil, cw_breaks_of_eq_cons,
# cw_located), and behind the reuse of results by --incremental (Memo.split_perm,
# Memo.split_mem, Memo.split_disjoint, Memo.lookup_eq, Memo.insert_sound), and behind
# the rule that keeps AI-typed cases from grounding a 'match' (MatchRule.*), and behind
# the minimal rule sets of report items (minimal_of_witnesses), and behind the
# property rules a mapping can add (prop_proved_sound, prop_refuted_sound: domain,
# range, subproperty, disjoint properties, functionality both ways, symmetry,
# transitivity, irreflexivity, and a property that can have no pair). Generated kernel proofs of the demo and of the closed-world
# fixture are audited the same way.
set -eu
cd "$(dirname "$0")/.."
export PATH="/opt/homebrew/bin:$HOME/.elan/bin:$PATH"
fail=0
# the library, the command, the tests and the bench tool; experiments/ holds
# read-only probes, one of which declares axioms on purpose to show the danger
FILES="$(git ls-files --cached --others --exclude-standard '*.lean' | grep -v '^experiments/')"
# comments and doc strings may mention the words; code may not
strip() { sed -e 's/--.*$//' "$1" | awk 'BEGIN{c=0} { line=$0; out=""; while (length(line) > 0) { if (c) { i=index(line, "-/"); if (i==0) { line="" } else { line=substr(line, i+2); c=0 } } else { i=index(line, "/-"); if (i==0) { out=out line; line="" } else { out=out substr(line, 1, i-1); line=substr(line, i+2); c=1 } } } print out }'; }
n_sorry=0; n_axiom=0; n_native=0
for f in $FILES; do
  s="$(strip "$f")"
  a=$(printf '%s\n' "$s" | grep -cw 'sorry' || true)
  b=$(printf '%s\n' "$s" | grep -cE '^[[:space:]]*(private[[:space:]]+|protected[[:space:]]+)?axiom[[:space:]]' || true)
  c=$(printf '%s\n' "$s" | grep -c 'native_decide' || true)
  [ "$a" -gt 0 ] && echo "audit: sorry in $f"
  [ "$b" -gt 0 ] && echo "audit: axiom declared in $f"
  [ "$c" -gt 0 ] && echo "audit: native_decide in $f"
  n_sorry=$((n_sorry + a)); n_axiom=$((n_axiom + b)); n_native=$((n_native + c))
done
echo "audit: $(echo "$FILES" | wc -l | tr -d ' ') Lean files: sorry $n_sorry, declared axioms $n_axiom, native_decide $n_native"
[ "$n_sorry" -eq 0 ] && [ "$n_axiom" -eq 0 ] && [ "$n_native" -eq 0 ] || fail=1
TMP="$(mktemp -d "${TMPDIR:-/tmp}/meta-ontology-audit.XXXXXX")"
trap 'rm -rf "$TMP"' EXIT
{
  echo "import MetaOntology"
  echo "open MetaOntology"
  for t in proved_sound checkProof_sound refuted_sound core_decided preserve_comp verified_symmetry no_way_back question_transfer observed_answers_exact witness_consistent cert_entry_sound chain_sound fresh_class_conservative CW.cw_check_sound CW.cw_check_complete CW.cw_exact CW.cw_conforms_of_eq_nil CW.cw_breaks_of_eq_cons CW.cw_located CW.values_path_reach Memo.split_perm Memo.split_mem Memo.split_disjoint Memo.lookup_eq Memo.insert_sound MatchRule.check_none_iff MatchRule.check_swap MatchRule.check_not_ai MatchRule.check_vouched MatchRule.sameReason_match MatchRule.sameReason_swap minimal_of_witnesses prop_proved_sound prop_refuted_sound; do
    echo "#print axioms $t"
  done
} > "$TMP/Axioms.lean"
lake env lean "$TMP/Axioms.lean" > "$TMP/axioms.txt" 2>&1 || { cat "$TMP/axioms.txt"; exit 1; }
n=$(grep -c -e "depends on axioms" -e "does not depend on any axioms" "$TMP/axioms.txt" || true)
bad=$(sed -n 's/.*depends on axioms: \[\(.*\)\]/\1/p' "$TMP/axioms.txt" | tr ',' '\n' | tr -d ' ' | grep -v -x -e propext -e Classical.choice -e Quot.sound | sort -u || true)
if [ "$n" -ne 34 ]; then
  echo "audit: expected 34 theorems with axioms, found $n"; cat "$TMP/axioms.txt"; fail=1
fi
if [ -n "$bad" ]; then echo "audit: non-standard axioms: $bad"; fail=1; fi
echo "audit: #print axioms of the 34 theorems: $(sed -n 's/.*depends on axioms: \[\(.*\)\]/\1/p' "$TMP/axioms.txt" | tr ',' '\n' | tr -d ' ' | sort -u | tr '\n' ' ')"
# generated kernel proofs of the demo and of the closed-world fixture
lake build meta-ontology >/dev/null
for case in demo Tests/data/closed-world; do
  tag=$(basename "$case")
  .lake/build/bin/meta-ontology check "$case" --out "$TMP/$tag" --lang en >/dev/null 2>&1 || true
  p="$TMP/$tag/proofs/Proofs.lean"
  if [ ! -f "$p" ]; then echo "audit: no generated proofs for $case"; fail=1; continue; fi
  if grep -qw sorry "$p" || grep -q native_decide "$p" || grep -qE '^[[:space:]]*axiom[[:space:]]' "$p"; then
    echo "audit: generated proofs of $case use sorry, native_decide or axiom"; fail=1
  fi
  names=$(sed -n 's/^theorem \([^ ]*\) .*/\1/p' "$p")
  { cat "$p"; for x in $names; do echo "#print axioms $x"; done; } > "$TMP/GenAxioms.lean"
  lake env lean "$TMP/GenAxioms.lean" > "$TMP/gen.txt" 2>&1 || { cat "$TMP/gen.txt"; exit 1; }
  gbad=$(sed -n 's/.*depends on axioms: \[\(.*\)\]/\1/p' "$TMP/gen.txt" | tr ',' '\n' | tr -d ' ' | grep -v -x -e propext -e Classical.choice -e Quot.sound | sort -u || true)
  if [ -n "$gbad" ]; then echo "audit: generated proofs of $case use non-standard axioms: $gbad"; fail=1; fi
  if [ "$case" = demo ]; then
    echo "audit: $(echo "$names" | grep -c . || true) generated kernel proofs of the demo checked"
  else
    echo "audit: $(echo "$names" | grep -c . || true) generated kernel proofs of $case checked ($(echo "$names" | grep -c '^cw_' || true) closed world)"
  fi
done
[ "$fail" -eq 0 ] && echo "audit: passed"
exit "$fail"
