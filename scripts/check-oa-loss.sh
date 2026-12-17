#!/bin/sh
# Ontology Anything's loss_report, checked (MOL-122). Runs `meta-ontology oa-loss`
# on the committed run of Ontology Anything (bench/oa-loss/run: property_graph,
# Turtle, JSON-LD and the Neo4j OGS model of one IR, with each format's
# loss_report), Lean kernel on, and compares every verdict with
# bench/results/oa-loss.json. Then the lake test that puts faults into the
# outputs and the reports and expects each to be caught.
# Exits 0 only when the verdicts are the stored ones and the test passes.
#   sh scripts/check-oa-loss.sh            check
#   sh scripts/check-oa-loss.sh --write    store the verdicts in bench/results/oa-loss.json
# Seconds; no network, no Ontology Anything build (bench/oa_loss.py make and
# repro need one).
set -eu
cd "$(dirname "$0")/.."
export PATH="/opt/homebrew/bin:$HOME/.elan/bin:$PATH"
lake build meta-ontology tests >/dev/null
if [ "${1:-}" = "--write" ]; then
  python3 -I bench/oa_loss.py check --write
else
  python3 -I bench/oa_loss.py check
fi
OUT="$(mktemp "${TMPDIR:-/tmp}/meta-ontology-oa-loss.XXXXXX")"
trap 'rm -f "$OUT"' EXIT
.lake/build/bin/tests oa_loss_report_mismatch_caught > "$OUT" 2>&1 || { echo "check-oa-loss: the fault-injection test failed"; grep -E '^(PASS|FAIL)' "$OUT"; exit 1; }
grep '^PASS oa_loss_report_mismatch_caught' "$OUT" | sed 's/^PASS /check-oa-loss: /'
