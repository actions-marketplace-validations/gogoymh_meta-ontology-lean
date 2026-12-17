#!/bin/sh
# "ohi converts, Lean checks the conversion." Runs `meta-ontology conversion`
# on the committed PROV-O fixture (bench/ohi/fixtures/prov-o: the W3C original
# and ohi's Neo4j OGS and LinkML conversions of it) against ohi's own warnings
# (bench/ohi/warnings/prov-o.md), with the Lean kernel, and exits 0 only when
#   - every count equals bench/results/ohi.json (what the README reports),
#   - both conversions lose rules and the OGS one loses some ohi did not warn about,
#   - the kernel checked proofs and countermodels and the axiom audit refused none,
#   - README.md has the ohi row citing bench/results/ohi.json.
# A few seconds; no network.
set -eu
cd "$(dirname "$0")/.."
export PATH="/opt/homebrew/bin:$HOME/.elan/bin:$PATH"
lake build meta-ontology >/dev/null
OUT="$(mktemp -d "${TMPDIR:-/tmp}/meta-ontology-ohi.XXXXXX")"
trap 'rm -rf "$OUT"' EXIT
F=bench/ohi/fixtures/prov-o
for fmt in neo4j linkml; do
  set +e
  .lake/build/bin/meta-ontology conversion $F/prov-o.ttl $F/prov-o.$fmt.yaml \
    --warnings bench/ohi/warnings/prov-o.md --out "$OUT/$fmt-proofs" -o "$OUT/$fmt.json" 2>"$OUT/$fmt.log"
  code=$?
  set -e
  # 1 only means something was lost or added; 2 is an input error
  if [ "$code" -gt 1 ]; then echo "check-ohi: conversion of $fmt failed ($code)"; tail -5 "$OUT/$fmt.log"; exit 1; fi
done
[ -f bench/results/ohi.json ] || { echo "check-ohi: bench/results/ohi.json is missing"; exit 1; }
grep -q 'bench/results/ohi.json' README.md || { echo "check-ohi: README.md does not cite bench/results/ohi.json"; exit 1; }
python3 -I - "$OUT" <<'PY'
import json, sys
out = sys.argv[1]
rec = json.load(open("bench/results/ohi.json"))["summary"]
keys = ("original_rules", "preserved", "lost", "original_undecided", "converted_rules", "added",
        "lost_warned", "lost_not_warned", "lost_by_kind", "lost_not_warned_by_kind")
for fmt, name in (("neo4j", "neo4j_ogs"), ("linkml", "linkml")):
    d = json.load(open(f"{out}/{fmt}.json"))
    for k in keys:
        assert d[k] == rec[name][k], f"{name}: {k} is {d[k]}, bench/results/ohi.json says {rec[name][k]}"
    k = d["kernel"]
    assert k["proofs"] > 0 and k["countermodels"] > 0 and k["axiom_audit_refused"] == 0, f"{name}: kernel {k}"
    assert d["lost"] > 0, f"{name}: nothing lost"
    kernel_rows = [r for r in d["rows"] if r["level"] == "kernel proof"]
    assert all(r.get("theorem") for r in kernel_rows), f"{name}: a kernel row without its theorem"
    print(f"check-ohi: {name}: {d['preserved']} of {d['original_rules']} PROV-O rules preserved, {d['lost']} lost "
          f"({d['lost_not_warned']} not warned by ohi), {d['added']} added; kernel: {k['proofs']} proofs, "
          f"{k['countermodels']} countermodels, axiom audit refused {k['axiom_audit_refused']}")
ogs = json.load(open(f"{out}/neo4j.json"))
assert ogs["lost_not_warned"] > 0, "the OGS conversion has no unwarned loss"
PY
echo "check-ohi: PROV-O results equal bench/results/ohi.json"
