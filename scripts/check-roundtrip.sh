#!/bin/sh
# Round trip of our own exports (MOL-121). For each workspace below, runs every
# `meta-ontology export --to ...` target, reads the export back with our own
# readers and compares the rules with the original's (`meta-ontology roundtrip`):
#   - ontology-anything: every original rule of a kind the schema carries comes
#     back (judged over names), nothing comes back that the original does not
#     say, and every loss is listed by the export itself (`not_exported`);
#   - auto-ontology-mcp: the term relations are exactly the proved mappings.
# Then the lake tests that put faults into an export (a dropped constraint, a
# changed range, a dropped term relation) and expect the round trip to fail.
# Exits 0 only when no export loses a rule silently or adds one.
#   sh scripts/check-roundtrip.sh            check
#   sh scripts/check-roundtrip.sh --write    also write bench/results/roundtrip.json
# Seconds; no network.
set -eu
cd "$(dirname "$0")/.."
export PATH="/opt/homebrew/bin:$HOME/.elan/bin:$PATH"
lake build meta-ontology tests >/dev/null
T="$(pwd)/.lake/build/bin/meta-ontology"
OUT="$(mktemp -d "${TMPDIR:-/tmp}/meta-ontology-roundtrip.XXXXXX")"
trap 'rm -rf "$OUT"' EXIT
n=0
for ws in demo bench/patches/workspace bench/semdiff/workspace; do
  n=$((n + 1))
  set +e
  "$T" roundtrip "$ws" -o "$OUT/$n.json" 2>"$OUT/$n.log"
  code=$?
  set -e
  printf '%s\n' "$ws" > "$OUT/$n.name"
  [ "$code" = 0 ] || { echo "check-roundtrip: $ws: an export loses or adds a rule (exit $code)"; grep 'roundtrip' "$OUT/$n.log"; exit 1; }
done
.lake/build/bin/tests export_roundtrip_no_silent_loss > "$OUT/tests.txt" 2>&1 || { echo "check-roundtrip: the fault-injection test failed"; grep -E '^(PASS|FAIL)' "$OUT/tests.txt"; exit 1; }
grep -q '^PASS export_roundtrip_no_silent_loss' "$OUT/tests.txt" || { echo "check-roundtrip: the fault-injection test did not pass"; exit 1; }
WRITE=0; [ "${1:-}" = "--write" ] && WRITE=1
python3 -I - "$OUT" "$n" "$WRITE" <<'PY'
import json, sys
out, n, write = sys.argv[1], int(sys.argv[2]), sys.argv[3] == "1"
rows = []
for i in range(1, n + 1):
    d = json.load(open(f"{out}/{i}.json"))
    ws = open(f"{out}/{i}.name").read().strip()
    assert d["ok"], (ws, d)
    for t in d["targets"]:
        assert t["ok"] and not t["lost_silently"] and not t["added"], (ws, t["target"], t["lost_silently"], t["added"])
        rows.append({"workspace": ws, "target": t["target"], "compared": t["compared"], "carried": t["carried"],
                     "lost_as_listed": t["lost_declared"], "lost_silently": len(t["lost_silently"]),
                     "added": len(t["added"]), "undecided": t["undecided"], "not_carried": t["not_carried"]})
res = {"made_by": "scripts/check-roundtrip.sh", "all_ok": True,
       "fault_injection": "lake test export_roundtrip_no_silent_loss: a dropped constraint, a changed range, a dropped single-parent subclass_of and a dropped term relation each fail",
       "rows": rows}
if write:
    json.dump(res, open("bench/results/roundtrip.json", "w"), indent=1)
    open("bench/results/roundtrip.json", "a").write("\n")
for r in rows:
    print(f"check-roundtrip: {r['workspace']} -> {r['target']}: {r['carried']} of {r['compared']} rules back, "
          f"{r['lost_as_listed']} lost as listed, 0 silently, 0 added")
print("check-roundtrip: 4 injected faults caught by export_roundtrip_no_silent_loss")
PY
