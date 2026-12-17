#!/bin/sh
# Full check against `check --baseline <dir> --incremental` (MOL-124), in a few
# minutes. Writes bench/results/incremental.json, one row per case: the full and
# the incremental run's instructions retired (with the lake and lean processes
# of the kernel stage) and wall seconds, their ratio, whether the two reports are
# the same bytes once impact.incremental_ms is set equal, and what was reused or
# computed again. Then measures the 10x goals of bench/results/expansion.json
# again (bench/expansion_bench.py, which scripts/bench.sh has no time left for).
#
# The 7-ontology Conference joint case takes about 18 minutes under load and is
# kept from its last run; `--joint` measures it again. Its baseline chain never
# settles (each run keeps 88 to 145 other verdicts than the run before), so a
# comment-only edit there still has new inputs and is not counted as rule-free.
#
# Without --record the two result files are put back as committed after the
# fresh numbers are checked, so a check run leaves the working tree clean;
# --record (implied by --joint) keeps the new measurements.
set -eu
cd "$(dirname "$0")/.."
export PATH="/opt/homebrew/bin:$HOME/.elan/bin:$PATH"
lake build meta-ontology >/dev/null
echo "check-incremental: source $(sh scripts/source-hash.sh)"
R=bench/results
keep=""
case "${1:-}" in --record|--joint) ;; *)
  keep=$(mktemp -d "${TMPDIR:-/tmp}/check-incremental.XXXXXX")
  cp "$R/incremental.json" "$R/expansion.json" "$keep/"
  trap 'cp "$keep/incremental.json" "$keep/expansion.json" "$R/"; rm -rf "$keep"; echo "check-incremental: kept the committed $R/incremental.json and expansion.json (--record keeps the new ones)"' EXIT
esac
if [ "${1:-}" = "--joint" ]; then
  python3 -I bench/incremental_bench.py "$PWD" --joint
else
  python3 -I bench/incremental_bench.py "$PWD"
fi
python3 -I bench/expansion_bench.py >/dev/null
python3 -I - <<'PY'
import json
c = json.load(open("bench/results/incremental.json"))["cases"]
g = json.load(open("bench/results/expansion.json"))["ten_x_goals"]["incremental_check_time_reduction_90pct"]
bad = [x["name"] for x in c if not x["reports_identical"]]
slow = [x["name"] for x in c if x.get("rule_free") and x["instructions_ratio"] > 0.10]
for x in c:
    print(f"check-incremental: {x['name']}: {x['instructions_ratio']:.3f} of the full check's instructions, "
          f"reports identical: {x['reports_identical']}, reused {x['reused']}"
          + ("" if x.get("prior_settled", True) else " (the baseline chain has not settled, so the run's inputs changed)"))
print(f"check-incremental: expansion 12-ontology edit of o0: {g['reduction_pct']}% fewer instructions "
      f"(target 90%, met: {g['meets_target']})")
if bad:
    raise SystemExit(f"check-incremental: reports differ: {bad}")
if slow:
    raise SystemExit(f"check-incremental: rule-free edits above 0.10 of the full check's instructions: {slow}")
print("check-incremental: passed")
PY
