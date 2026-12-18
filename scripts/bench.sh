#!/bin/sh
# Runs every measurement and writes bench/results/ (committed):
#   audit.txt       output of scripts/audit.sh
#   lake-test.txt   output of `lake test`
#   oaei.json       OAEI Conference, 21 pairs: stored AI proposals against ra1
#   ra1.json        ra1 check table; empty classes and new rules against HermiT
#   random.json     1,000 random core-rule ontologies against HermiT
#   crossq.json     questions moved along kept mappings
#   fresh.json      a fresh Ontology Anything pair
#   realdata.json   the 21 pairs with real ESWC 2023 cases typed without the reference
#                   (bench/realdata): matches scored by ra1, every wrong match with its
#                   cause, the candidate match rules of bench/realdata/match-rules.md
#                   scored in rules_tried, proposals the data contradicts, cross questions (goal 60 s
#                   alone, not reached: about 1,300 CPU seconds, 79 s at best here)
#   fresh-clone.json  a fresh clone gives the demo's expected report
#   wild.json       21 public ontologies read as published (Turtle, RDF/XML) against
#                   rdflib's N-Triples of them, and their hierarchy against HermiT
#   scale.json      the Cell Ontology (CL, 5,701 terms) checked alone: time, peak
#                   memory, hierarchy against HermiT; engine output against
#                   bench/scale-baseline.json on CL and the 21 public ontologies
#   anatomy.json    OAEI Anatomy (mouse 2,737 and human 3,298 classes named by numbers),
#                   joined through labels and related synonyms with no person and no
#                   proposals: 'same' kept against the expert reference, exact-label
#                   baselines, the strict safety bound, why no mapping is a match,
#                   time, peak memory, and the merge with the kept mappings against HermiT;
#                   run late, alone, so its time is the check's own
#   joint.json      the 7 Conference ontologies and all 281 stored AI proposals in one
#                   workspace: check time (limit 60 s), peak memory, rounds, statuses,
#                   'same' against the union of the 21 pairs' ra1 correspondences next
#                   to the pairwise values, HermiT on the merge with the mappings kept,
#                   and the verdicts against bench/joint-baseline.json; run last, alone
#   minimality.json every report item of the demo, the 21 Conference pairs and their ra1
#                   merges: a countermodel per rule (minimal_of_witnesses), rules dropped
#                   from the old minimal sets, sets that still prove the claim with a rule
#                   removed; run alone at the end (limit 60 s)
#   propnew.json    new rules about a property (domain, range, subproperty, at most one
#                   value) and properties that can have no pair, on the 21 Conference
#                   pairs merged with every ra1 '=' correspondence, against HermiT, before
#                   general rules stand for the ones they give; the same correspondences
#                   as AI proposals leave none after selection; run alone (limit 60 s)
#   expansion-random.json  random ontologies with complements, no-value and all-value
#                   definitions, inverse, symmetric, functional and transitive
#                   properties against HermiT, on the main seed, a holdout seed and
#                   two unseen seeds; every finding confirmed in Lean the way the
#                   report confirms it
#   owl2dl.json     OWL 2 DL axioms and reverse definitions against HermiT + kernel proofs
#   formats.json    equivalence across Turtle, RDF/XML, OWL/XML, Functional, Manchester,
#                   SQL DDL, JSON Schema and SHACL shapes
#   shacl.json      the W3C SHACL Core tests: the closed-world check against each
#                   test's expected sh:conforms and focus nodes
#   autonomy.json   AI decisions/ guardrails, layers/ authority tracking, and shadow
#                   schema_review reversed-direction detection and F1 gain
#   mutation.json   faults put into the judge and the engine, and what caught them
#   roundtrip.json  every export target read back and compared with the original
#                   (scripts/check-roundtrip.sh)
#   oa-loss.json    Ontology Anything's loss_report of one run, claim by claim, against
#                   what our readers find in each output (scripts/check-oa-loss.sh)
#   expressivity.json  format x construct: expressed, partly or lost, measured by
#                   writing each construct and reading it back, and by the
#                   converter losses over the ohi corpora (bench/expressivity.py)
#   timings.json    demo, lake test and this script
#   source.json     the hash of the source all of the above was made from
# Needs: curl, python3 (3.9+), a Java runtime for HermiT (JAVA or java on PATH).
# The reference reasoner runs only here and is never shipped.
set -eu
cd "$(dirname "$0")/.."
ROOT="$(pwd)"
export PATH="/opt/homebrew/bin:$HOME/.elan/bin:$PATH"
T0=$(date +%s)
JAVA="${JAVA:-}"
if [ -z "$JAVA" ]; then
  if [ -x /opt/homebrew/opt/openjdk@21/bin/java ]; then JAVA=/opt/homebrew/opt/openjdk@21/bin/java; else JAVA="$(command -v java)"; fi
fi
sh bench/fetch.sh >/dev/null
if [ ! -x bench/.venv/bin/python ]; then
  python3 -m venv bench/.venv
  bench/.venv/bin/python -m pip install -q -r bench/requirements.txt
fi
[ -s bench/data/oaei/nt/cmt.nt ] || bench/.venv/bin/python -I bench/prepare.py "$ROOT/bench/data" >/dev/null
mkdir -p bench/results
# record fresh timings: single steps run outside this script keep the stored ones
export BENCH_REFRESH_TIMES=1
SRC=$(sh scripts/source-hash.sh)
lake build meta-ontology bench-tool tests >/dev/null
echo "bench: measurements (background)"
BENCH_WORKERS="${BENCH_WORKERS:-10}" bench/.venv/bin/python -I bench/run.py "$ROOT" "$ROOT/bench/data" "$JAVA" &
RUN_PID=$!
# stop the measurements and the checks they started (a bare kill left them running)
stop_run() { pkill -TERM -P "$RUN_PID" 2>/dev/null || true; kill "$RUN_PID" 2>/dev/null || true; }
echo "bench: audit"
sh scripts/audit.sh > bench/results/audit.txt 2>&1 || { stop_run; cat bench/results/audit.txt; exit 1; }
echo "bench: lake test"
t=$(date +%s)
lake test > bench/results/lake-test.txt 2>&1 || { stop_run; cat bench/results/lake-test.txt; exit 1; }
TEST_S=$(( $(date +%s) - t ))
echo "bench: demo & fresh clone"
CL="$(mktemp -d "${TMPDIR:-/tmp}/meta-ontology-clone.XXXXXX")"
trap 'rm -rf "$CL"' EXIT
(
  t_cl=$(date +%s)
  git clone -q --no-hardlinks "$ROOT" "$CL/repo"
  # the clone holds the last commit; compare against that commit's expected report
  ( cd "$CL/repo" && lake build >/dev/null 2>&1 && set +e && .lake/build/bin/meta-ontology check demo --out "$CL/out" --lang en >/dev/null 2>&1; true )
  CLONE_S=$(( $(date +%s) - t_cl ))
  if cmp -s "$CL/out/report.json" "$CL/repo/demo/expected/report.json"; then SAME=true; else SAME=false; fi
  COMMIT=$(git -C "$CL/repo" rev-parse --short HEAD)
  printf '{\n "commit": "%s",\n "same_as_expected": %s,\n "seconds": %s,\n "steps": "git clone, lake build, meta-ontology check demo, compare with demo/expected/report.json"\n}\n' "$COMMIT" "$SAME" "$CLONE_S" > bench/results/fresh-clone.json
) &
CLONE_PID=$!
t=$(date +%s)
sh scripts/demo.sh > /dev/null
DEMO_S=$(( $(date +%s) - t ))
# the fresh clone builds beside the next two steps; the random ontologies are not
# run beside the mutation test, whose builds would slow their timed confirmations
echo "bench: expansion random"
bench/.venv/bin/python -I bench/expansion_random.py > /dev/null
echo "bench: mutation"
t=$(date +%s)
sh scripts/mutate.sh > /dev/null
MUT_S=$(( $(date +%s) - t ))
wait "$CLONE_PID"
wait "$RUN_PID"
echo "bench: export round trip, loss_report check & expressivity map"
sh scripts/check-roundtrip.sh --write > /dev/null
sh scripts/check-oa-loss.sh --write > /dev/null
python3 -I bench/expressivity.py > /dev/null
# alone at the end: the SHACL suite must finish in 15 s and the anatomy and joint
# checks use every core, so no time may include the load of the other benchmarks
echo "bench: shacl"
bench/.venv/bin/python -I bench/run.py "$ROOT" "$ROOT/bench/data" "$JAVA" --only shacl
echo "bench: anatomy"
bench/.venv/bin/python -I bench/run.py "$ROOT" "$ROOT/bench/data" "$JAVA" --only anatomy
echo "bench: joint"
bench/.venv/bin/python -I bench/run.py "$ROOT" "$ROOT/bench/data" "$JAVA" --only joint
echo "bench: minimality"
bench/.venv/bin/python -I bench/run.py "$ROOT" "$ROOT/bench/data" "$JAVA" --only minimality
echo "bench: propnew"
bench/.venv/bin/python -I bench/run.py "$ROOT" "$ROOT/bench/data" "$JAVA" --only propnew
BENCH_S=$(( $(date +%s) - T0 ))
printf '{\n "demo_seconds": %s,\n "demo_limit_seconds": 180,\n "lake_test_seconds": %s,\n "lake_test_limit_seconds": 300,\n "mutation_seconds": %s,\n "bench_seconds": %s,\n "bench_limit_seconds": 600,\n "machine": "%s"\n}\n' \
  "$DEMO_S" "$TEST_S" "$MUT_S" "$BENCH_S" "$(uname -sm)" > bench/results/timings.json
if [ "$(sh scripts/source-hash.sh)" = "$SRC" ]; then
  printf '{\n "source_hash": "%s",\n "commit": "%s",\n "made_by": "scripts/bench.sh"\n}\n' "$SRC" "$(git rev-parse --short HEAD)" > bench/results/source.json
else
  echo "bench: the source changed while the benchmarks ran; run again"; exit 1
fi
echo "bench: done in ${BENCH_S}s; results in bench/results/"
