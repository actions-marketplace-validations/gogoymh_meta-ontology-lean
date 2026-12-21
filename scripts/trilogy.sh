#!/bin/sh
# Runs the three projects of the Ontology Trilogy end to end on the two
# examples of demo/trilogy/inputs (team: English type names; names: Korean and
# camel-case type names):
#   extract   Ontology Anything, property_graph and auto_ontology_mcp, --offline -m strict
#   check     meta-ontology check, then export --to auto-ontology-mcp
#   store     an empty auto-ontology-mcp store gets both groups' outputs and the
#             export as written (scripts/trilogy_store.py)
#   extract   again, with the store's export_ontology document as --schema
#   check     again, with the store's export_ontology document as the one ontology
# One line per junction and example:
#   I->III   every call of the extract output is accepted
#   I->II    check gives the expected pairs (inputs/<example>/expected-matches.txt) as 'match'
#   II->III  every exported call is accepted; mappings and joins are stored once
#   III->I   entity types, relation types and relations survive the store's schema
#   III->II  check reads the store's export_ontology document back: every mapping sent
#            to apply_lean_mappings is a 'same' or subclass rule again, every unread
#            line has a reason, and there is no conflict or constraint violation
# A line starts with PASS, FAIL, KNOWN <ticket> (listed in demo/trilogy/known-gaps.txt
# and still failing) or FIXED (listed but passing: remove it from the list).
# Exits 1 when a line is FAIL or FIXED.
# With TRILOGY_RECORD=<file>, standard output less the progress lines (those that
# start with '[') is also written to that file, as demo/trilogy/results.txt is.
# The first line names the commits: OA_REPO and AOM_REPO give the two checkouts;
# without them the auto-ontology-mcp checkout is found from its python.
# Usage: sh scripts/trilogy.sh <ontology-anything binary> <python of auto-ontology-mcp> [work dir]
set -u
if [ -n "${TRILOGY_RECORD:-}" ] && [ -z "${TRILOGY_RECORDING:-}" ]; then
  # run once more under a pipe that keeps every line on stdout and writes the
  # result lines (not the '[' progress lines) to the record file
  rec="$TRILOGY_RECORD"; case "$rec" in /*) ;; *) rec="$(pwd)/$rec" ;; esac
  st=$(mktemp "${TMPDIR:-/tmp}/trilogy-status.XXXXXX")
  { TRILOGY_RECORDING=1 sh "$0" "$@"; echo $? > "$st"; } | tee "$rec.tmp"
  grep -v '^\[' "$rec.tmp" > "$rec"; rm -f "$rec.tmp"
  code=$(cat "$st"); rm -f "$st"
  echo "[trilogy] recorded $(wc -l < "$rec" | tr -d ' ') lines in $rec" >&2
  exit "$code"
fi
[ $# -ge 2 ] || { echo "usage: sh scripts/trilogy.sh <ontology-anything binary> <auto-ontology-mcp python> [work dir]" >&2; exit 2; }
OA="$1"; PY="$2"
cd "$(dirname "$0")/.."
ROOT="$(pwd)"
W="${3:-$(mktemp -d "${TMPDIR:-/tmp}/trilogy.XXXXXX")}"
mkdir -p "$W"; W="$(cd "$W" && pwd)"
export PATH="/opt/homebrew/bin:$HOME/.elan/bin:$PATH" PYTHONDONTWRITEBYTECODE=1
GAPS="$ROOT/demo/trilogy/known-gaps.txt"
STORE="$ROOT/scripts/trilogy_store.py"
log() { echo "[trilogy] $*" >&2; }
bad=0
verdict() { # example junction ok detail
  ticket=$(awk -v e="$1" -v j="$2" '$1 == e && $2 == j { print $3; exit }' "$GAPS" 2>/dev/null)
  if [ "$3" = 1 ]; then
    if [ -n "$ticket" ]; then echo "FIXED $1 $2 ($ticket no longer fails; remove it from known-gaps.txt): $4"; bad=1
    else echo "PASS $1 $2: $4"; fi
  else
    if [ -n "$ticket" ]; then echo "KNOWN $ticket $1 $2: $4"
    else echo "FAIL $1 $2: $4"; bad=1; fi
  fi
}
emit() { # example < lines of "<junction> <ok> <detail>"
  while read -r j ok detail; do verdict "$1" "$j" "$ok" "$detail"; done
}
rev() { [ -n "$1" ] && git -C "$1" rev-parse --short=8 HEAD 2>/dev/null || echo unknown; }
AOM_REPO="${AOM_REPO:-$("$PY" -c 'import auto_ontology_mcp, os; print(os.path.dirname(auto_ontology_mcp.__file__))' 2>/dev/null)}"
echo "commits: ontology-anything $(rev "${OA_REPO:-}") meta-ontology-lean $(rev "$ROOT") auto-ontology-mcp $(rev "$AOM_REPO")"
lake build meta-ontology >/dev/null 2>&1 || { echo "FAIL build: lake build meta-ontology"; exit 1; }
MO="$ROOT/.lake/build/bin/meta-ontology"
for ex in team names; do
  E="$W/$ex"; IN="$ROOT/demo/trilogy/inputs/$ex"
  rm -rf "$E"; mkdir -p "$E/ontologies" "$E/aom" "$E/home"
  ok=1
  for g in group-a group-b; do
    mkdir -p "$E/ontologies/$g"
    "$OA" extract "$IN/$g/data.csv" --schema "$IN/$g/schema.yaml" --offline -m strict -f property_graph -o "$E/ontologies/$g/property_graph.json" 2>>"$E/extract.log" &&
    "$OA" extract "$IN/$g/data.csv" --schema "$IN/$g/schema.yaml" --offline -m strict -f auto_ontology_mcp -o "$E/aom/$g.json" 2>>"$E/extract.log" || ok=0
  done
  if [ $ok = 0 ]; then echo "FAIL $ex extract: Ontology Anything failed; see $E/extract.log"; bad=1; continue; fi
  log "$ex: extracted"
  "$MO" check "$E" --out "$E/check" --no-kernel 2>>"$E/check.log"
  [ -f "$E/check/report.json" ] || { echo "FAIL $ex I->II: meta-ontology check wrote no report; see $E/check.log"; bad=1; continue; }
  "$PY" "$STORE" matches "$E/check/report.json" "$IN/expected-matches.txt" > "$E/verdict.txt" && emit "$ex" < "$E/verdict.txt" || bad=1
  "$MO" export --to auto-ontology-mcp --report "$E/check/report.json" -o "$E/export.json" 2>>"$E/check.log" ||
    { echo "FAIL $ex II->III: meta-ontology export failed; see $E/check.log"; bad=1; continue; }
  grep '^\[meta-ontology\] join skipped' "$E/check.log" >&2
  AUTO_ONTOLOGY_HOME="$E/home" PYTHONDONTWRITEBYTECODE=1 "$PY" "$STORE" store "$E/store-export.json" "$E/export.json" "$E/aom/group-a.json" "$E/aom/group-b.json" 2>>"$E/store.log" > "$E/store.txt"
  emit "$ex" < "$E/store.txt"
  grep -q '^I->III' "$E/store.txt" || { echo "FAIL $ex I->III: the store run printed nothing; see $E/store.log"; bad=1; }
  if [ -f "$E/store-export.json" ]; then
    ok=1
    for g in group-a group-b; do
      "$OA" extract "$IN/$g/data.csv" --schema "$E/store-export.json" --offline -m strict -f property_graph -o "$E/$g.again.json" 2>>"$E/extract.log" || ok=0
    done
    if [ $ok = 1 ]; then
      "$PY" "$STORE" compare group-a "$E/ontologies/group-a/property_graph.json" "$E/group-a.again.json" \
        group-b "$E/ontologies/group-b/property_graph.json" "$E/group-b.again.json" > "$E/verdict.txt" && emit "$ex" < "$E/verdict.txt" || bad=1
    else verdict "$ex" "III->I" 0 "Ontology Anything did not read the store's export as --schema; see $E/extract.log"; fi
    R="$E/reread"; rm -rf "$R"; mkdir -p "$R/ontologies/store"
    cp "$E/store-export.json" "$R/ontologies/store/store-export.json"
    "$MO" check "$R" --out "$R/check" --no-kernel 2>"$R/check.log"
    if [ -f "$R/check/report.json" ]; then
      "$PY" "$STORE" reread "$E/export.json" "$R/check.log" "$R/check/report.json" > "$E/verdict.txt" && emit "$ex" < "$E/verdict.txt" || bad=1
    else verdict "$ex" "III->II" 0 "meta-ontology check wrote no report for the store's export; see $R/check.log"; fi
  else
    verdict "$ex" "III->I" 0 "the store wrote no export_ontology document"
    verdict "$ex" "III->II" 0 "the store wrote no export_ontology document"
  fi
done
OA_BIN="$OA" AUTO_ONTOLOGY_HOME="$(mktemp -d "$W/diagnostics.XXXXXX")" PYTHONOPTIMIZE=0 "$PY" scripts/check_trilogy_diagnostics.py "$W/names/aom/group-a.json" "$W/names/aom/group-b.json" || { echo "FAIL II->III diagnostics"; bad=1; }
log "work dir: $W"
exit $bad
