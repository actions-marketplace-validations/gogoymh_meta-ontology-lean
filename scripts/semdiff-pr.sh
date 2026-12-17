#!/bin/sh
# Semantic diff of every ontology file a change touches (the GitHub Action's
# step, also usable locally):
#
#   BASE=<base commit> [HEAD_REF=HEAD] [TOOL=meta-ontology] [WORKSPACE=<dir>] \
#   [PATTERNS="*.ttl *.owl ..."] [OUT=report.md] [JSON_DIR=<dir>] [FAIL_ON=breaking|never] \
#     sh scripts/semdiff-pr.sh
#
# For each file under PATTERNS that differs between BASE and HEAD_REF, the base
# version is taken with `git show` and compared with the head version by
# `meta-ontology semdiff` (a renamed file is compared with its old name). An
# added file is additive, a removed one breaking. Writes one short Markdown
# report to OUT (the verdict first, one section per file), the JSON reports to
# JSON_DIR, prints the overall verdict on the last line, and exits 1 when
# FAIL_ON=breaking (the default) and a change is breaking.
set -eu
BASE="${BASE:?set BASE to the base commit}"
HEAD_REF="${HEAD_REF:-HEAD}"
TOOL="${TOOL:-meta-ontology}"
OUT="${OUT:-semdiff-report.md}"
FAIL_ON="${FAIL_ON:-breaking}"
PATTERNS="${PATTERNS:-*.ttl *.owl *.rdf *.nt *.jsonld *.owx *.ofn *.omn *.linkml.yaml *.neo4j.yaml}"
WORK="$(mktemp -d "${TMPDIR:-/tmp}/semdiff-pr.XXXXXX")"
trap 'rm -rf "$WORK"' EXIT
JSON_DIR="${JSON_DIR:-$WORK/json}"
mkdir -p "$JSON_DIR" "$WORK/old" "$WORK/new" "$WORK/parts"

matches() { # path -> 0 when it matches one of PATTERNS
  for pat in $PATTERNS; do
    # shellcheck disable=SC2254
    case "$1" in $pat) return 0 ;; esac
  done
  return 1
}

overall="no rule change"
raise() { # verdict -> keep the strongest
  case "$1" in
    breaking) overall=breaking ;;
    additive) [ "$overall" = breaking ] || overall=additive ;;
  esac
}

n=0
git diff --name-status -M "$BASE" "$HEAD_REF" > "$WORK/changes"
while IFS="$(printf '\t')" read -r status a b; do
  case "$status" in R*) old_path=$a; new_path=$b ;; *) old_path=$a; new_path=$a ;; esac
  matches "$new_path" || matches "$old_path" || continue
  n=$((n + 1))
  part="$WORK/parts/$n.md"
  name=$(basename "$new_path")
  case "$status" in
    A)
      printf '#### `%s`: **🟡 additive**\n\nA new ontology file.\n' "$new_path" > "$part"
      raise additive; continue ;;
    D)
      printf '#### `%s`: **🔴 breaking**\n\nThe file was removed: every rule it stated is gone.\n' "$old_path" > "$part"
      raise breaking; continue ;;
  esac
  mkdir -p "$WORK/old/$n" "$WORK/new/$n"
  git show "$BASE:$old_path" > "$WORK/old/$n/$(basename "$old_path")"
  git show "$HEAD_REF:$new_path" > "$WORK/new/$n/$name"
  set +e
  "$TOOL" semdiff "$WORK/old/$n/$(basename "$old_path")" "$WORK/new/$n/$name" \
    ${WORKSPACE:+--workspace "$WORKSPACE"} --title "$new_path" --out "$WORK/proofs/$n" \
    --md "$part" -o "$JSON_DIR/$n.json" 2> "$WORK/$n.log"
  code=$?
  set -e
  if [ "$code" -gt 1 ]; then
    printf '#### `%s`: **⚪ not compared**\n\n%s\n' "$new_path" "$(grep -v '^\[meta-ontology\]' "$WORK/$n.log" | tail -1)" > "$part"
    continue
  fi
  raise "$(python3 -I -c 'import json,sys; print(json.load(open(sys.argv[1]))["verdict"])' "$JSON_DIR/$n.json")"
done < "$WORK/changes"

case "$overall" in breaking) badge="🔴 breaking" ;; additive) badge="🟡 additive" ;; *) badge="🟢 no rule change" ;; esac
{
  echo "<!-- meta-ontology-semdiff -->"
  echo "### Ontology changes: **$badge**"
  echo
  if [ "$n" = 0 ]; then
    echo "No ontology file changed."
  else
    echo "$n file(s) compared by [meta-ontology semdiff](https://github.com/gogoymh/meta-ontology-lean/blob/main/docs/github-action.md): rules lost and added, classes that became empty, data and mappings broken; each proof checked by the Lean kernel."
    for f in "$WORK"/parts/*.md; do echo; cat "$f"; done
  fi
} > "$OUT"
echo "semdiff-pr: $n file(s), verdict: $overall"
[ "$FAIL_ON" = breaking ] && [ "$overall" = breaking ] && exit 1
exit 0
