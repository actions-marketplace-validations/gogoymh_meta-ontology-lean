#!/bin/sh
# Runs `meta-ontology check demo` into a clean folder and exits 0 only if the
# JSON report equals demo/expected/report.json. The report is written in
# English whatever the system language is.
set -eu
cd "$(dirname "$0")/.."
export PATH="/opt/homebrew/bin:$HOME/.elan/bin:$PATH"
lake build meta-ontology >/dev/null
OUT="$(mktemp -d "${TMPDIR:-/tmp}/meta-ontology-demo.XXXXXX")"
trap 'rm -rf "$OUT"' EXIT
set +e
.lake/build/bin/meta-ontology check demo --out "$OUT" --lang en
code=$?
set -e
# exit code 1 only means the report has a conflict; 2 is an error
if [ "$code" -gt 1 ]; then echo "demo: check failed with exit code $code"; exit 1; fi
if cmp -s "$OUT/report.json" demo/expected/report.json; then
  echo "demo: the report equals demo/expected/report.json"
else
  echo "demo: the report differs from demo/expected/report.json"
  diff "$OUT/report.json" demo/expected/report.json | head -40
  exit 1
fi
