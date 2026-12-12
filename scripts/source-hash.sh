#!/bin/sh
# Prints a short SHA-256 over everything that can change a result in
# bench/results/: the tracked and new files of the repository, minus the
# results themselves and text that no test, benchmark or check reads. Of the
# top README only the code blocks count (a test reads its commands), so prose
# and figures can change without new measurements.
# bench.sh stores it in bench/results/source.json; accept.sh compares.
set -eu
cd "$(dirname "$0")/.."
if command -v sha256sum >/dev/null 2>&1; then SUM="sha256sum"; else SUM="shasum -a 256"; fi
{
  git -c core.quotepath=off ls-files --cached --others --exclude-standard \
    | grep -v -e '^bench/results/' -e '^docs/' -e '^\.github/' -e '^skills/' \
              -e '^experiments/2026-12-12-probes/' -e '^LICENSE$' -e '^AGENTS\.md$' \
              -e '^CLAUDE\.md$' -e '^MEMORY\.md$' -e '^README\.md$' -e '^scripts/accept\.sh$' \
              -e '^scripts/selftest-accept\.sh$' -e '^scripts/source-hash\.sh$' \
    | LC_ALL=C sort \
    | while IFS= read -r f; do [ -f "$f" ] && printf '%s\0' "$f"; done \
    | xargs -0 $SUM
  echo "README.md code blocks:"
  [ -f README.md ] && awk '/^[[:space:]]*```/ { inside = !inside; next } inside' README.md
} | $SUM | cut -c1-16
