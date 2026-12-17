#!/bin/sh
# Prints a short SHA-256 over everything that can change a result in
# bench/results/: the tracked and new files of the repository, minus the
# results themselves and text that no test, benchmark or check reads. Of the
# top README only the code blocks count, without their `#` comments (a test
# reads their commands), so prose, figures and comments can change without new
# measurements. scripts/readme_counts.py only reads the source to keep the
# README's theorem counts current, and scripts/repo_about.py only compares the
# README tagline with the GitHub description, so both are left out too. So are
# CITATION.cff, the README's BibTeX block and scripts/check_citation.py, which
# only say how to cite the repository.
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
              -e '^scripts/readme_counts\.py$' -e '^scripts/repo_about\.py$' \
              -e '^CITATION\.cff$' -e '^scripts/check_citation\.py$' \
    | LC_ALL=C sort \
    | while IFS= read -r f; do [ -f "$f" ] && printf '%s\0' "$f"; done \
    | xargs -0 $SUM
  echo "README.md code blocks:"
  [ -f README.md ] && awk '/^[[:space:]]*```/ { if (!inside) bib = ($0 ~ /```bibtex/); inside = !inside; next } inside && !bib { sub(/(^|[[:space:]])#.*$/, ""); sub(/[[:space:]]+$/, ""); print }' README.md
} | $SUM | cut -c1-16
