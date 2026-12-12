#!/bin/sh
# Replays the recorded round 0 of every run: puts the six extraction outputs of a
# run in a working folder, runs `meta-ontology check` on it (kernel on), and has
# replay_check.py compare the proposed schema changes with the gold schemas.
# Exits 0 only when the ten runs that start from a wrong schema propose 23 changes,
# all equal to the gold schema, the five runs that start from the gold schema
# propose none, and every finding is at the level `kernel proof`.
# No model is called; this reads trilogy/rounds/ only.
set -eu
HERE="$(cd "$(dirname "$0")" && pwd)"
ROOT="$(cd "$HERE/../.." && pwd)"
export PATH="/opt/homebrew/bin:$HOME/.elan/bin:$PATH"
cd "$ROOT"
lake build meta-ontology >/dev/null
WORK="$(mktemp -d "${TMPDIR:-/tmp}/meta-ontology-replay.XXXXXX")"
trap 'rm -rf "$WORK"' EXIT
for run in "$HERE"/trilogy/rounds/*-r0; do
  [ -d "$run" ] || continue
  tag="$(basename "$run")"
  domain="${tag%%-*}"
  mkdir -p "$WORK/$tag/ontologies/$domain"
  for f in "$run"/*.json; do
    [ "$(basename "$f")" = schema.json ] || cp "$f" "$WORK/$tag/ontologies/$domain/"
  done
  set +e
  .lake/build/bin/meta-ontology check "$WORK/$tag" --out "$WORK/$tag/out" --lang en 2>"$WORK/$tag/log.txt"
  code=$?
  set -e
  if [ "$code" -gt 1 ]; then echo "replay: check failed on $tag (exit $code)"; cat "$WORK/$tag/log.txt"; exit 1; fi
done
python3 -I "$HERE/replay_check.py" "$HERE" "$WORK"
