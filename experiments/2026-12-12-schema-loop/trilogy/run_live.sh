#!/bin/sh
# Runs the trilogy loop on the five domains: the hand-written schema, then two seeded drafts.
# This is how trilogy/rounds/ and live-*.json were made; it calls a model for every
# document, so the checks of this repository never run it (replay.sh reads the record).
# Needs: OA (ontology-anything binary), PY (python with nothing extra), JUDGE (a build of
# lean/JudgeFacts.lean against this repository), MOL (this repository), DOMAINS (Ontology
# Anything's datasets/domains), and the Claude CLI on PATH for strategy_claude.py.
set -eu
cd "$(dirname "$0")"
: "${OA:?}" "${PY:?}" "${JUDGE:?}" "${MOL:?}" "${DOMAINS:?}"
D="medical contracts orders papers meetings"
for spec in "0 gold" "0 draft" "1 draft"; do
  set -- $spec
  "$PY" -I trilogy_loop.py "$OA" "$(pwd)/strategy_claude.py" "$JUDGE" "$MOL" "$DOMAINS" rounds live-$2-s$1.json $1 $2 $D
done
echo ALL-DONE
