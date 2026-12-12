#!/bin/sh
# Runs the three projects end to end on one small table described by two schemas.
# Usage: sh run.sh <ontology-anything binary> <ontology-anything checkout> <python of an auto-ontology-mcp checkout> <python with rdflib> <empty work dir>
set -eu
OA="$1"; OA_REPO="$2"; AOM_PY="$3"; PY="$4"; W="$5"
HERE="$(cd "$(dirname "$0")" && pwd)"
mkdir -p "$W/groupA" "$W/groupB" "$W/aom-home"
cp "$OA_REPO/examples/team.csv" "$W/groupA/data.csv"
cp "$OA_REPO/examples/team.schema.yaml" "$W/groupA/schema.yaml"
sed '1s/.*/employee,title,product,language,team/' "$OA_REPO/examples/team.csv" > "$W/groupB/data.csv"
cp "$HERE/group-b.schema.yaml" "$W/groupB/schema.yaml"
for g in groupA groupB; do
  for f in property_graph json_ld turtle auto_ontology_mcp; do
    "$OA" extract "$W/$g/data.csv" --schema "$W/$g/schema.yaml" --offline -m strict -f "$f" -o "$W/$g/$f.out" 2>/dev/null
  done
done
echo "== auto-ontology-mcp =="
AUTO_ONTOLOGY_HOME="$W/aom-home" PYTHONDONTWRITEBYTECODE=1 "$AOM_PY" "$HERE/aom_checks.py" "$OA_REPO/tests/fixtures/aom/tool_schemas.json" "$W/aom-export.json" "$W/groupA/auto_ontology_mcp.out" "$W/groupB/auto_ontology_mcp.out" 2>/dev/null
"$OA" extract "$W/groupB/data.csv" --schema "$W/aom-export.json" --offline -m strict -o "$W/roundtrip.out" 2>/dev/null
"$OA" extract "$W/groupB/data.csv" --schema "$HERE/owl-schema.ttl" --offline -m strict -o "$W/owl.out" 2>/dev/null
echo "== Ontology Anything output =="
"$PY" -I "$HERE/oa_checks.py" "$W"
echo "== Lean reads the output with core only =="
lean --run "$HERE/ReadOA.lean" "$W/groupB/property_graph.out" | sed "s#$W/##"
