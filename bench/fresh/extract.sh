#!/bin/sh
# Extracts the two fresh tables with Ontology Anything, offline, into
# bench/fresh/<group>/property_graph.json. Run once; the outputs are committed
# so the benchmark never calls Ontology Anything or a model.
# Usage: sh bench/fresh/extract.sh <ontology-anything binary>
set -eu
OA="$1"
cd "$(dirname "$0")"
for g in library bookstore; do
  "$OA" extract "$g/data.csv" --schema "$g/schema.yaml" --offline -m strict -f property_graph -o "$g/property_graph.json"
done
