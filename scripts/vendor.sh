#!/bin/sh
# Downloads the public standard files of the demo into demo/vendor/ and checks
# them against demo/vendor/SHA256SUMS. FOAF is published only as RDF/XML, which
# meta-ontology does not parse; the original is kept and an N-Triples copy with
# the same triples is written next to it with rdflib (bench/requirements.txt).
# Usage: sh scripts/vendor.sh [python with rdflib]
set -eu
cd "$(dirname "$0")/../demo/vendor"
PY="${1:-../../bench/.venv/bin/python}"
get() { [ -s "$2" ] || curl -fsSL -m 120 -o "$2" "$1"; }
get https://schema.org/version/30.1/schemaorg-current-https.nt schema.org/schemaorg-current-https.nt
get https://xmlns.com/foaf/spec/index.rdf foaf/index.rdf
get https://www.dublincore.org/specifications/dublin-core/dcmi-terms/dublin_core_terms.nt dcterms/dublin_core_terms.nt
if [ ! -s foaf/foaf.nt ]; then
  "$PY" -I -c 'import sys, rdflib
g = rdflib.Graph(); g.parse(sys.argv[1], format="xml")
lines = sorted(set(l for l in g.serialize(format="nt").splitlines() if l.strip()))
open(sys.argv[2], "w").write("\n".join(lines) + "\n")' foaf/index.rdf foaf/foaf.nt
fi
shasum -a 256 -c SHA256SUMS
