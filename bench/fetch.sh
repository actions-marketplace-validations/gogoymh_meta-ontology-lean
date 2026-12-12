#!/bin/sh
# Downloads benchmark data that is not redistributed with this repository into
# bench/data and verifies it against bench/SHA256SUMS:
#   - the OAEI Conference track and its reference alignment
#   - SIOC and BIBO, two of the public ontologies of bench/wild/README.md whose
#     files state no license that allows copying them here
# The public standard files used by the demo live in demo/vendor/, the other
# public ontologies of the benchmark in bench/wild/.
set -eu
cd "$(dirname "$0")"
mkdir -p data/oaei data/wild
get() { [ -s "$2" ] || curl -fsSL -m 120 ${3:+-H "$3"} -o "$2" "$1"; }
get https://oaei.ontologymatching.org/2023/conference/data/conference.zip data/oaei/conference.zip
get https://oaei.ontologymatching.org/2023/conference/data/reference-alignment.zip data/oaei/reference-alignment.zip
get http://rdfs.org/sioc/ns data/wild/sioc.rdf "Accept: application/rdf+xml"
get https://raw.githubusercontent.com/structureddynamics/Bibliographic-Ontology-BIBO/master/bibo.owl data/wild/bibo.owl
shasum -a 256 -c SHA256SUMS
( cd wild && shasum -a 256 -c SHA256SUMS >/dev/null ) || { echo "fetch: bench/wild/ does not match bench/wild/SHA256SUMS"; exit 1; }
rm -rf data/oaei/onto data/oaei/ref
unzip -q -o data/oaei/conference.zip -d data/oaei/onto
unzip -q -o data/oaei/reference-alignment.zip -d data/oaei/ref
echo "fetch: OAEI Conference data ready in bench/data/oaei, SIOC and BIBO in bench/data/wild"
