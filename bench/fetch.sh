#!/bin/sh
# Downloads benchmark data that is not redistributed with this repository into
# bench/data and verifies it against bench/SHA256SUMS:
#   - the OAEI Conference track and its reference alignment
#   - SIOC and BIBO, two of the public ontologies of bench/wild/README.md whose
#     files state no license that allows copying them here
#   - four OBO Foundry ontologies (BFO, RO, IAO, PATO-base) for the wild
#     benchmark and the Cell Ontology base file (CL-base) for the scale
#     benchmark, pinned releases under CC BY 4.0, not redistributed here
#   - the OAEI Anatomy track (mouse.owl, human.owl and the expert reference
#     alignment reference.rdf) from the OAEI 2019 archive, the dataset the
#     2019-2023 campaigns use; read for the anatomy benchmark, not redistributed
# The public standard files used by the demo live in demo/vendor/, the other
# public ontologies of the benchmark in bench/wild/.
set -eu
cd "$(dirname "$0")"
mkdir -p data/oaei data/wild data/scale data/anatomy
get() { [ -s "$2" ] || curl -fsSL -m 120 ${3:+-H "$3"} -o "$2" "$1"; }
get https://oaei.ontologymatching.org/2023/conference/data/conference.zip data/oaei/conference.zip
get https://oaei.ontologymatching.org/2023/conference/data/reference-alignment.zip data/oaei/reference-alignment.zip
get http://rdfs.org/sioc/ns data/wild/sioc.rdf "Accept: application/rdf+xml"
get https://raw.githubusercontent.com/structureddynamics/Bibliographic-Ontology-BIBO/master/bibo.owl data/wild/bibo.owl
OBO=http://purl.obolibrary.org/obo
get $OBO/bfo/2019-08-26/bfo.owl data/wild/bfo.owl
get $OBO/ro/releases/2026-09-04/ro.owl data/wild/ro.owl
get $OBO/iao/2026-03-30/iao.owl data/wild/iao.owl
get $OBO/pato/releases/2026-10-01/pato-base.owl data/wild/pato.owl
get $OBO/cl/releases/2026-11-13/cl-base.owl data/scale/cl-base.owl
get https://oaei.ontologymatching.org/2019/anatomy/anatomy-dataset.zip data/anatomy/anatomy-dataset.zip
for f in mouse.owl human.owl reference.rdf; do
  [ -s data/anatomy/$f ] || unzip -q -o -j data/anatomy/anatomy-dataset.zip "anatomy-dataset/$f" -d data/anatomy
done
shasum -a 256 -c SHA256SUMS
( cd wild && shasum -a 256 -c SHA256SUMS >/dev/null ) || { echo "fetch: bench/wild/ does not match bench/wild/SHA256SUMS"; exit 1; }
rm -rf data/oaei/onto data/oaei/ref
unzip -q -o data/oaei/conference.zip -d data/oaei/onto
unzip -q -o data/oaei/reference-alignment.zip -d data/oaei/ref
echo "fetch: OAEI Conference data ready in bench/data/oaei, SIOC, BIBO, BFO, RO, IAO and PATO in bench/data/wild, CL in bench/data/scale, OAEI Anatomy in bench/data/anatomy"
