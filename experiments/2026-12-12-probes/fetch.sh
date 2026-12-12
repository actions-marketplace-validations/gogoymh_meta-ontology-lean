#!/bin/sh
# Downloads the public ontologies the probes read into ./data (not committed).
set -eu
cd "$(dirname "$0")"
mkdir -p data/foaf data/schemaorg data/dcterms data/oaei
curl -fsSL -m 60 -o data/foaf/foaf.rdf https://xmlns.com/foaf/spec/index.rdf
curl -fsSL -m 120 -o data/schemaorg/schemaorg.nt https://schema.org/version/latest/schemaorg-current-https.nt
curl -fsSL -m 60 -o data/dcterms/dcterms.ttl https://www.dublincore.org/specifications/dublin-core/dcmi-terms/dublin_core_terms.ttl
curl -fsSL -m 60 -o data/oaei/conference.zip https://oaei.ontologymatching.org/2023/conference/data/conference.zip
curl -fsSL -m 60 -o data/oaei/reference-alignment.zip https://oaei.ontologymatching.org/2023/conference/data/reference-alignment.zip
unzip -q -o data/oaei/conference.zip -d data/oaei/onto
unzip -q -o data/oaei/reference-alignment.zip -d data/oaei/ref
echo "fetch: comparing with the files used on 2026-12-12"
shasum -a 256 -c SHA256SUMS || echo "fetch: a source file changed since then; results may differ"
