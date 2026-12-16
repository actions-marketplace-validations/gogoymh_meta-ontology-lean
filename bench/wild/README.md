# Public ontologies the project had never used

`scripts/bench.sh` reads each of these 21 ontologies as published (Turtle or
RDF/XML) and as rdflib's N-Triples of it, and compares the class hierarchy
`check` derives with HermiT's. Results: `bench/results/wild.json`.

The files are kept exactly as downloaded on 2026-12-12. They are data, not
code, and keep their own licenses, which are not the MIT license of this
repository. SIOC and BIBO state no license that allows copying them here, and
the four OBO Foundry ontologies (CC BY 4.0) are large pinned releases, so
`bench/fetch.sh` downloads them into `bench/data/wild/` and checks them against
`bench/SHA256SUMS`. The files here are checked against `SHA256SUMS`.

| File | Ontology | Version | Source | License |
|---|---|---|---|---|
| `prov.ttl` | PROV-O | W3C Recommendation 2013-04-30 | https://www.w3.org/ns/prov-o.ttl | [W3C Document License](https://www.w3.org/copyright/document-license-2023/), W3C |
| `skos.rdf` | SKOS Core | W3C Recommendation 2009-08-18 | https://www.w3.org/2009/08/skos-reference/skos.rdf | [W3C Document License](https://www.w3.org/copyright/document-license-2023/), W3C |
| `time.ttl` | OWL-Time | 2016 (modified 2017-04-06) | https://www.w3.org/2006/time (Accept: text/turtle) | [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), W3C and OGC |
| `org.ttl` | ORG | W3C Recommendation 2014-01-16 (modified 2014-04-12) | https://www.w3.org/ns/org.ttl | [W3C Document License](https://www.w3.org/copyright/document-license-2023/), W3C |
| `dcat.ttl` | DCAT | as served on 2026-12-12 (last modified 2023-01-05) | https://www.w3.org/ns/dcat.ttl | [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), W3C |
| `sosa.ttl` | SOSA | W3C Recommendation 2017-10-19 | https://www.w3.org/ns/sosa/ (Accept: text/turtle) | [W3C Software and Document License](https://www.w3.org/copyright/software-license-2015/), W3C and OGC |
| `ssn.ttl` | SSN | W3C Recommendation 2017-10-19 | https://www.w3.org/ns/ssn/ (Accept: text/turtle) | [W3C Software and Document License](https://www.w3.org/copyright/software-license-2015/), W3C and OGC |
| `vcard.ttl` | vCard | W3C Interest Group Note 2014-05-22 ("Final") | https://www.w3.org/2006/vcard/ns (Accept: text/turtle) | [W3C Document License](https://www.w3.org/copyright/document-license-2023/), W3C |
| `goodrelations.owl` | GoodRelations | as served on 2026-12-12 | http://purl.org/goodrelations/v1.owl | [CC BY 3.0](https://creativecommons.org/licenses/by/3.0/), Martin Hepp |
| `doap.rdf` | DOAP | as served on 2026-12-12 | https://raw.githubusercontent.com/ewilderj/doap/master/schema/doap.rdf | [Apache 2.0](https://www.apache.org/licenses/LICENSE-2.0), Edd Wilder-James |
| `pizza.owl` | Pizza | 2.0 | https://protege.stanford.edu/ontologies/pizza/pizza.owl | [CC BY 3.0](https://creativecommons.org/licenses/by/3.0/), University of Manchester |
| `wine.rdf` | Wine (OWL Guide) | 2003-12-09 (Proposed Recommendation) | https://www.w3.org/TR/owl-guide/wine.rdf | [W3C Document License](https://www.w3.org/copyright/document-license-2023/), W3C |
| `food.rdf` | Food (OWL Guide) | 2003-12-09 (Proposed Recommendation) | https://www.w3.org/TR/owl-guide/food.rdf | [W3C Document License](https://www.w3.org/copyright/document-license-2023/), W3C |
| `geo.rdf` | WGS84 Geo Positioning | 2009-04-20 | http://www.w3.org/2003/01/geo/wgs84_pos (Accept: application/rdf+xml) | [W3C Document License](https://www.w3.org/copyright/document-license-2023/), W3C |
| `shacl.ttl` | SHACL | W3C Recommendation 2017-07-20 | https://www.w3.org/ns/shacl.ttl | [W3C Document License](https://www.w3.org/copyright/document-license-2023/), W3C |
| `bench/data/wild/sioc.rdf` (downloaded) | SIOC Core | Revision 1.36 | http://rdfs.org/sioc/ns (Accept: application/rdf+xml) | not stated; not redistributed |
| `bench/data/wild/bibo.owl` (downloaded) | BIBO | 1.3 | https://raw.githubusercontent.com/structureddynamics/Bibliographic-Ontology-BIBO/master/bibo.owl | not stated; not redistributed |
| `bench/data/wild/bfo.owl` (downloaded) | Basic Formal Ontology (BFO) 2.0 | 2019-08-26 | http://purl.obolibrary.org/obo/bfo/2019-08-26/bfo.owl | [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), BFO developers; not redistributed |
| `bench/data/wild/ro.owl` (downloaded) | Relation Ontology (RO) | 2026-09-04 | http://purl.obolibrary.org/obo/ro/releases/2026-09-04/ro.owl | [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), OBO Relations Ontology contributors; not redistributed |
| `bench/data/wild/iao.owl` (downloaded) | Information Artifact Ontology (IAO) | 2026-03-30 | http://purl.obolibrary.org/obo/iao/2026-03-30/iao.owl | [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), IAO developers; not redistributed |
| `bench/data/wild/pato.owl` (downloaded) | PATO base (Phenotype And Trait Ontology) | 2026-10-01 | http://purl.obolibrary.org/obo/pato/releases/2026-10-01/pato-base.owl | [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), PATO developers; not redistributed |

Copyright © World Wide Web Consortium for the W3C files above. SHA-256
checksums: `SHA256SUMS` here and `bench/SHA256SUMS` for the downloads.

## Scale

`bench/run.py --only scale` checks one large ontology alone and writes
`bench/results/scale.json` (check time, peak memory, HermiT comparison). It
also compares `bench-tool classes` (classes, empty classes, subclass pairs) on
CL and on the 21 ontologies above with `bench/scale-baseline.json`, recorded
on the engine before the MOL-85 speed work (commit 0a0b134).

| File | Ontology | Version | Source | License |
|---|---|---|---|---|
| `bench/data/scale/cl-base.owl` (downloaded) | Cell Ontology (CL) base | 2026-11-13 | http://purl.obolibrary.org/obo/cl/releases/2026-11-13/cl-base.owl | [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), CL developers; not redistributed |
