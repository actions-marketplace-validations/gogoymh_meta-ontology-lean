# ohi files: sources and licenses

The ohi benchmarks (`bench/results/ohi.json`, `bench/results/ohi-wild.json`)
read files that the [ohi](https://github.com/NeverBlink-OSS/ohi) project
generated and publishes on [ohi.dev](https://ohi.dev).

- **ohi** is © its authors and licensed under the **Apache License 2.0**
  (<https://www.apache.org/licenses/LICENSE-2.0>). Its LinkML (`*.linkml.yaml`)
  and Neo4j OGS (`*.neo4j.yaml`) files are output of ohi's converters, run by
  ohi.dev on the originals below. This repository does not include or link
  ohi's code; it reads the published output files as data.
- **The originals** keep their own licenses, as ohi.dev lists them for each
  package: the W3C Software and Document License (`W3C-20150513`) for most,
  CC BY 4.0 for `adms` and `dcat`, CC0 1.0 for `decomp`. ohi.dev publishes each
  package's license file, which `bench/fetch-ohi.sh` downloads next to the
  ontology (`bench/data/ohi/<name>/LICENSE` or `legalcode.txt`).

## What is in this repository

| Path | What | License |
|---|---|---|
| `fixtures/prov-o/prov-o.ttl` | PROV-O, © 2013 W3C (MIT, ERCIM, Keio, Beihang), as ohi.dev mirrors it (`https://www.w3.org/ns/prov-o.ttl`) | W3C Software and Document License; its text is `fixtures/prov-o/LICENSE` |
| `fixtures/prov-o/prov-o.linkml.yaml`, `prov-o.neo4j.yaml` | ohi's conversions of that file (ohi.dev package `w3c/prov-o@2013-revision-2026-12-10`) | Apache-2.0 tool output of the W3C document above; the W3C notice applies to the content |
| `warnings/<name>.md` | the "Not imported into LinkML" list of each ohi.dev package page, unchanged | quoted from ohi.dev with this attribution |
| `sample.json` | the 18 packages, their files and SHA-256 | facts about the files |

Everything else is downloaded by `bench/fetch-ohi.sh` into `bench/data/ohi/`
(not committed) and checked against `bench/SHA256SUMS` (the `data/ohi/` lines).
The package versions are pinned: a package that ohi.dev republishes gets a new
version, so the files under a pinned version do not change.
