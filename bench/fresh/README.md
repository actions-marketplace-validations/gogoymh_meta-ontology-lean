# A fresh pair from Ontology Anything

An AI may have seen the OAEI Conference ontologies and their alignments while it
was trained. This pair was written for this repository on 2026-12-12: a library
catalog and a bookstore list that describe partly the same books, authors and
publishers under different names.

| File | What it is |
|---|---|
| `<group>/data.csv`, `<group>/schema.yaml` | The input tables and schemas |
| `<group>/property_graph.json` | Ontology Anything output, extracted offline with `extract.sh` at Ontology Anything commit `8843e593d4a72c55ad0e87abf142e051394475de` (no model call) |
| `proposals.json` | AI proposals, written from the schemas before any measurement and kept as is |
| `reference.json` | The reference alignment, written by hand |

`scripts/bench.sh` measures precision, recall and the residual rate from these
stored files into `bench/results/fresh.json`.
