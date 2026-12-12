# Does Lean really check, and on any ontology? 2026-12-12

A check run on build `df7e04c`, before Turtle and RDF/XML were read directly.
`bench/results/wild.json` repeats the public-ontology part on every benchmark
run; `Tests/data/limit/t.nt` is now a test (`limit_all_some_values_not_found`).

| What | Files | Result |
|---|---|---|
| The axioms of the eight theorems | `tamper/Axioms.lean`, `tamper/t0.txt` | only `propext`, `Classical.choice`, `Quot.sound` |
| A generated proof file of the demo with a claim reversed, a rule removed or a false theorem added | `tamper/T1.lean` to `T5.lean`, `t1.txt` to `t5.txt` | Lean rejects each one |
| The same file with a true new theorem | `tamper/T6.lean`, `t6.txt` | accepted |
| 17 public ontologies, converted to N-Triples with rdflib (`convert.py`; sources and checksums in `URLS.txt`, `SHA256SUMS`) | | all read, each in under 0.3 s |
| Human Disease Ontology, 313,841 triples | `doid-log.txt` | 2 s, 247 MB |
| The same 17 against HermiT (`diff.py`, `Dump.lean`) | `diff-all.json` | the 793 subclass pairs we derive among 550 classes are all HermiT's; 465 of HermiT's 1,258 are missed, all in pizza (155), food (70) and wine (240) |

`T3.lean` uses `sorry` on purpose (Lean warns and the audit would fail); the
folder is outside `scripts/audit.sh` and `lake build`.
