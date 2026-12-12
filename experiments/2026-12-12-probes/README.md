# Probes, 2026-12-12

Measurements taken before any library code exists. They ask one question: when several ontologies are joined under a shared layer and the mapping checks are handed to Lean, what can a logic check settle and what can it not? The PRD in `docs/prd/` cites these numbers.

Inputs are public: FOAF, schema.org, DCMI Metadata Terms, and the OAEI Conference track (16 ontologies, 21 pairs with the `ra1` reference alignment made by experts). Lean is 4.36.0, core only.

## Files

| Probe | Script | Result |
|---|---|---|
| Rule kinds per ontology, disjointness rules, classes that cannot be told apart once names are ignored, the reference alignment under merge checks, how often a wrong mapping is rejected | `analyze.py` | `results.json` |
| Name-equal candidates with a logic filter, rejection by criterion, same name versus different name, declarations among FOAF, schema.org and DCMI Terms | `analyze2.py` | `results2.json` |
| FOAF merged with schema.org under FOAF's own declarations and under same-name candidates | `foaf_sdo.py` | `foaf_sdo.out.txt` |
| Class mappings proposed by an AI model for four pairs, scored against `ra1`, then passed through the logic filter | `summarize.py`, `score_ai.py` | `ai/*.json`, `score_ai.out.txt` |
| Four facts stated and proved in Lean | `Probes.lean` | `lean Probes.lean` |
| Kernel cost on the schema.org class hierarchy | `gen_lean_bench.py` | timings below |

## How the merge check reads an ontology

`analyze.py` reads a sound core only: named subclass, equivalent class, disjointness, property domains, and existential restrictions read as domains. Every other rule is counted and then ignored. A merged pair is flagged when a class becomes unsatisfiable, or when a subclass relation appears between two classes of the same ontology that was not there before. "No violation" therefore means "none within this reading".

## Results

Structure and rules

| Measure | Value |
|---|---|
| schema.org classes that have an exact structural twin once names are ignored | 347 of 1,016 (34%) |
| Same measure across the 16 Conference ontologies | 0% to 44% |
| Disjointness rules | schema.org 1 pair, DCMI Terms 0, FOAF 4, Conference ontologies 0 to 407 |
| Share of schema.org rules inside the core reading | 24% |
| schema.org properties with more than one `domainIncludes` | 397 of 1,694 |
| Equivalence declarations among FOAF, schema.org and DCMI Terms | 19, of which 2 pairs are declared by both sides |
| FOAF declarations that point at `http://schema.org/` while the current file uses `https://schema.org/` | 3 of 3 |

Reference alignment (`ra1`, 21 pairs)

| Measure | Value |
|---|---|
| Correspondences | 305, all equivalences (259 between classes, 46 between properties) |
| Classes that have a counterpart in the other ontology, mean over pairs | 17.5% |
| Classes made unsatisfiable by the reference mappings | 0 |
| New subclass relations inside one ontology caused by the reference mappings | 54, in 13 of 21 pairs |
| Reference class mappings flagged when added last | 37 of 259 (14%), all by a new subclass relation |
| Same-name class pairs absent from the reference | 19 |
| Reference class mappings whose two names differ | 120 of 259 |

How often the merge check rejects a wrong class mapping

| Wrong mapping | Rejected |
|---|---|
| Random class, all reference mappings trusted | 1,080 of 1,253 (86%) |
| Random class, half of the reference trusted | 789 of 1,258 (63%) |
| Random class, nothing trusted | 0 of 1,255 (0%) |
| Parent of the true target | 150 of 185 (81%) |
| Child of the true target | 259 of 400 (65%) |
| Sibling of the true target | 291 of 549 (53%) |
| Same name, absent from the reference | 1 of 19 |

Rejection by an unsatisfiable class alone: 72% when both ontologies have at least 10 disjointness pairs, 28% when one has fewer, 0% when both have fewer.

Proposals

| Source of candidates | Precision | Recall | F1 |
|---|---|---|---|
| Equal names, 21 pairs | 0.88 | 0.54 | 0.667 |
| Equal names after the logic filter, 21 pairs | 0.885 | 0.533 | 0.665 |
| AI model, 4 pairs | 0.77 | 0.75 | 0.758 |

Of the 15 wrong AI proposals the logic filter caught 6. Of the 50 correct ones it flagged 11.

Each AI proposal file came from one run of Claude Sonnet as a Claude Code subagent. The run read two summary files written by `summarize.py` (class names, parents, comments, property domains and ranges) and nothing else. The prompt is in `ai/PROMPT.md`. The four pairs are `cmt-confOf`, `conference-ekaw`, `edas-iasted` and `iasted-sigkdd`.

Lean

| Statement in `Probes.lean` | Axioms |
|---|---|
| `verified_up_to_symmetry`: a verified mapping followed by any symmetry of the target is still verified | none |
| `swapped_also_verified`: buyer and seller swapped pass the same check | `propext` |
| `no_way_back`: once a layer sends two concepts to one, no mapping back separates them | none |
| `merge_forces_schema_disjointness`: bridging Person and Organization between FOAF and schema.org adds a disjointness rule to schema.org | `propext` |
| `schema_alone_allows_overlap`: schema.org alone has a model where the two overlap | none |
| `AxiomTrap.any_mapping_is_correct`: `2 + 2 = 5` follows once contradictory rules are declared as `axiom` | the declared axioms |

Kernel cost, schema.org subclass hierarchy (1,016 classes, 992 edges)

| File from `gen_lean_bench.py` | Facts | Tactic | Time | Axioms |
|---|---|---|---|---|
| `One.lean` | 2 | `decide +kernel` | 1.1 s | none |
| `Hundred.lean` | 100 | `decide +kernel` | 8.9 s | none |
| `All.lean` | 920 | `decide +kernel` | 65.6 s | none |
| `AllNative.lean` | 920 | `native_decide` | 0.9 s | one added by `native_decide` |

## Run it again

```sh
sh fetch.sh
python3 -m venv .venv && .venv/bin/pip install -r requirements.txt
.venv/bin/python -I analyze.py data results.json
.venv/bin/python -I analyze2.py data results2.json
.venv/bin/python -I foaf_sdo.py data
.venv/bin/python -I summarize.py data summaries
.venv/bin/python -I score_ai.py data ai
lean Probes.lean
.venv/bin/python -I gen_lean_bench.py data/schemaorg/schemaorg.nt bench
lean bench/All.lean
```

`analyze.py` and `analyze2.py` take about 40 seconds each. Random choices are seeded.

The ontology files are not committed. `fetch.sh` downloads them into `data/` and compares them with `SHA256SUMS`, the files used on 2026-12-12. schema.org publishes a moving "latest" file, so its checksum can differ later. Each source has its own license; check it before redistributing the files.

## Limits

- The reference alignment holds the majority opinion of three evaluators. A proposal counted as wrong here can still be defensible, for example `Person = Person` between `edas` and `iasted`.
- The AI proposals cover 4 of 21 pairs, one run each, and the model may have seen this public benchmark.
- The merge check ignores every rule outside the core reading, so it misses violations that need those rules.
- The merge check does not look for a new disjointness between two classes of one ontology. `Probes.lean` proves one such case between FOAF and schema.org, so the rejection rates above are lower bounds for a check that also covers it.
