# Changelog

All notable changes to this project will be documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.1.0/),
and this project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [Unreleased]

### Added

- `check` logs one English line per step, `[meta-ontology] time: <step> <ms> ms`, with what the step produced: read, context (each ontology alone), candidates, selection, minimal weakening, power, schema review, items, kernel, report.
- Four OBO Foundry ontologies in the public-ontology benchmark: BFO 2019-08-26, RO 2026-09-04, IAO 2026-03-30 and PATO-base 2026-10-01, pinned by `bench/fetch.sh` (CC BY 4.0, not redistributed, SHA-256 in `bench/SHA256SUMS`). `wild.json` now covers 21 ontologies and 3,845 classes: 12,509 of 12,509 HermiT subclass pairs, 0 missed, 0 extra, empty classes agree. RO has 11 unread rules (subproperty of an expression, asymmetry, a range expression, restrictions on external classes).
- `bench/run.py --only scale` writes `scale.json`: the Cell Ontology base file (CL-base 2026-11-13, 5,701 terms, 21,100 rules) checked alone with `--no-kernel`, its peak memory, and its hierarchy against HermiT (45,157 of 45,157 pairs, 0 missed, 0 extra). It also compares `bench-tool classes` on CL and the 21 public ontologies with `bench/scale-baseline.json`, recorded on the engine before this speed work (`0a0b134`): all 22 are byte-identical.
- HermiT results in the benchmarks are cached in `bench/data/hermit-cache/` by file hash, so a rerun does not classify again.

- Property chains and disjoint properties are rules: `Rule.chain p q r` (a `q` value of a `p` value is an `r` value, OWL `propertyChainAxiom`) and `Rule.disjProp p q` (no pair is linked by both). The judge, the model checker, proof certificates (`Step.chain`, `Proof.clashDisjProp`), the KB engine, the prover, the model finder and `cert-verify` handle both. All four OWL readers (RDF, Functional, OWL/XML, Manchester) read them. A chain of three or more properties is split from the right into two-property chains through new internal properties. `owl:AsymmetricProperty` is read as irreflexive and stays listed as partly read.
- Two new theorems in `Theorems.lean`: `chain_sound` (the judge's chain step holds in every model; every `proved` verdict on rules with chains is sound) and `fresh_class_conservative` (naming an unnamed class expression with a new class, tied to it both ways, changes no claim without that class; instances for `hasValue` and `someValuesFrom` definitions). `scripts/audit.sh` now audits 12 theorems: 0 `sorry`, 0 declared axioms, standard axioms only.
- External terms: an IRI of another vocabulary that an ontology's rules name (a range, a union member, a key, a value property) is read with only what this ontology says about it, and one IRI is one term across ontologies. External terms are not mapping candidates and do not count as the ontology's terms. `report.json` gives `external_terms` per ontology, and `report.md` shows it in the *Reading* table.
- Unnamed class expressions inside restrictions, unions, domains, ranges and `disjointWith` get new internal names (`_aux:`) tied both ways. Internal names never appear among report terms, mapping candidates or question targets.
- `bench/results/owl2dl.json` has an 11th case, `property_chain` (2- and 3-property chains, `propertyDisjointWith`), matching HermiT 11 of 11 with the empty class kernel-proved. `bench/mutants.json` has 9 new faults in the chain and disjoint-property code (29 in all, 29 caught).

- The `property_graph` reader turns Ontology Anything's `different_from` constraint (OA e645e097) into a `diffInd` rule for every pair of members. A member is the individual of each entity of the target type or a subtype with the same name form, or a named individual of that type when no entity has the name. `required` becomes `minCard 1`, a `cardinality` constraint counts as the relation's `cardinality` field, and `relation_count` with direction `out` becomes `minCard`/`maxCard`. `enum`, `range`, `pattern`, incoming and class-qualified `relation_count`, and a `different_from` with an unknown target or fewer than two distinct members stay in `unread` with the reason.
- When the data makes two `different_from` members one thing, the ontology is reported as contradicting itself (same key value), or a cross-ontology fact conflict on a single-valued relation is proved on this data instead of under the unique-name assumption.
- `export --to ontology-anything` writes `constraints` back: `different_from` per class from `diffInd` rules, `unique` from keys, and `irreflexive` from irreflexive relations, and emits every entity type a constraint names. Ontology Anything e645e097 loads the exported schema as `--schema` with no warning.
- Contract copy `contracts/ontology-anything/different_from.example.json`, a real Ontology Anything e645e097 output.

### Changed

- Checking a large ontology is about 60 times faster with the same results. CL-base took 302 s and now takes about 5 s (peak memory 190 MB, was 189 MB). The universal atoms of a KB are computed once per rule set instead of on every closure, reverse existential rules are looked up through an index of their fillers instead of a scan per value, and the classes of an ontology are closed alone in parallel tasks. The slowest `check` in `wild.json` fell from 7.0 s to under 3 s.
- `wild.json` compares the triples read from each file with rdflib's through blank-node colour refinement and a checked pairing, falling back to rdflib's exact test only when that fails. rdflib's test alone did not finish on PATO in minutes.
- HermiT reads the facet names of datatype restrictions (`xsd:minInclusive` and the other OWL 2 facets) instead of `rdfs:Literal`. RO's restriction on `xsd:short` made HermiT stop with an error before.
- Unread rules in the 17 public ontologies of `wild.json` fell from 306 to 3, with 0 missed and 0 extra pairs against HermiT (1,258 of 1,258). The 3 left are datatype facets in `time` (`generalDay`, `generalMonth`, `generalYear`), listed as partly read. The ontologies name 80 external terms in all.
- `bench/run.py` times `check` and HermiT only after a worker slot is free. Before, the wait for a slot was counted, which made `max_check_seconds` 92.77 s for `wild` and 55.9 s for `formats`.

- Untrusted `same` candidates are no longer weakened in the order they arrive. They are taken provisionally, and a greedy hitting set over the conflict sets of the merge (each new rule, emptied class or contradiction names the mappings it rests on) weakens the fewest of them. Ties go to the weaker evidence, then a fixed hash. Every mapping set aside is retried as `same`, strongest evidence first, before it drops to the strongest relation that adds no rule. Verdicts no longer depend on the input order, and `report.json` gives `summary.new_rules_after_selection` (0 on all 21 OAEI pairs). Person, two-sided and trusted mappings are accepted first, as before.
- OAEI Conference `same` F1 rose from 0.571 to 0.587 (precision 0.873 → 0.865, recall 0.425 → 0.444, residual rate 0.0) under unchanged strict safety. `same_or_weakened` F1 rose from 0.828 to 0.833. `oaei.json` now records the strict-safety bound. Kept as `same` together, at most 127 of the 229 correct candidates add no rule, so no choice passes F1 0.658 and the 0.667 target (MOL-12) stays open.
- `bench/expansion_bench.py` reports `oaei_weakened` and no longer fixes the count of weakened reference pairs at 111.

### Fixed

- `cert-verify` now rejects a recomputed-hash forgery and a workspace that changed after certification: the certificate hash is SHA-256, the verifier rebuilds the body from `--workspace`, and `cert_entry_sound` covers the proof check.
- `cert-verify --workspace` rejects a top-level field the rebuilt certificate does not have (such as `approved_by` or `valid`) and a `level` added outside `proofs[]`. A proof entry may only use the shared workspace rules and its own rules, not another entry's local assumptions.
- Random OWL restriction closure (seed 20261216) misses 2 of 230 consistent ontologies (0.87%) with 0 false positives, down from 217 of 2,766 (7.8%) at `2c91de9`.

## [0.1.0] - 2026-12-13

### Added

- Pure Lean 4.36.0 rule model and decision procedure with no Mathlib dependency and no external reasoner, backed by eight proved theorems (`proved_sound`, `refuted_sound`, `core_decided`, `preserve_comp`, `verified_symmetry`, `no_way_back`, `question_transfer`, `witness_consistent`) with no `sorry`, no declared axioms, and no `native_decide`.
- Ten built-in pure-Lean schema and ontology readers for N-Triples, Turtle, RDF/XML, JSON-LD, OWL/XML, OWL 2 Functional-Style Syntax, Manchester OWL Syntax, SQL DDL, JSON Schema, and Ontology Anything `property_graph` files, reporting unsupported constructs under `unread` and unreadable files under `unread_files`.
- Mapping verification that collects candidates from declarations, shared data keys, AI proposals, and shared names, checks them in a fixed order, detects mappings that add unstated rules to an ontology (weakening them to the strongest safe relation), and measures check power against wrong substitute targets.
- Kernel-checked proof output in `proofs/Proofs.lean` using `decide +kernel` for every proved item, falling back to `execution check` when Lean is not available or `--no-kernel` is passed.
- Schema review (`schema_review`) for held `schema_violation` facts and optional shadow relations, reporting broken rules and blind spots with source quotes and writing revised schemas (`out/schema/<ontology>.json`) when breaking facts outnumber accepted ones.
- Baseline change detection (`--baseline`) using per-mapping evidence hashes to preserve prior mappings and report verdict changes with their causes.
- Ontology Trilogy integration that reads Ontology Anything `property_graph` outputs directly and exports checked mappings for Auto Ontology MCP (`save_concept` and `set_relationship`) via `meta-ontology export --to auto-ontology-mcp`.
