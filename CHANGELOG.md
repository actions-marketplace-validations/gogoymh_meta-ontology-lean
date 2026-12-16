# Changelog

All notable changes to this project will be documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.1.0/),
and this project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [Unreleased]

### Changed

- Untrusted `same` candidates are no longer weakened in the order they arrive. They are taken provisionally, and a greedy hitting set over the conflict sets of the merge (each new rule, emptied class or contradiction names the mappings it rests on) weakens the fewest of them. Ties go to the weaker evidence, then a fixed hash. Every mapping set aside is retried as `same`, strongest evidence first, before it drops to the strongest relation that adds no rule. Verdicts no longer depend on the input order, and `report.json` gives `summary.new_rules_after_selection` (0 on all 21 OAEI pairs). Person, two-sided and trusted mappings are accepted first, as before.
- OAEI Conference `same` F1 rose from 0.571 to 0.587 (precision 0.873 → 0.865, recall 0.425 → 0.444, residual rate 0.0) under unchanged strict safety. `same_or_weakened` F1 rose from 0.828 to 0.833. `oaei.json` now records the strict-safety bound. Kept as `same` together, at most 127 of the 229 correct candidates add no rule, so no choice passes F1 0.658 and the 0.667 target (MOL-12) stays open.
- `bench/expansion_bench.py` reports `oaei_weakened` and no longer fixes the count of weakened reference pairs at 111.

### Fixed

- `cert-verify --workspace` rejects top-level fields the rebuilt certificate lacks (`approved_by`, `valid`, `source_checked`), and compares `level` everywhere except a proof's own `proofs[].level`.
- `cert-verify` now rejects a recomputed-hash forgery and a workspace that changed after certification: the certificate hash is SHA-256, the verifier rebuilds the body from `--workspace`, and `cert_entry_sound` covers the proof check.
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
