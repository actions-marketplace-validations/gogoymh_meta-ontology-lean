# Changelog

All notable changes to this project will be documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.1.0/),
and this project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [Unreleased]

### Fixed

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
