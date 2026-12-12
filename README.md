# Meta Ontology Lean

> [!NOTE]
> In preparation. The library does not exist yet. This repository holds the design document and the measurements behind it.

Different groups often use the same word for different things. Each group can have its own ontology, written in its own schema language, yet nothing tells them where their definitions agree and where they differ.

Meta Ontology Lean places a shared layer above ontologies of any schema structure, so that all of them can be connected through it. AI agents propose the mappings, and [Lean 4](https://lean-lang.org/) checks them: whether a mapping breaks a rule on either side, whether the merged ontologies contradict each other, and whether every ontology is reachable from the others. People are asked only where neither logic nor data can settle the answer.

It is meant to work with [Ontology Anything](https://github.com/gogoymh/ontology-anything), which turns one group's data into an ontology.

## Status

In preparation. The plan is written in [`docs/prd`](docs/prd) (Korean). The measurements it cites, with scripts to run them again, are in [`experiments`](experiments/2026-12-12-probes). Code, a demo and usage instructions will follow.
