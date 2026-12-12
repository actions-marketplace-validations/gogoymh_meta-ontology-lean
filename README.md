# Meta Ontology Lean

> [!NOTE]
> In preparation. The library does not exist yet. This repository holds the design document and the measurements behind it.

Different groups often use the same word for different things. Each group can have its own ontology, written in its own schema language, yet nothing tells them where their definitions agree and where they differ.

Meta Ontology Lean places a shared layer above ontologies of any schema structure, so that all of them can be connected through it. AI agents propose the mappings, and [Lean 4](https://lean-lang.org/) checks them: whether a mapping breaks a rule on either side, whether the merged ontologies contradict each other, and whether every ontology is reachable from the others. People are asked only where neither logic nor data can settle the answer.

## Three projects, one loop

| Project | What it does |
|---|---|
| [Ontology Anything](https://github.com/gogoymh/ontology-anything) | Turns one group's data into an ontology: a schema, facts, and the source of every fact |
| [auto-ontology-mcp](https://github.com/gogoymh/auto-ontology-mcp) | Keeps ontologies and facts in a store that an AI assistant queries with SQL and search |
| Meta Ontology Lean | Checks the mappings that connect the groups' ontologies |

Each group's data becomes an ontology in Ontology Anything. Meta Ontology Lean checks how those ontologies map to each other. The checked mappings go into auto-ontology-mcp, where a question asked in one group's words can be answered from another group's data.

## Status

In preparation. The plan is written in [`docs/prd`](docs/prd) (Korean). The measurements it cites, with scripts to run them again, are in [`experiments`](experiments). Code, a demo and usage instructions will follow.

## License

[MIT](LICENSE)
