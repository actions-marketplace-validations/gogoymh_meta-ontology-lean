# Contract copies

Copies taken from the two sibling projects, used by the contract tests
(`lake test`, suite `contracts`). They are Apache-2.0 licensed; the full license text is
in [`LICENSE-APACHE-2.0`](LICENSE-APACHE-2.0). This repository's own code is MIT.

| File | Source | Commit | What it is |
|---|---|---|---|
| `ontology-anything/property_graph.example.json` | [Ontology Anything](https://github.com/gogoymh/ontology-anything) `tests/fixtures/property_graph/example.json` | `8843e593d4a72c55ad0e87abf142e051394475de` | A `property_graph` output (contract `ontology-anything-property-graph` 1.0) |
| `auto-ontology-mcp/tool_schemas.json` | [auto-ontology-mcp](https://github.com/gogoymh/auto-ontology-mcp) 0.7.0, the live tool list of `build_server()` | `19bf2acc98cd5ecc785cbe6d7e833688ccbabb0d` | Argument schemas of `save_concept` and `set_relationship` |

Notice: Ontology Anything, Copyright its authors, licensed under the Apache License,
Version 2.0. auto-ontology-mcp, Copyright its authors, licensed under the Apache License,
Version 2.0. The files above are unmodified copies, except that `tool_schemas.json` keeps
only the two tools this project writes to.

To refresh: copy the fixture from an Ontology Anything checkout, and rerun the snippet
in `scripts/contracts.sh` with the Python of an auto-ontology-mcp checkout.
