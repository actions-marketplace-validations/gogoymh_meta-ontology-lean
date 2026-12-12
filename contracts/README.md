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

## Contract 1.1 of `property_graph`

From `meta.contract_version` 1.1, each element of `schema.entity_types[]` may
carry the names auto-ontology-mcp stores the type under, as Ontology Anything's
`auto_ontology_mcp` output writes them:

```json
"auto_ontology_mcp": {"table": "entity_9fb47775s", "columns": {"name": "name", "직함": "col_f4d600b7"}}
```

| Field | Meaning |
|---|---|
| `auto_ontology_mcp.table` | the table of the type |
| `auto_ontology_mcp.columns` | the column of each property, by property name |

`export` uses them for the joins of `set_relationship`. A 1.0 output has no such
field; then a join is made by rule only where the rule gives the exact name, and
listed under `skipped` otherwise. The copy above is still 1.0; it is refreshed
once Ontology Anything ships a 1.1 example. `demo/trilogy/names-1.1/` holds a
1.1 working folder built from a real 1.0 run and its `auto_ontology_mcp` output.

To refresh: copy the fixture from an Ontology Anything checkout, and rerun the snippet
in `scripts/contracts.sh` with the Python of an auto-ontology-mcp checkout.
