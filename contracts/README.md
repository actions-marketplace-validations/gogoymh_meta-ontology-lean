# Contract copies

Copies taken from the two sibling projects, used by the contract tests
(`lake test`, suite `contracts`). They are Apache-2.0 licensed; the full license text is
in [`LICENSE-APACHE-2.0`](LICENSE-APACHE-2.0). This repository's own code is MIT.

| File | Source | Commit | What it is |
|---|---|---|---|
| `ontology-anything/property_graph.example.json` | [Ontology Anything](https://github.com/gogoymh/ontology-anything) `tests/fixtures/property_graph/example.json` | `af2d8eea94bd2378c3c48dc0f30d0337af350494` | A `property_graph` output (contract `ontology-anything-property-graph` 1.2) |
| `ontology-anything/different_from.example.json` | [Ontology Anything](https://github.com/gogoymh/ontology-anything) `extract people.csv --schema people.ttl --offline -m strict -f property_graph`, with the PEOPLE schema of `tests/trilogy_schemas.rs` | `e645e097` | A `property_graph` output (contract 1.2) whose schema carries a `different_from` constraint |
| `auto-ontology-mcp/tool_schemas.json` | [auto-ontology-mcp](https://github.com/gogoymh/auto-ontology-mcp) 0.8.0, the live tool list of `build_server()` | `c28e01b89eebfbc89f68d12a41b56e27f789b53d` | Argument schemas of `save_concept`, `set_relationship`, and `apply_lean_mappings` |

Notice: Ontology Anything, Copyright its authors, licensed under the Apache License,
Version 2.0. auto-ontology-mcp, Copyright its authors, licensed under the Apache License,
Version 2.0. The files above are unmodified copies, except that `tool_schemas.json` keeps
only the three tools this project writes to.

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
listed under `skipped` otherwise. `demo/trilogy/names-1.1/` holds a 1.1 working
folder built from a real 1.0 run and its `auto_ontology_mcp` output.

## Contract 1.2 of `property_graph`

The copy above is 1.2. From 1.2, each element of `held[]` also names both ends of
the relation it holds back:

| Field | Meaning |
|---|---|
| `source_name`, `target_name` | the names of the two ends, as written in the input |
| `source_type`, `target_type` | the entity types of the two ends |
| `source_id`, `target_id` | the ids of the ends that are in `entities`; absent otherwise |

Every 1.1 field is unchanged, so this project reads a 1.2 output as it reads 1.1.

## `different_from` constraint

From Ontology Anything e645e097, `owl:differentFrom` and `owl:AllDifferent` in a
`--schema` become one element of `schema.constraints[]`:

```json
{"kind": "different_from", "target": "Person", "params": {"members": ["Alex Chen", "Chen"]}}
```

`target` is an entity type and `members` are names Ontology Anything never merges,
compared by name form (case, white space and punctuation do not count). This project
reads it as a `diffInd` rule for every pair of members. A member is the individual of
each entity of `target` or a subtype with that name; a member with no entity is a named
individual of `target`. `export --to ontology-anything` writes the constraint back.

Ontology Anything 18e18a7a (OA-175) keeps a byte-for-byte copy of this file at
`tests/fixtures/property_graph/different_from.json` and tests it in
`tests/property_graph_contract.rs`.

The copy above was made from `people.csv` (`name`, `Alex Chen`, `Chen`) and this `people.ttl`:

```turtle
:Person a owl:Class .
:name a owl:DatatypeProperty ; rdfs:domain :Person ; rdfs:range xsd:string .
:Person owl:hasKey ( :name ) .
:Alex a :Person ; rdfs:label "Alex Chen" .
:Chen a :Person ; rdfs:label "Chen" .
:Alex owl:differentFrom :Chen .
[] a owl:AllDifferent ; owl:distinctMembers ( :Alex :Chen ) .
:Ghost owl:differentFrom :Alex .
```

To refresh: copy the fixture from an Ontology Anything checkout, and rerun the snippet
in `scripts/contracts.sh` with the Python of an auto-ontology-mcp checkout.
