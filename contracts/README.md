# Contract copies

Copies taken from the two sibling projects, used by the contract tests
(`lake test`, suite `contracts`). They are Apache-2.0 licensed; the full license text is
in [`LICENSE-APACHE-2.0`](LICENSE-APACHE-2.0). This repository's own code is MIT.

| File | Source | Commit | What it is |
|---|---|---|---|
| `ontology-anything/property_graph.example.json` | [Ontology Anything](https://github.com/gogoymh/ontology-anything) `tests/fixtures/property_graph/example.json` | `7bd5eb120101495e610859db9c557a3da4cc6175` | A `property_graph` output (contract `ontology-anything-property-graph` 1.5) |
| `ontology-anything/self.example.json` | [Ontology Anything](https://github.com/gogoymh/ontology-anything) `extract ... -f property_graph` output, added in MOL-147 (`e69ebc0`) | not recorded | A `property_graph` output (contract 1.5) with `reflexive`, `self`, `self_rev` and `inverse_of` constraints and a relation type whose `subclass_of` is `_aux:inv:KNOWS` |
| `ontology-anything/different_from.example.json` | [Ontology Anything](https://github.com/gogoymh/ontology-anything) `extract people.csv --schema people.ttl --offline -m strict -f property_graph`, with the PEOPLE schema of `tests/trilogy_schemas.rs` | `e645e097` | A `property_graph` output (contract 1.2) whose schema carries a `different_from` constraint |
| `ontology-anything/relation_characteristics.example.json` | [Ontology Anything](https://github.com/gogoymh/ontology-anything) `extract kin.txt --schema kin.yaml --strategy kin_plugin.py -f property_graph` (see Contract 1.3 below) | `4f80d7d4` | A `property_graph` output (contract 1.3) with every relation characteristic kind and a relation `disjoint_with` |
| `ontology-anything/fact_status.example.json` | [Ontology Anything](https://github.com/gogoymh/ontology-anything) `extract current_only.txt --schema current_only.schema.yaml --strategy current_only_plugin.py -f property_graph`, the files of `tests/fixtures/property_graph/` | `4f80d7d4` | A `property_graph` output (contract 1.3) with a `superseded` relation and a `retracted` entity |
| `../bench/oa-loss/run/` (all files) | [Ontology Anything](https://github.com/gogoymh/ontology-anything) `extract loss.txt --schema loss.schema.yaml --strategy loss_plugin.py -m strict -f <format> --loss-report`, for `property_graph`, `turtle`, `json_ld` and `neo4j_csv`, over the input in `bench/oa-loss/input/` (this repository's, MIT); written by `python3 bench/oa_loss.py make` | `54bdeea620960f87225f2f333e4e6a81e3d9fc94` | One run's outputs of one IR and the `loss_report` each format printed (`loss_report/<format>.json`), checked by `meta-ontology oa-loss` (see below) |
| `auto-ontology-mcp/tool_schemas.json` | [auto-ontology-mcp](https://github.com/gogoymh/auto-ontology-mcp) 0.9.0, the live tool list of `build_server()` | `a3d43aad1999ce27355b45c7e03e3e398b7f1a3c` | Argument schemas of `save_concept`, `set_relationship`, and `apply_lean_mappings` (unchanged since `2ec1c05e`) |
| `auto-ontology-mcp/export_ontology.v1.relational.json` | [auto-ontology-mcp](https://github.com/gogoymh/auto-ontology-mcp) `tests/data/trilogy/export_ontology.v1.relational.json` | `a3d43aad1999ce27355b45c7e03e3e398b7f1a3c` | An `export_ontology` document (`format: auto-ontology-mcp/v1`) of a relational store, read by `check` as an ontology (III->II) |
| `auto-ontology-mcp/export_ontology.v1.schema.json` | [auto-ontology-mcp](https://github.com/gogoymh/auto-ontology-mcp) `src/auto_ontology_mcp/schemas/export_ontology.v1.schema.json` | `a3d43aad1999ce27355b45c7e03e3e398b7f1a3c` | The JSON Schema of `auto-ontology-mcp/v1` (adding keys keeps v1; any other change is v2) |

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

From 1.2, each element of `held[]` also names both ends of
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

## Contract 1.3 of `property_graph`

The relation characteristics and fact status copies are 1.3 outputs, written by Ontology Anything itself (no hand
edit) with offline plugin strategies, so no model was called.

**Fact status.** An element of `entities[]` or `relations[]` may carry `status`
(`"superseded"`: a later fact corrected it; `"retracted"`: withdrawn) and
`retracted_reason`. This project leaves such facts out of every check (closed-world
constraints, cardinality, keys, fact conflicts, `different_from` members), drops the
relations whose end is such an entity, and counts what it left out per ontology in
`retired_facts` of `report.json` (`entities`, `relations`, `relations_with_retired_end`)
and in the log. An output without `status` reads exactly as before. In
`fact_status.example.json`, order A-17's `many_to_one` PLACED_BY edge to Ann Park is
superseded and order B-02 is retracted: 0 constraint violations; with the status fields
removed, 1.

**Relation characteristics** (OA-216), elements of `schema.constraints[]` whose target
is a relation type, with the kind spelled as Ontology Anything parses it (case and `-`
do not count):

| Kind (aliases) | Read as |
|---|---|
| `symmetric` | `symm` |
| `transitive` | `trans` |
| `inverse_of` (`inverse`, `inverseOf`, `inverse_relation`), `params.relation` | `inv` |
| `asymmetric` | `irrefl`, plus an internal inverse `q` with `inv q p` and `disjProp p q`; in the closed-world check, no subject's inverse values meet its values |
| `property_chain` (`chain`), `params.chain` of 1 or more relations | `subProp` for one link, `chain` for two, internal `_aux:chain:` links for three or more |

`relation_types[i].disjoint_with` is read as `disjProp` and checked in the closed world
(`sh:disjoint`). A relation type with `cardinality` `one_to_one` or `one_to_many` gets an
internal inverse with at most one value per target (`maxCard`). A name that is not a
relation type of the schema stays an `unread` line with the reason. `export --to
ontology-anything` writes all of these back, and Ontology Anything 4f80d7d4 reads the
exported schema with every rule and no schema warning.

`relation_characteristics.example.json` was made from a text naming four facts
(`Ada is a child of Ben. Ben is a parent of Ada. Ada knows Cleo. Ben is an ancestor of
Ada.`), a plugin that returns them, and this `kin.yaml`:

```yaml
entity_types:
  - name: Person
    keys: [name]
    properties:
      name: {type: string, required: true}
relation_types:
  - {name: KNOWS, source: Person, target: Person}
  - {name: ANCESTOR_OF, source: Person, target: Person}
  - {name: HAS_PARENT, source: Person, target: Person, disjoint_with: [HAS_SPOUSE]}
  - {name: HAS_CHILD, source: Person, target: Person}
  - {name: HAS_BROTHER, source: Person, target: Person}
  - {name: HAS_SPOUSE, source: Person, target: Person}
  - {name: HAS_UNCLE, source: Person, target: Person}
  - {name: HAS_GREAT_UNCLE, source: Person, target: Person}
constraints:
  - {kind: inverse_of, target: HAS_PARENT, params: {relation: HAS_CHILD}}
  - {kind: symmetric, target: KNOWS}
  - {kind: transitive, target: ANCESTOR_OF}
  - {kind: asymmetric, target: HAS_PARENT}
  - {kind: property_chain, target: HAS_UNCLE, params: {chain: [HAS_PARENT, HAS_BROTHER]}}
  - {kind: chain, target: HAS_GREAT_UNCLE, params: {chain: [HAS_PARENT, HAS_PARENT, HAS_BROTHER]}}
```

## The `loss_report` run (MOL-122)

`bench/oa-loss/run/` is what Ontology Anything `54bdeea620960f87225f2f333e4e6a81e3d9fc94`
wrote, unmodified, built with `CARGO_TARGET_DIR` outside its checkout; `SOURCE.json`
records the commit and the four commands. The input (`bench/oa-loss/input/`: a schema
with entity and relation inheritance, disjoint classes and relations, the five relation
characteristics, a temporal qualifier, a superseded relation, a retracted entity and a
held fact, and an offline plugin that returns the facts) belongs to this repository.
`loss_report/<format>.json` is the JSON line Ontology Anything printed to standard error
with `--loss-report`. To refresh, build Ontology Anything and run
`python3 bench/oa_loss.py make --oa <binary> --out bench/oa-loss/run --commit <sha>`,
then `sh scripts/check-oa-loss.sh --write`.

