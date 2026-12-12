# Three projects end to end, 2026-12-12

Meta Ontology Lean is planned as the third part of a set with [Ontology Anything](https://github.com/gogoymh/ontology-anything) and [auto-ontology-mcp](https://github.com/gogoymh/auto-ontology-mcp). This run checks what passes between them today, before any library code exists here. The PRD in `docs/prd/` cites these results.

One small table (4 rows: person, role, project, language, organization) is described by two groups. Group A uses the schema shipped with Ontology Anything (`Person`, `Project`, `Organization`). Group B renames the columns and uses `group-b.schema.yaml` (`Staff`, `Employee`, `Product`, `Team`, with `iri`, `same_as`, `subclass_of`, cardinality, an enum and two constraints).

Versions: Ontology Anything at commit `3ce76441`, built from source; auto-ontology-mcp 0.7.0 at commit `19bf2ac`; Lean 4.36.0. No model was called: Ontology Anything ran with `--offline`.

## Results

The full output is in `results.txt`. The two `property_graph` outputs are kept in `outputs/`.

From Ontology Anything to auto-ontology-mcp

| Check | Result |
|---|---|
| Tool argument schemas of auto-ontology-mcp equal to the copies kept in Ontology Anything | 5 of 5 |
| Calls accepted when both groups' `auto_ontology_mcp` outputs are loaded into one store | `define_entity` 7 of 7, `add_records` 6 of 6, `save_concept` 22 of 22 |
| Links between the two groups' tables after loading | 0 |
| A query joining `persons` and `employees` on `name` | 4 rows, with the warning that the join is not a relationship in the ontology |
| `save_concept` with `Person same_as Employee` | stored as a typed relation |
| `set_relationship` adding that join | accepted; the server itself measured containment 1.0 and cardinality one-to-one |
| The same query validated again | no warning |

What Ontology Anything output carries for a mapping checker

| Check | Result |
|---|---|
| Schema detail in `property_graph` (group B) | all of it: `iri` 2, `same_as` 1, `subclass_of` 1, cardinality 3, constraints 2, enum 1, keys 4 |
| Schema detail in `json_ld` | classes, domain, range, `subClassOf` and `equivalentClass` as RDF terms; cardinality, constraints and keys only inside a JSON string |
| Schema detail in `turtle` | none; facts only |
| A statement `json_ld` makes about a public term | `https://schema.org/Person rdfs:subClassOf Staff`, from `iri` on `Employee` plus `subclass_of: Staff` |
| Same id for the same thing in both groups | 0 of 11; the id hashes the type name with the key |
| Type pairs where shared key values agree with the intended mapping | 12 of 12 |
| Lean core reads `property_graph` JSON directly (`ReadOA.lean`) | yes, with `Lean.Data.Json`, no other library |

What a schema loses on the way

| Path | Kept | Lost |
|---|---|---|
| Ontology Anything, then auto-ontology-mcp, then back as `--schema` | entity types 7 of 7, keys | relation types 6 to 0, cardinality 3 to 0, constraints 2 to 0, `subclass_of` 1 to 0, `iri` and `same_as` 3 to 0, enum 1 to 0 |
| An OWL file (`owl-schema.ttl`) read as `--schema` | 5 classes, 2 subclass links, 2 relations, a functional property as many-to-one | 2 `owl:disjointWith`, `owl:equivalentClass`, `owl:inverseOf` and a class defined by a restriction, with no warning |

## Rerun with a newer Ontology Anything

Ontology Anything was merged again on the same day (`fd83951f`). The same script was run against it. Its output and the two `property_graph` outputs are in `rerun-fd83951f/`. The results above hold, with these differences:

| Check | `3ce76441` | `fd83951f` |
|---|---|---|
| Contract version in the `auto_ontology_mcp` output | 1.0 | 1.1; the same 35 calls are accepted |
| `iri` values in group B's `property_graph` | 2 | 3; `Product` now has `https://schema.org/Product` |
| `iri` and `same_as` after the trip through auto-ontology-mcp | 3 to 0 | 3 to 3; the three declarations of group B are still lost, and `Organization`, `Person` and `Product` were filled again by name |

Ontology Anything now fills `iri` from a built-in table of common type names. In group A it filled `Person`, `Organization` and the relation `WORKS_AT`. In group B it filled `Product` and the relation `MEMBER_OF`. `Project` in group A holds the same four things as `Product` in group B and got no `iri`. The output does not say which `iri` values the user wrote and which the table filled.

The statement about `https://schema.org/Person` is still made, and the OWL file still loses the same rules without a warning.

auto-ontology-mcp 0.7.0 also accepted `save_concept` with each of the four relation names this project will write: `same_as`, `is_a`, `overlaps` and `disjoint_with`.

## Run it again

```sh
sh run.sh <ontology-anything binary> <ontology-anything checkout> <python of an auto-ontology-mcp checkout> <python with rdflib> <empty work dir>
```

`run.sh` copies the example table from the Ontology Anything checkout, extracts both groups in four formats, loads them into a scratch auto-ontology-mcp home inside the work dir, and prints the checks. It needs `lean` on the `PATH`.

## Limits

- The two groups describe the same four rows, so the overlap of key values is as clean as it can be. Real groups hold different, partly overlapping data.
- Only table input was used, so the extraction made no model call and no mistake. Facts from prose come with errors that this run does not see.
- Each tool was called the way an agent would call it over MCP, in one process, without a network client.
