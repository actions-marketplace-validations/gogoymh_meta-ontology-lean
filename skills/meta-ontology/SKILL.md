---
name: meta-ontology
description: Connect ontologies of different groups through checked mappings. Use when two or more ontologies (RDFS/OWL, schema.org style, or Ontology Anything property_graph output) must be linked, when a mapping file needs checking, or when checked mappings should go into auto-ontology-mcp.
---

# Meta Ontology: propose, check, export

You propose mappings. `meta-ontology check` decides which ones hold, using rules
read from the ontologies and the data. You never edit what it checks or how.

## 1. Lay out the working folder

```
work/
  ontologies/<name>/     one folder per ontology: N-Triples, Turtle, RDF/XML, JSON-LD, OWL/XML,
                         OWL 2 Functional Syntax, Manchester OWL Syntax, SQL DDL, JSON Schema,
                         an Ontology Anything property_graph JSON, or ontology.json
                         {"title","version","files":[...]}; the content tells the format
  layers/<layer>/*.json  shared concepts: {"authority":{"source","quote","version"},
                         "concepts":[{"name","description","broader":[...],"authority":{...}}],
                         "disjoint":[["A","B"]], "mappings":[...]}
  mappings/*.json        your proposals
  decisions/*.json       human decisions, or AI evidence-backed cases (`"by": "ai"`) (optional)
```

Put published ontology or schema files in as they are; no conversion is needed.
N-Triples, Turtle, RDF/XML, JSON-LD, OWL/XML (`.owx`), OWL 2 Functional-Style
Syntax (`.ofn`), Manchester OWL Syntax (`.omn`), SQL DDL (`.sql`), JSON Schema,
and `property_graph` JSON are all detected by content and read directly. A file
`check` cannot read is listed under `unread_files` in `out/report.json` and on
standard error; if no file of a folder can be read, `check` exits with code 2
and names the files.

If the facts live only in an auto-ontology-mcp store, query each table's key
values and write them as `ontologies/<name>/cases.json`:
`{"cases": [{"type": "Person", "key": "Alex Chen"}]}`. Cases are compared by key
value, never by id.

## 2. Propose mappings

Read the class and property names, descriptions and parents of both sides. Write
`mappings/<pair>.json`:

```json
{"by": "ai", "mappings": [
  {"from": "a:Person", "to": "b:Employee", "relation": "same", "confidence": 0.9, "reason": "both: a person on the payroll"}
]}
```

- `relation` is one of `same`, `narrower`, `broader`, `overlaps`, `disjoint`.
- `confidence` is your belief from names and definitions, 0 to 1. It only orders
  candidates; it never makes one pass.
- Propose what you believe, including the doubtful ones with low confidence. Do
  not drop a candidate because it might fail: failing is the check's job.
- Keep the file once measured. Never rewrite proposals to fit a report.

## 3. Check

```sh
lake exe meta-ontology check work --out out
```

Read `out/report.md` from the top: connection rate, residual rate, then conflicts
and residual items. Exit code 1 means there is a conflict. Exit code 2 means an
input error, told in one line on standard error: a missing file, a mapping or
decision file that is not valid JSON, a decision naming a term no ontology
defines, or a folder without ontologies. Fix the input and run again. Parts of an
ontology file that cannot be read do not stop the check; they are listed under
"unread" in the report, and proposal lines naming unknown terms under "warnings".

Cases that break a constraint of their own source (a SHACL shape in an RDF file,
an Ontology Anything `required` property, a single-valued relation) are listed
under `constraint_violations` in `out/report.json` (`kind`, `focus`, `path`,
`value`, `rule_source`, `file`, `level`, and `witness`: the shape, the focus
node's position, the break's position and the `fact` that carries the value)
and in the *Constraint violations* section of `out/report.md`. With Lean
installed, `closed_world` in `report.json` says per source that the kernel
proved the whole list (`level: kernel proof`). They do not change the exit
code: fix the data, or the constraint, at its source.

| Status | Meaning | What you do |
|---|---|---|
| match | same, all checks passed, check power above 0 | nothing |
| difference | linked with a weaker relation, or a person's decision adds a rule | read the rules; nothing to do unless they look wrong |
| conflict | a declared or decided relation is refuted | report it to the owner of the declaration, with the case and the rules |
| unconfirmed | no evidence, or check power 0 | add data or a trusted mapping if you have one |
| discarded | your proposal was refuted | nothing; it does not count as a conflict |
| residual | logic and evidence cannot decide (symmetric, or data and definitions disagree) | look up a real source quote or store record and submit an evidence-backed case in `decisions/`, or ask a person |

## 4. Settle residual items and policy conflicts

### Resolving residual items as an AI agent

When settling a `residual` item (or investigating a `conflict`) on behalf of a
person, do not declare arbitrary `mappings` in `decisions/`. Any mapping with
`"by": "ai"` in `decisions/*.json` is rejected rather than promoted to the
trusted context, and recorded under `rejected_ai_decisions` in `out/report.json`
and `out/report.md`. Put unverified mapping candidates in `mappings/` instead.

To resolve a `residual` item, look up an actual instance in the source documents
or the `auto-ontology-mcp` / database store, and submit an evidence-backed case
in `decisions/<name>.json` with `"by": "ai"`. Every AI case must carry either:

- Original document evidence: non-empty `"quote"` and `"source"`, or
- Store record evidence: non-empty `"record_key"` and `"table"`.

Example with a document quote:

```json
{
  "by": "ai",
  "cases": [
    {
      "id": "deal-1-buyer",
      "in": ["a:Buyer", "b:SideTwo"],
      "quote": "Acme Corp acted as Buyer (SideTwo) in Deal 1.",
      "source": "contracts/deal-1.pdf#page=2"
    }
  ]
}
```

Example with a database / store record:

```json
{
  "by": "ai",
  "cases": [
    {
      "id": "deal-2-buyer",
      "in": ["a:Buyer", "b:SideTwo"],
      "record_key": "deal_2_acme",
      "table": "erp_contracts"
    }
  ]
}
```

AI cases with missing or empty evidence metadata are rejected and listed in
`rejected_ai_decisions` with the rejection reason. Human decision files (without
`"by"` or with `"by": "human"`) keep full backward compatibility:
`{"cases": [{"id": "deal-1", "in": ["a:Buyer", "b:SideTwo"]}]}` or
`{"mappings": [{"from": "a:Buyer", "to": "b:SideTwo", "relation": "same"}]}`.

### Mediating policy conflicts with authoritative `layers/` bindings

When ontologies conflict on a policy or shared business concept, locate the
authoritative internal document (policy handbook, data governance spec, or
contract) and update `layers/<layer>/*.json` with an `"authority"` object
(`{"source": "...", "quote": "...", "version": "..."}`). `authority` is
supported at the layer file level, on individual `concepts`, and on `mappings`:

```json
{
  "by": "ai",
  "authority": {
    "source": "Enterprise Data Governance Policy",
    "version": "2026.1"
  },
  "concepts": [
    {
      "name": "Customer",
      "description": "A paying legal entity with an active billing contract.",
      "authority": {
        "source": "Enterprise Data Governance Policy §3.2",
        "quote": "A Customer is defined as any legal entity with an active billing contract.",
        "version": "2026.1"
      }
    }
  ],
  "mappings": [
    {
      "from": "policy:Customer",
      "to": "sales:Account",
      "relation": "same",
      "confidence": 0.9,
      "authority": {
        "source": "Sales-Finance Alignment Memo",
        "quote": "Sales Account corresponds 1:1 to Customer.",
        "version": "2026.2"
      }
    }
  ]
}
```

`meta-ontology check` records the authority provenance of each layer concept and
mapping under `layer_authorities` in `out/report.json` and `## Layer authorities`
in `out/report.md`. If an AI-authored (`"by": "ai"`) layer concept or mapping
omits `authority`, `check` records a warning in `warnings` and `out/report.md`.
Run `check` again after updating `decisions/` or `layers/`.

## 5. Export to auto-ontology-mcp

```sh
lake exe meta-ontology export --to auto-ontology-mcp --report out/report.json -o out/aom.json
```

Call `save_concept` once per element of `save_concept` and `set_relationship`
once per element of `set_relationship`, with the arguments as written. Only
`match` and `difference` mappings are exported; joins only for `same` with
corresponding keys.

Do not call anything for the elements of `skipped`. Each is a join whose
auto-ontology-mcp table or column name could not be known exactly (the
`property_graph` output had no `auto_ontology_mcp` field and the name is not
plain ASCII, is longer than 60 characters, or the key is named `id`). Its
`reason` says which; the `save_concept` of the same mapping is still exported.
To get the join, extract again with an Ontology Anything that writes contract
1.1 and rerun `check` and `export`.

## 6. Keep it checked

Run `check` again with `--baseline <previous out>` after any ontology changes.
The report lists every verdict that changed and whether its evidence changed.

## 7. Fix the extraction schema (Ontology Anything outputs)

When the ontology comes from Ontology Anything and its schema may be wrong, loop:

1. Extract each document in strict mode as `property_graph`:
   `ontology-anything extract <doc> --schema <schema> -m strict -f property_graph -o work/ontologies/<name>/<doc>.json`
2. Run `lake exe meta-ontology check work --out out`.
3. If `out/schema/<name>.json` exists, extract every document again with
   `--schema out/schema/<name>.json` into an empty `work/ontologies/<name>/` and go to 2.
   If it does not exist, stop: no rule has enough facts against it.

Do not edit the schema yourself from the report. `schema_review` in `out/report.json`
lists, per relation end, the held facts that break it, their quotes, the facts it
accepted and the types the breaking facts show; quote these when you tell the owner what
changed. `not_used_reasons` says why some held facts could not be judged.
