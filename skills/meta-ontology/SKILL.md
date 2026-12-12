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
  ontologies/<name>/     one folder per ontology: N-Triples, Turtle, RDF/XML, JSON-LD, an
                         Ontology Anything property_graph JSON, or ontology.json
                         {"title","version","files":[...]}; the content tells the format
  layers/<layer>/*.json  shared concepts: {"concepts":[{"name","description","broader":[...]}],
                         "disjoint":[["A","B"]], "mappings":[...]}
  mappings/*.json        your proposals
  decisions/*.json       what a person decided (optional)
```

Put published ontology files in as they are; no conversion is needed. OWL/XML
is not read: save it as Turtle or RDF/XML first. A file `check` cannot read is
listed under `unread_files` in `out/report.json` and on standard error; if no
file of a folder can be read, `check` exits with code 2 and names the files.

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

| Status | Meaning | What you do |
|---|---|---|
| match | same, all checks passed, check power above 0 | nothing |
| difference | linked with a weaker relation, or a person's decision adds a rule | read the rules; nothing to do unless they look wrong |
| conflict | a declared or decided relation is refuted | report it to the owner of the declaration, with the case and the rules |
| unconfirmed | no evidence, or check power 0 | add data or a trusted mapping if you have one |
| discarded | your proposal was refuted | nothing; it does not count as a conflict |
| residual | logic and evidence cannot decide (symmetric, or data and definitions disagree) | ask for one case or one declaration, put it in `decisions/` |

## 4. Settle residual items (only if asked)

One case is enough: `decisions/case.json`
`{"cases": [{"id": "deal-1", "in": ["a:Buyer", "b:SideTwo"]}]}`, or one line:
`{"mappings": [{"from": "a:Buyer", "to": "b:SideTwo", "relation": "same"}]}`.
Run the check again.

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
