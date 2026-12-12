# Meta Ontology Lean

**Connect ontologies written by different groups, and let [Lean 4](https://lean-lang.org/) say which connections hold.**

Two groups say *customer*. One means anyone who ever paid, the other means an account with a contract. Each group writes its own ontology, in its own schema language, and nothing tells them where their definitions agree and where they quietly differ.

Meta Ontology Lean reads ontologies of any of three notations into one rule model, takes mappings proposed by an AI agent, a person or the ontologies themselves, and checks each one: does it contradict a rule on either side, does it empty a class, does it give an ontology a rule its authors never wrote, does the data agree. What logic and data cannot settle is left as a short list for a person. Nothing asks for approval.

```text
$ lake exe meta-ontology check demo

### New rule in schema.org: Nothing can be a member of both Project (schema.org) and CreativeWork (schema.org).

Candidate: Project (foaf) is the same as Project (schema.org) (from name, ai)

- Case (virtual, built from the rules): something that is a member of both Project (schema.org) and CreativeWork (schema.org)
- Verdict in the merge: proved, all cases
- Verdict in schema.org: does not follow, rules near these terms
- Rules behind it (remove any one and this item goes away):
  - Nothing is a member of both Document (foaf) and Project (foaf). (foaf)
  - Every member of CreativeWork (schema.org) is a member of Document (foaf). (mapping foaf:Document same schema.org:CreativeWork)
  - Every member of Project (schema.org) is a member of Project (foaf). (the candidate mapping)
- Level: kernel proof
- Action: Dropped 'same' and linked: Project (foaf) is narrower than Project (schema.org).
```

## Quick start

Lean 4.36.0 is pinned in `lean-toolchain`; [elan](https://github.com/leanprover/elan) installs it on first use. No Mathlib.

```sh
lake build                                  # library, command and the eight theorems
lake exe meta-ontology check demo           # schema.org, FOAF and DCMI Terms, plus a shared layer
sh scripts/demo.sh                          # the same check, compared with demo/expected/report.json
lake test                                   # every acceptance test, under a minute
```

Exit codes: 0 done, 1 the report has a conflict, 2 an input error, told in one line (a missing file, a broken mapping or decision file, a folder without ontologies). The report lands in `out/`: `report.md` for people, `report.json` for programs, one Markdown report per ontology in its own terms, and `proofs/Proofs.lean`, the kernel-checked proofs of every proved item. Reports are in English, or Korean when the system language is Korean (`--lang en|ko`).

## How it works

```
ontologies/<name>/   RDFS or OWL (N-Triples, JSON-LD), schema.org style, Ontology Anything property_graph
layers/<layer>/      shared concepts above the ontologies
mappings/            proposals from an AI agent or anyone else
decisions/           what a person decided: a case or a mapping (optional)
```

1. **Read.** Every notation becomes values of one Lean data type: subclass, disjointness, domain and range (with "all of" and "one of" kept apart), cardinality, enumerations, keys, units, definitions, facts. Terms used by RDFS rules without an `rdf:type` are read as RDFS says. Rules it cannot read, OWL axioms it has no rule for and files it does not recognize are listed, never dropped silently. `http` and `https` spellings of one term are merged and reported.
2. **Collect candidates.** Declarations between ontologies (who declared, and whether the other side did too), shared key values in the data, AI proposals, same names, and `iri` values that Ontology Anything filled from a name.
3. **Check in a fixed order.** Decisions first, then mappings both sides declare, then mappings the data supports; these become the trusted context for the rest. A refuted candidate is dropped (a *conflict* only if someone declared it). A candidate that only adds a new rule to one ontology is weakened to the strongest relation that adds none.
4. **Measure check power.** Every passed mapping is tried again with wrong targets in its place (parent, children, siblings, a fixed random sample). A pass that catches none of them is not called verified.
5. **Report.** Each conflict or difference comes with a case, the verdict in the merge and in each ontology, the minimal rule set behind it, who declared it, and what was done.

| Status | Meaning |
|---|---|
| match | linked as the same, every check passed, check power above 0 |
| difference | linked as narrower, broader, overlapping or disjoint |
| conflict | a declared or decided relation is refuted; exit code 1 |
| unconfirmed | no evidence, an undecided check, or check power 0 |
| residual | unconfirmed and nothing more a machine can do: symmetric candidates, or data and definitions that disagree |

## What Lean proves

The judge is a Lean function. Eight theorems about it are proved once, in [`MetaOntology/Theorems.lean`](MetaOntology/Theorems.lean), with no `sorry`, no declared `axiom` and only Lean's three standard axioms (`scripts/audit.sh` checks all of this):

| Theorem | Statement |
|---|---|
| `proved_sound` | a claim the judge proves holds in every model of the rules |
| `refuted_sound` | a model the judge returns meets every rule and breaks the claim |
| `core_decided` | on subclass, disjointness, subproperty, domain and range rules the judge always proves or refutes |
| `preserve_comp` | rule preservation of `same` mappings survives composition |
| `verified_symmetry` | a verified mapping followed by a symmetry of the target is verified |
| `no_way_back` | once a layer sends two concepts to one, no mapping separates them again |
| `question_transfer` | a question moved along `same` keeps its answer; along `narrower` the answer shrinks |
| `witness_consistent` | a set of cases that meets every rule shows the rules are consistent |

Every proved item is also written as a theorem and checked by the Lean kernel with `decide +kernel` (level *kernel proof*); without Lean installed the same verified checker runs as a program (level *execution check*). `native_decide` is never used. A pass of the new-rule check rests on running the same closure, not on a proof; the report says so by its level.

## Results

Measured by `scripts/bench.sh` into [`bench/results/`](bench/results). The reference reasoner (HermiT, bundled with owlready2) runs only there and is never shipped.

| Measurement | Result |
|---|---|
| 1,000 random ontologies with core rules, 4,000 claims, against HermiT | every verdict agrees, none undecided |
| OAEI Conference, 21 pairs with the reference alignment ra1: classes we call necessarily empty | all empty for HermiT too |
| OAEI Conference, new-rule check against HermiT | precision 1.0, recall 0.93 |
| OAEI Conference, AI proposals checked, F1 of class mappings kept as *same* | 0.57 (precision 0.87, recall 0.43); the proposals alone score 0.85 |
| Questions moved along *match* mappings, answered from the other side's data | 103 of 103 correct |
| A fresh pair extracted by Ontology Anything (library and bookstore) | precision 1.0, recall 1.0 |
| 18 faults put into the judge, the engine, the readers and the export ([`bench/mutants.json`](bench/mutants.json)) | all caught: 8 by the proofs failing to build, 10 by `lake test` |
| 300 randomly broken working folders | no crash; every run ends with exit code 0, 1 or 2 |

The OAEI number is honest and low: most proposals that fail to stay *same* give an ontology a disjointness it never stated (for example, cmt's *Document* and *Person* become disjoint in sigkdd). The PRD counts that as a new rule, so they are kept as *narrower* or *broader* instead. `bench/results/oaei.json` holds every variant.

## Three projects, one loop

| Project | What it does |
|---|---|
| [Ontology Anything](https://github.com/gogoymh/ontology-anything) | Turns one group's data into an ontology: a schema, facts, and the source of every fact |
| Meta Ontology Lean | Checks the mappings that connect the groups' ontologies |
| [auto-ontology-mcp](https://github.com/gogoymh/auto-ontology-mcp) | Keeps ontologies and facts in a store that an AI assistant queries with SQL and search |

`check` reads Ontology Anything's `property_graph` output as is. `export` writes the checked mappings as arguments for auto-ontology-mcp's `save_concept` and `set_relationship`:

```sh
lake exe meta-ontology export --to auto-ontology-mcp --report out/report.json -o out/aom.json
```

The contract copies it is tested against are in [`contracts/`](contracts), with their commit hashes and the Apache-2.0 notice. Agents follow [`skills/meta-ontology/SKILL.md`](skills/meta-ontology/SKILL.md).

## Change detection

`check --baseline <previous out>` keeps earlier mappings first and lists every verdict that changed, with whether its own evidence changed or a mapping it depends on did. Each mapping carries an evidence hash over the definitions, mappings and cases it rests on, so unrelated edits change nothing.

## Repository

| Path | Contents |
|---|---|
| `MetaOntology/Logic` | rule model, judge, soundness proofs |
| `MetaOntology/Theorems.lean` | the eight theorems |
| `MetaOntology/Read` | readers for the three notations and the working folder |
| `MetaOntology/Engine` | candidates, checks, statuses, reports, export |
| `Tests/` | `lake test`: one test per acceptance criterion, plus compile-time axiom and kernel checks |
| `bench/` | benchmark scripts, stored AI proposals, the fresh pair, generated cross-question data, the faults of the mutation test |
| `demo/` | the demo folder; `demo/vendor/` holds the standards unchanged, with versions, checksums and licenses |
| `docs/prd/` | the design document (Korean) |
| `experiments/` | the measurements the design document cites |

`scripts/accept.sh` prints one line per acceptance criterion with its evidence. It first checks that `bench/results/` was made from the current source (a hash over every file a result depends on, stored by `scripts/bench.sh` in `bench/results/source.json`), so a change without fresh measurements fails instead of citing old numbers. `scripts/mutate.sh` reruns the mutation test alone.

## License

Code: [MIT](LICENSE). The standard files in `demo/vendor/` keep their own licenses (CC BY-SA 3.0, CC BY 1.0, CC BY 4.0), listed in [`demo/vendor/README.md`](demo/vendor/README.md). The contract copies in `contracts/` are Apache-2.0.
