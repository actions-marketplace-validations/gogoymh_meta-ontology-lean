# Schema review loop, 2026-12-12

Question: can a loop through Lean tell whether an extraction schema is right, and raise
extraction accuracy by fixing it? This run tried it on documents with hand-written gold.
`check` now does the judging step itself (see *Schema review* in the top README).
`replay.sh` reproduces its proposals from the outputs recorded here without calling a model.

## The loop

1. Ontology Anything extracts every document under the current schema in strict mode, in
   the `property_graph` format. A fact that breaks the schema is not dropped: it goes to
   `held` with `"reason": "schema_violation"`, and `provenance.verified` is true when its
   quote is found in the source.
2. Each held relation fact is given to the Lean judge with the schema rules. When the
   judge proves the two have no model (`.incons`), the minimal rule set names the relation
   rule the fact breaks (its source or its target). Every proof is written as a theorem
   and checked by the Lean kernel.
3. A relation rule broken by at least two quoted facts, and by more facts than it
   accepted, is rewritten to the type those facts show. The next round extracts again
   with the revised schema; a round with no change ends the run.

During the run step 2 was done by a temporary program, `lean/JudgeFacts.lean`, and step 3 by
`trilogy/trilogy_loop.py`. The program also read the entity types as disjoint; `check`
instead reads, inside each held fact only, that each end has its own type and the types
above it and no other.

## Data

- Documents and gold: Ontology Anything's `datasets/domains` (medical, contracts, orders,
  papers, meetings), 30 test documents with 434 gold relations. They are fictional
  documents written by the Ontology Anything project for its own benchmark, under
  Apache-2.0. The extraction outputs in `trilogy/rounds/` are derived from them and keep
  that license.
- `gold-schemas/`: copies of the five hand-written schemas (Apache-2.0, same source).
- Extraction: Ontology Anything with the plugin strategy `trilogy/strategy_claude.py`,
  which asks Claude Haiku through the Claude CLI. Output contract `property_graph` 1.0,
  exact quote verifier.
- Arms: `gold` starts from the hand-written schema. `draft` starts from it with three
  relation rules per domain made wrong at random (15 per seed, seeds 0 and 1): an end set
  to another type, or source and target swapped.

## Results

From `trilogy/live-*.json` (summary: `python3 trilogy/live_summary.py gold-schemas trilogy`).

| Arm | Relation F1, first round | Relation F1, last round | Rules changed | Changed to the gold type |
|---|---:|---:|---:|---:|
| gold | 0.969 | 0.969 | 0 | - |
| draft, seed 0 | 0.641 | 0.850 | 11 | 11 |
| draft, seed 1 | 0.668 | 0.836 | 12 | 12 |

- No correct rule was changed.
- 251 held facts had reason `schema_violation` over all rounds. 230 were proved to break a
  rule. 21 could not be used: 5 were entity facts and 16 had an end whose type could not
  be fixed by its name.
- 31 different theorems (identical rule sets counted once) passed the Lean kernel.

`replay.sh` runs `meta-ontology check` on the recorded round 0 of all 15 runs. It ends with
exit code 0 only when the ten draft runs propose 23 changes, all equal to the gold schema,
the five gold runs propose none, and every finding is at the level `kernel proof`. Each
revised schema `check` writes also has the same relation ends as the schema the recorded
loop extracted with in round 1.

### This repository alone (`repo-alone/`)

Without extraction: 32 public ontologies of `bench/wild/` and `bench/data/oaei/`, five
seeds each, 1,270 wrong rules added at random (subclass 480, disjointness 480, domain 160,
range 150). The loop took out one rule per round while the judge still proved a class
empty.

| Choice of the rule to take out | Wrong rules taken out | Correct rules taken out |
|---|---:|---:|
| only a rule just added may go | 205 | 0 |
| the rule named by the most minimal sets | 89 | 165 |

Counting how often Lean names a rule does not tell which rule is wrong. `check` therefore
never proposes removing a rule; it proposes a type only from the facts that break a rule.
`repo-alone/oracle.json` compares single wrong rules with HermiT: of 254, both agree on 238,
and 16 break the ontology for HermiT only.

## Limits

- The documents were written by the Ontology Anything project, and the wrong rules were
  put in at random. Real schema mistakes may look different.
- Of the 11 rules whose source and target were swapped, 9 went unseen: the model wrote
  the fact backwards to fit the rule, so nothing was held.
- A held fact whose ends cannot be typed (no `source_type`/`target_type`, and the name is
  not a single entity of the same output) is counted but not judged.
- Every number comes from one model and one run per seed.

## Files

| Path | Contents |
|---|---|
| `replay.sh`, `replay_check.py` | the replay of round 0 through `meta-ontology check` |
| `trilogy/trilogy_loop.py` | the loop as it ran |
| `trilogy/strategy_claude.py` | the extraction strategy (Claude CLI) |
| `trilogy/run_live.sh` | the three runs; calls a model, never run by the checks |
| `trilogy/live-*.json`, `trilogy/live.log` | results per run and round |
| `trilogy/rounds/<domain>-<arm>-s<seed>-r<round>/` | the schema of that round and the six extraction outputs |
| `trilogy/rounds/*.judge.json`, `*.Proofs.lean` | the judge requests and the theorems of that round |
| `lean/` | the temporary Lean programs of the run |
| `repo-alone/` | the run on public ontologies, its scripts and results |
| `gold-schemas/` | the five hand-written schemas |
