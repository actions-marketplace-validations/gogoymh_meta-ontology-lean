# Real data, made without the reference

`bench/run.py realdata` checks the 21 OAEI Conference pairs with the stored AI proposals
(`bench/oaei/proposals`, the same as `oaei.json`) and real cases that were never derived
from the reference alignment `ra1`. `ra1` is read only to score the result
(`bench/results/realdata.json`, `independent_of_reference: true`).

## Pipeline (run once; the bench never calls a model)

| Step | Script | Output |
|---|---|---|
| Papers, authors, editors and volumes of ESWC 2023 from the DBLP SPARQL endpoint (CC0 1.0) | `fetch_dblp.py` | `dblp-eswc2023.json` |
| Committee, tracks, sessions, chairs, keynotes, workshops, tutorials, social events and awards from the conference pages (facts only; the pages are not stored) | `extract_site.py` | `site.json` |
| One key per thing (`dblp:...`, `person:...`, `event:...`) with a name and a description of the joined facts | `build_entities.py` | `entities.json` (540 things) |
| Each thing typed into the classes of one ontology at a time | `assign.py` | `assign/`, `cases/<ontology>.json` |

`SOURCES` lists every source URL, SHA-256, fetch date and license, and why the OAEI
OA4QA ABoxes were not used (each DBLP role is typed with one class per ontology in equal
numbers across the 7 ontologies, and no license is stated).

## Typing

MiniMax-M4 (`https://api.minimax.io/v1`, temperature 0.01, 45 things a batch) saw one
ontology's summary (`bench/data/summaries/<ontology>.txt`), its disjoint class pairs and
the things, never `ra1`, another ontology, `bench/oaei/proposals` or `bench/crossq`.
`assign/prompt.txt` is the prompt; `assign/<ontology>/batch-NN.json` holds each batch's
raw answer; `assign/meta.json` records the model, the date and the counts. No answer
was edited by hand: one repair round asked again about unknown class names and pairs
the ontology calls disjoint, and none was left (0 sent back, 0 dropped).

| Ontology | Things typed | Cases |
|---|---:|---:|
| cmt | 446 | 497 |
| Conference | 536 | 794 |
| confOf | 530 | 604 |
| edas | 540 | 637 |
| ekaw | 540 | 776 |
| iasted | 496 | 610 |
| sigkdd | 439 | 488 |

## Results (`bench/results/realdata.json`)

- **50 matches** in 21 of 21 pairs; **47** are `=` in `ra1` (match precision **0.940**,
  0.786 before MOL-132, 0.757 before MOL-129). `power_zero` is **0** (134 in `oaei.json`,
  which has no cases).
- The cases here were typed by an AI, and each cases file says so (`"by":
  "ai:MiniMax-M4"`). Such cases test a 'same' mapping but never ground it (rule
  `tests_only` of [`match-rules.md`](match-rules.md) Part 2, committed before scoring;
  `preregistered_commit`). A mapping whose shared things rest on the AI's typing alone
  is a match only when something else proposed it (an AI proposal, a shared name), no
  class of either ontology holds the same things and passes the checks in its place
  (whatever the definitions say), and the cases refute a parent, child or sibling on each
  side. **20** mappings fail it and are `unconfirmed` with reason `cases_not_independent`
  (`independence` names the part): 10 that only the cases proposed, 5 with a same-cases
  rival, 5 with no refuted neighbour. **4** others stay `indistinguishable` (MOL-129).
- `rules_tried` scores the 16 candidate rules of both parts on the same run (match
  count, correct, wrong, precision, correct matches lost against the engine before
  MOL-125 and against MOL-129's rule):

  | Rule | Matches | In `ra1` | Wrong | Precision | Lost vs MOL-129 |
  |---|---:|---:|---:|---:|---:|
  | `current` (before MOL-129) | 74 | 56 | 18 | 0.757 | – |
  | `identifiable_definitions` (MOL-129) | 70 | 55 | 15 | 0.786 | 0 |
  | `other_ground` | 60 | 54 | 6 | 0.900 | 1 |
  | `ai_rival` | 65 | 52 | 13 | 0.800 | 3 |
  | `ai_neighbour` | 60 | 49 | 11 | 0.817 | 6 |
  | **`tests_only`** (engine) | **50** | **47** | **3** | **0.940** | **8** |
  | `non_ai_ground` | 45 | 42 | 3 | 0.933 | 13 |
  | `other_ground_min_cases_2` | 54 | 51 | 3 | 0.944 | 4 |

  The Part 1 rules and the neighbour variants are in the file. By origin (`by_origin`):
  AI proposals give 50 matches, 47 in `ra1` (60 and 54 before); the engine's own data
  candidates give none (10, 1 in `ra1`, before).
- The 3 matches outside `ra1` (`wrong_matches`) hold the same things in both classes:
  `cmt:Reviewer`–`conference:Reviewer` and `edas:Person`–`iasted:Person` (same names
  that `ra1` leaves out) and `iasted:Conference_hotel`–`sigkdd:Hotel` (one shared thing).
  The aim is 0.
- **110** AI proposals put different things in their two classes (`data_disagrees`):
  **0** became a match; 101 keep the relation the data gives (41 narrower, 14 broader,
  46 overlaps), 5 are refuted and 4 confident ones stay as residual
  (`data_and_definition_disagree`).
- Kept `same` against `ra1`: precision **0.804**, recall **0.301**, F1 **0.438**.
- Cross questions answered as in `crossq.json` (the cases of a class and of every class
  HermiT places below it): **50 of 50** questions moved through a match get the reference
  answer (69 of 70 before). The miss of MOL-129, `confOf:Contribution` to `edas:Document`
  (two proceedings volumes that edas types as `Document` and confOf leaves untyped), went
  through a data-only candidate, now `cases_not_independent`.

## Time

The goal is 60 s for the stage alone; it is not reached. The stage takes about 1,300 CPU
seconds: 79 s at best on this 18-core machine (load 7 to 16 from other sessions), 126 s
at load 42 to 180, 195 s inside `scripts/bench.sh`. The 6 pairs that hold iasted (133
`someValuesFrom` restrictions) take nearly 90% of it, so they run first and on the
engine's parallel path, which gives the same report. The first run took 989 s and 12,404
CPU seconds; every speedup since kept the reports byte for byte.
