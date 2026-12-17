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

- **70 matches** in 21 of 21 pairs; **55** are `=` in `ra1` (match precision **0.786**,
  0.757 before MOL-129). `power_zero` is **0** (134 in `oaei.json`, which has no cases).
- A 'same' mapping is a match only when no rival is left: a class of either ontology with
  the same cases that passes the same checks in that side's place and that the
  definitions do not rank below the mapping (rule `identifiable_definitions` of
  [`match-rules.md`](match-rules.md), chosen and committed before any scoring;
  `preregistered_commit`). **4** mappings are `indistinguishable` and name their rival
  (`cmt:PaperFullVersion`–`ekaw:Camera_Ready_Paper` against `ekaw:Conference_Paper`), all
  engine-made data candidates.
- `rules_tried` scores every candidate rule on the same run (match count, correct, wrong,
  precision, correct matches lost against the engine before MOL-129):

  | Rule | Matches | In `ra1` | Wrong | Precision | Correct lost |
  |---|---:|---:|---:|---:|---:|
  | `current` (before) | 74 | 56 | 18 | 0.757 | 0 |
  | `identifiable` | 65 | 52 | 13 | 0.800 | 4 |
  | `identifiable_target` | 68 | 54 | 14 | 0.794 | 2 |
  | **`identifiable_definitions`** (engine) | **70** | **55** | **15** | **0.786** | **1** |
  | `near_power` | 69 | 53 | 16 | 0.768 | 3 |
  | `near_data_power` | 69 | 53 | 16 | 0.768 | 3 |
  | `min_cases_3` | 64 | 52 | 12 | 0.812 | 4 |
  | `identifiable_min_cases_3` | 59 | 50 | 9 | 0.847 | 6 |

  No candidate reaches the 0.9 aim. By origin (`by_origin`): AI proposals give 60
  matches, 54 in `ra1` (0.900), unchanged; the engine's own data candidates, with no AI
  proposal and no shared name, give 10, 1 in `ra1` (14 and 2 before). Those are where the
  wrong matches are now: a class of one ontology and a class of the other that happen to
  hold the same things, with no rival in either ontology.
- The 15 matches outside `ra1` (`wrong_matches`) all have the same things in both
  classes in the two typings. In one conference, two different concepts can hold the same
  things (every full paper is also a published paper). Three join classes with the same
  name that `ra1` leaves out (`cmt:Reviewer`–`conference:Reviewer`,
  `confOf:Conference`–`edas:Conference`, `edas:Person`–`iasted:Person`).
- **110** AI proposals put different things in their two classes (`data_disagrees`):
  **0** became a match; 101 keep the relation the data gives (41 narrower, 14 broader,
  46 overlaps), 5 are refuted and 4 confident ones stay as residual
  (`data_and_definition_disagree`).
- Kept `same` against `ra1`: precision **0.804**, recall **0.301**, F1 **0.438**.
- Cross questions answered as in `crossq.json` (the cases of a class and of every class
  HermiT places below it): **69 of 70** questions moved through a match get the reference
  answer. The miss, `confOf:Contribution` to `edas:Document`, returns the two proceedings
  volumes that edas types as `Document` and confOf leaves untyped.

## Time

The goal is 60 s for the stage alone; it is not reached. The stage takes about 1,300 CPU
seconds: 79 s at best on this 18-core machine (load 7 to 16 from other sessions), 126 s
at load 42 to 180, 195 s inside `scripts/bench.sh`. The 6 pairs that hold iasted (133
`someValuesFrom` restrictions) take nearly 90% of it, so they run first and on the
engine's parallel path, which gives the same report. The first run took 989 s and 12,404
CPU seconds; every speedup since kept the reports byte for byte.
