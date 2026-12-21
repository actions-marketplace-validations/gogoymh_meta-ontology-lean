# When may a 'same' mapping be a match? (pre-registered, MOL-125)

This file was committed before any candidate rule below was scored against `ra1`.
`bench/results/realdata.json` names this commit as `preregistered_commit`; the scores
of every rule are in its `rules_tried`. `ra1` only scores; it chooses nothing.

## The problem

A match says more than "the checks found nothing wrong": it says the checks single out
the target. Today a 'same' mapping is a match when its checks reject at least one of up
to 12 wrong substitutes (`MetaOntology/Engine/Run.lean`, `powerOf`): the parents,
children and siblings of the target and, to fill the 12, other classes of the target's
ontology in a hash order. With real cases loaded, a far-off class almost always holds
other things, so the data rejects it and the power is above 0. The substitute that
matters is never looked for: another class of the same ontology that holds exactly the
same things and that no rule tells apart. In one conference two different concepts can
hold the same things (every reviewer is a PC member, every full paper is a published
paper), so equal case sets from one world cannot confirm 'same'; they only fail to
refute it.

## What was known before this file

Issue #125 already reported, from `ra1`: 74 matches, 56 in `ra1` (0.757); all 18 wrong
ones have equal case sets on both sides; among 115 AI proposals with equal case sets,
30 have a rival in the same ontology (24 of them in `ra1`) and 26 rest on one case (21
in `ra1`). Those counts were seen. No rule below was scored after that, and no rule was
changed after the engine's new fields were read.

## Terms

For a 'same' mapping X = Y between classes, when both ontologies have cases:

- **substitute**: a class put in Y's place (or X's), checked as the mapping itself is.
- **caught by data**: the cases refute the substitute (a thing in one class and not in
  the other). **Caught by structure**: the data does not refute it, and the merge with
  it contradicts itself or adds a rule inside one ontology (the same check as `power`).
- **near substitute**: a parent, child or sibling of Y in Y's ontology alone.
- **rival**: a class Y' ≠ Y of Y's ontology whose cases agree with X exactly as Y's do
  (no thing in one and not the other, at least one shared), and that is caught neither
  by data nor by structure; or, the other way round, such a class X' ≠ X of X's
  ontology for Y.

The engine writes, for every accepted mapping, `power` (caught of tried, as before),
`power_data`, `power_structure`, `power_near` (caught of tried among near substitutes)
and `rival` (the first rival found, or null), so each rule below is computed from one
run of the engine.

## Candidate rules

| Id | Rule: a 'same' mapping with cases on both sides is a match only if | Reason from first principles |
|---|---|---|
| `current` | some substitute is caught (power above 0) | Baseline: what the engine did before this ticket. |
| `identifiable` | it is `current`, and no rival exists on either side | A match claims the checks single out Y for X. A rival is a named class that every check accepts in Y's place, so the evidence cannot tell Y from it: Y is not identified. 'Same' is symmetric, so the test runs both ways. |
| `identifiable_target` | it is `current`, and no rival exists in Y's ontology | As `identifiable`, but only on the target side, as the ticket first phrased it. |
| `near_power` | some near substitute is caught | A far-off class is refuted by any data; only the classes next to Y are close enough that catching one shows the checks can tell Y from its neighbours. |
| `near_data_power` | some near substitute is caught by data | As `near_power`, counting only what the cases catch (structure catches a sibling through disjointness even with no data). |
| `min_cases_3` | it is `current`, and the two classes share at least 3 cases | One or two shared things can coincide by chance. 3 is a convention fixed here, not derived; it is the kind of threshold one could tune, which is why it is not chosen. |
| `identifiable_min_cases_3` | both `identifiable` and `min_cases_3` | The two together, reported for comparison. |

## Selection principle (fixed before scoring)

The engine takes **`identifiable`**, whatever `ra1` says, because:

1. It is the only candidate that is the negation of a concrete failure of the claim a
   match makes: a named rival that passes every check. The others are proxies.
   `near_power` misses a rival that is not a sibling (a parent's parent, a class in
   another branch with the same things) and fails classes with no parent, child or
   sibling for reasons unrelated to identity. `min_cases_3` adds a number.
2. It is symmetric in X and Y, so a verdict does not depend on which ontology comes
   first in a pair (an alphabetical accident). `identifiable_target` is not.
3. It adds no threshold to tune.
4. Where it does not apply (no cases on one side, or properties) nothing changes, so the
   checks without data (`oaei.json`, the 7-ontology joint folder, Anatomy) keep their
   verdicts.

A mapping that fails it stays 'same' in the merge (nothing in the checks refutes it) and
becomes **unconfirmed** with reason `indistinguishable` and the rival named in `rival`.
One case that is in one class and not in the rival (a line in `decisions/`) makes it a
match again.

The other rules are measured and reported in `rules_tried` (precision by `ra1`, match
count, correct matches lost against `current`) and are not used to choose. If
`identifiable` stays below precision 0.9, the number is reported as it is; any further
rule needs a new pre-registration in a new ticket.

## Amendment 1, before scoring: the definitions choose between equal rivals

Written after the engine ran `identifiable` on the project's own fixtures and before
any rule was scored against `ra1`. The trigger is not `ra1`: the trilogy fixtures
(`experiments/2026-12-12-trilogy`, PRD completion criterion "only Person–Employee,
Project–Product and Organization–Team are matches") lost Person–Employee, because
group B's `Staff` holds exactly `Employee`'s things and no rule tells them apart.

The PRD already fixes how to choose among candidates that all pass: "통과한 후보가
여럿이면 데이터 근거, 정의문 근거 순으로 고른다" (data first, then the definitions), and
a symmetric pair stays residual only when neither data nor the definitions tell it apart.
A rival is such a tie on data and rules, so the same order applies: a class with the same
cases that passes every check is a rival **unless the definitions favour the mapping
over it**. The definition evidence of a pair is the largest of: 1000 for a person or a
declaration, an AI proposal's confidence, 600 for a shared name or label (the engine's
own `conf`), and 600 when one class's name is the name at the end of an IRI the other
declares itself the same as outside the workspace (group B's `Employee` has
`iri: https://schema.org/Person`; `Staff` has none). The rival counts when its pair's
definition evidence is at least the mapping's.

The engine therefore takes **`identifiable_definitions`** (below) instead of
`identifiable`. Both are scored. What was known when this was written: the counts of
issue #125 above, among them that AI proposals with a rival are mostly in `ra1` (24 of
30), so this amendment is expected to keep more correct matches than `identifiable`
and possibly some wrong ones. It is reported as it falls.

| Id | Rule | Reason |
|---|---|---|
| `identifiable_definitions` | it is `current`, and no rival exists on either side once the definitions have chosen (the engine writes this rival in `rival`; the first class with the same cases that passes the checks, whatever the definitions say, is in `same_cases_rival`, which `identifiable` and `identifiable_target` read) | Data, then definitions, as the PRD chooses among passing candidates; still symmetric and with no new threshold. |

The precision is also split by where a candidate came from (`by_origin`): `data` (made by
the engine from shared cases, with no AI proposal and no shared name), `name` (shared
name, no AI proposal) and `ai` (an AI proposal, with or without the others).

## Scores (written after scoring, MOL-129)

On `bench/results/realdata.json` the engine's rule `identifiable_definitions` gives 70
matches, 55 in `ra1` (0.786; `current` 74, 56, 0.757), and loses 1 correct match. No
candidate reaches 0.9; the strictest, `identifiable_min_cases_3`, gives 0.847 and loses
6. Nothing was changed after scoring. Most wrong matches left are the engine's own data
candidates (1 of 10 in `ra1`) with no rival in either ontology, which no rule above
looks at; a rule about them needs its own pre-registration.

## Part 2: when the cases were typed by an AI (pre-registered, MOL-132)

This part was committed before any rule below was scored against `ra1`, before the
engine could compute the new fields, and after the scores of Part 1. The table and the
rules above stay as they were; `bench/results/realdata.json` now names this commit as
`preregistered_commit`, and its `rules_tried` scores the rules of both parts.

### The problem

The cases of `bench/realdata` are not observations: MiniMax-M4 put each thing into the
classes of one ontology at a time (`realdata.json` `data.typed_by`). When it puts the
same things into X of one ontology and into Y of another, it has in effect judged X and
Y to be the same concept, twice, from their names and descriptions. Equal case sets
are then one more AI judgment, not evidence independent of the AI proposal that the
checks are meant to test. The engine counts them as independent: a candidate made from
shared cases alone becomes a match with nothing else behind it (issue #131), a rival
with the same cases is out-ranked by the very proposal under test (Part 1, Amendment
1), and the power of a mapping comes from far-off classes that any typing refutes.

### What was known before this part

The scores and fields that Part 1 published in `realdata.json`: 70 matches, 55 in
`ra1`; the 15 wrong ones, each with its pair, classes, shared cases and same-name flag;
`by_origin` (AI proposals 54 of 60, the engine's data candidates 1 of 10). Before
writing this part the stage's own reports of MOL-129 were also read, row by row: for
each of the 74 rows the origin, the confidence, the shared cases, `power_near` and
`same_cases_rival`, side by side with the 15 wrong ones. So the scores of the rules
below that read only those fields (`other_ground`, `ai_rival`, `non_ai_ground`,
`other_ground_min_cases_2`) could be worked out before this commit and are not blind.
The rules on neighbours read a field the engine did not compute before this ticket (the
source side was never looked at), so their scores were not known.

### Terms

For a 'same' mapping X = Y between classes with cases on both sides:

- **typed by an AI**: a case's `by` (on the case, or on its cases file) names an AI
  (`ai`, `agent`, `llm`, `model`, `ai:...`, `agent:...`, the test `decisions/` already
  uses). A file with no `by` holds facts, as before.
- **AI-typed mapping**: every thing X and Y share is, on at least one side, in its class
  only by an AI's typing. One shared thing that a person or an unmarked file puts in
  both classes makes the mapping not AI-typed. The engine writes `cases_typed_by_ai`.
- **vouched**: a person (`decisions/`, `by: human`) or a declaration backs the mapping.
- **other ground**: the mapping was proposed by something other than the cases: an AI
  proposal, a shared name or label, an `iri` (`evidence.from` holds more than `data`).
- **neighbour**: a parent, child or sibling of X in X's ontology alone (or of Y in Y's),
  other than classes the ontology makes equivalent to it, all of them, with no cap.
- **neighbour refuted**: the cases refute 'same' between the other side's class and the
  neighbour (a thing in one and not the other). The engine writes `neighbours_refuted`
  (refuted of tried, per side).

### Candidate rules

Each reads a row that Part 1's engine rule (`identifiable_definitions`) made a match.
Every rule leaves alone a mapping that is not AI-typed or that is vouched, so the checks
without AI-typed cases (`oaei.json`, `crossq.json`, `fresh.json`, the joint folder,
Anatomy, the demo and the trilogy fixtures) keep their verdicts.

| Id | Rule: an AI-typed mapping that is not vouched is a match only if | Reason from first principles |
|---|---|---|
| `other_ground` | it has an other ground | (a), issue #131. The typer's judgment cannot propose a mapping and then confirm it. |
| `ai_rival` | no class with the same cases passes the checks on either side (`same_cases_rival` is null), whatever the definitions say | (b). With AI-typed cases, a tie with a rival is a tie the definitions produced: the typer read the same names and descriptions. Breaking it with the AI proposal's confidence lets the proposal confirm itself. |
| `ai_neighbour` | on each side, some neighbour is refuted | (c). A test of 'same' refutes an alternative a reader of the definitions could have taken: a class next to the target. Far-off classes are refuted by any typing and test nothing. 'Same' is symmetric, so both sides. |
| `ai_neighbour_target` | some neighbour of the target is refuted | As `ai_neighbour`, on the target side only (for comparison; not symmetric). |
| `ai_neighbour_either` | some neighbour on either side is refuted | As `ai_neighbour`, with one side enough (for comparison). |
| `tests_only` | `other_ground`, `ai_rival` and `ai_neighbour` all hold | The three together are what follows from one premise: **cases an AI typed test a mapping, they never ground it.** So they cannot be its only ground (a), cannot single the target out from a rival they hold equally (b), and test it only by refuting a near alternative on each side (c). |
| `non_ai_ground` | it has a ground that is not an AI's: a shared name, label or `iri` | The strictest reading of (b): an AI proposal and an AI typing are one family of evidence. Measured, not chosen: a shared name is what the typer read too, and the PRD already says a name alone is not verification. |
| `other_ground_min_cases_2` | `other_ground`, and X and Y share at least 2 things | A single shared thing is one typing decision per side. 2 is a convention, so it is measured and not chosen. |

### Selection principle (fixed before scoring)

The engine takes **`tests_only`**, whatever `ra1` says, because:

1. It is the only candidate that follows in full from the premise above; the others
   are one part of it (`other_ground`, `ai_rival`, `ai_neighbour`), a variant of a part
   (`ai_neighbour_target`, `ai_neighbour_either`), or add an assumption the premise
   does not make (`non_ai_ground` treats a name as independent of the typing it shaped;
   `other_ground_min_cases_2` adds a number).
2. It is symmetric in X and Y, so a verdict does not depend on which ontology comes
   first in a pair.
3. It adds no threshold.
4. It is scoped by a recorded fact (`by` on the cases), not by a benchmark: where no
   case says an AI typed it, or a person vouches for the mapping, nothing changes.

A mapping that fails it stays 'same' in the merge (nothing refutes it) and becomes
**unconfirmed** with reason `cases_not_independent`; `independence` names the part that
failed (`no_other_ground`, `rival` or `no_neighbour_refuted`, with the side), and the
report says it in one line. Two ways make it a match again: one thing that a person puts
in both classes (a case in `decisions/` with both classes in `in`), or a person's line
for the mapping in `decisions/`.

The other rules are scored in `rules_tried` (match count, precision by `ra1`, correct
matches lost against `identifiable_definitions`) and are not used to choose. The aim is
0 wrong matches; this ticket's bound is at most 3 wrong with at least 45 correct. If
`tests_only` misses the bound, the numbers are reported as they fall and any other rule
needs a new pre-registration committed before it is scored.

### Scores (written after scoring, MOL-132)

On `bench/results/realdata.json` the engine's rule `tests_only` gives **50** matches,
**47** in `ra1` (precision **0.940**; `identifiable_definitions` 70, 55, 0.786), 3 wrong,
and loses 8 correct matches against `identifiable_definitions` (9 against `current`).
Nothing was changed after scoring.

| Rule | Matches | In `ra1` | Wrong | Precision | Correct lost (vs `identifiable_definitions`) |
|---|---:|---:|---:|---:|---:|
| `other_ground` | 60 | 54 | 6 | 0.900 | 1 |
| `ai_rival` | 65 | 52 | 13 | 0.800 | 3 |
| `ai_neighbour` | 60 | 49 | 11 | 0.817 | 6 |
| `ai_neighbour_target` | 66 | 53 | 13 | 0.803 | 2 |
| `ai_neighbour_either` | 68 | 54 | 14 | 0.794 | 1 |
| **`tests_only`** (engine) | **50** | **47** | **3** | **0.940** | **8** |
| `non_ai_ground` | 45 | 42 | 3 | 0.933 | 13 |
| `other_ground_min_cases_2` | 54 | 51 | 3 | 0.944 | 4 |

20 mappings became `cases_not_independent`: 10 that only the cases proposed (9 not in
`ra1`), 5 with a same-cases rival (2 not in `ra1`), 5 with no refuted neighbour on one
side (1 not in `ra1`). Of the 8 correct matches lost, 5 have a class with no parent,
child or sibling at all on one side (`cmt:Conference`, `cmt:SubjectArea`,
`edas:Country`, `confOf:Topic`, `ekaw:Research_Topic`), so the cases cannot test them
against a near alternative; 3 have a rival with the same things (`cmt:PaperFullVersion`,
`edas:TwoLevelConference`, `edas:Reviewer`). The 3 wrong matches left are
`cmt:Reviewer`–`conference:Reviewer`, `edas:Person`–`iasted:Person` (same names that
`ra1` leaves out) and `iasted:Conference_hotel`–`sigkdd:Hotel` (one shared thing, the
conference hotel). `other_ground_min_cases_2` would also leave 3 wrong with 4 more
correct matches, but it rests on a number; it was not chosen and is not used. The aim of
0 wrong matches is not reached.

## Part 4: AI-typed cases that alone downgrade a 'same' proposal (pre-registered, MOL-175)

This part was committed before the engine could run the rule below and before any of
its output was scored against `ra1`. Parts 1 and 2 stay as they were.
`bench/results/realdata.json` names this commit as `ai_disagree.preregistered_commit`.

### The problem

Part 2 treats AI-typed cases as one more AI judgment: they test a mapping, they never
ground it (PRD section 4, "AI가 붙인 사례"). The engine applies this only one way. When
the two classes of an AI 'same' proposal hold different things only in AI typings, the
engine lets that disagreement decide: it takes the relation the cases give (narrower,
broader, overlaps; status `difference`) or, when the classes share no thing, discards
the proposal. `meta-ontology export --to auto-ontology-mcp` exports `match` and
`difference`, so a relation that only AI typings back leaves the trilogy as if it had
been confirmed.

### What was known before this part

Part 3 (MOL-174) pre-registered and scored three rules, `R1`, `R2` and `R3`, that leave
AI-typed cases out *inside* the decision (the relation chosen, refutation, the merge's
new rules, minimal weakening). Its selection principle took the current rule `R0`, the
engine did not change, and on 2026-12-21 the user chose not to merge it: its code,
its text of Part 3 and its results are not in this repository and are kept here as a
record only. Its scores on the 21 pairs (`ra1_equal_downgraded`: AI 'same' proposals
in `ra1` '=' whose AI typings disagree and whose status is `difference` or `discarded`):

| Rule | `ra1` '=' downgraded | Matches | Correct | Wrong | 'Same' kept: precision, recall |
|---|---:|---:|---:|---:|---|
| `R0` (now) | 72 | 50 | 47 | 3 | 0.804, 0.301 |
| `R1` | 65 | 48 | 45 | 3 | 0.800, 0.340 |
| `R2` | 63 | 48 | 45 | 3 | 0.806, 0.336 |
| `R3` | 23 | 48 | 45 | 3 | 0.723, 0.494 |

Leaving AI-typed cases out inside the decision loses 2 correct matches
(`cmt:Reviewer`–`edas:Reviewer`, `edas:Reviewer`–`iasted:Reviewer`), because the
rival class `edas:TPCMember` comes back. So every rule that touches the decision failed
the condition "no fewer correct matches than `R0`". No rule reached the aim of 1 in 10
(the lowest, `R3`, left 23). What is wrong is the status that leaves for downstream, so
a rule that changes only the status, and not the decision, keeps the set of matches as
it is by construction. This part does that.

### Terms

For an AI 'same' proposal X = Y between two classes (an AI proposed 'same'; not a
person's, not declared by either ontology):

- **all cases**: every case, whoever typed it (the data the engine reads today).
- **facts**: the cases that are not an AI's typing (a cases file or case with no AI
  `by`, a person's case in `decisions/`; `Data.factDirect`, `CaseRec.byAi`).
- **AI-only disagreement**: all cases refute 'same' (a thing in one class and not the
  other) and the facts do not.
- **AI-backed rule**: a case only an AI put in its class (`isA` of a key that no fact
  puts there), or a rule of a mapping whose relation came from AI-typed cases alone (a
  mapping only the engine's data candidates propose and the facts give no relation, or
  a mapping rule `S` itself marks).
- **ground without AI-typed cases**: checking 'same' between X and Y with the data left
  out, against the mappings kept when the engine decided the proposal, a refutation or a
  new rule a public term carries (what makes the engine weaken an untrusted 'same'
  today) whose rules include no AI-backed rule.
- **AI cases only** (`ai_cases_only` in the report): an AI-only disagreement with no
  ground without AI-typed cases. When the engine cannot tell which ground it is, the
  proposal counts as AI cases only (the side that says less).
- **downgraded**: status `difference` or `discarded`.
- **`ai_only_confirmed`**: proposals that are AI cases only and downgraded.
- **`ra1_equal_downgraded`** / **`other_downgraded`**: as in Part 3, AI 'same' proposals
  whose cases disagree (in `bench/realdata` every case is AI-typed), in `ra1` '=' or
  not, downgraded.

### Candidate rules

| Id | Rule | Reason |
|---|---|---|
| `R0` | as today (the engine of 2047e97) | Baseline. |
| `S` | the engine decides exactly as `R0` (candidates, choice, merge, weakening, rival checks unchanged); then a proposal that is AI cases only and downgraded is reported with relation 'same', status **unconfirmed**, reason `ai_cases_disagree`, the relation the AI cases suggest in `ai_cases_suggest` (`none` for a discard), not residual and not exported. One case from a person or one line in `decisions/` settles it. A proposal downgraded on a ground without AI-typed cases keeps today's status. | PRD section 4: AI-typed cases test a mapping, they never ground it, and a downgrade is a ground too. |

### Adoption (fixed before scoring, not by score)

The engine takes `S`. It follows from the PRD principle and is not chosen by any score.
It must meet two conditions that hold by construction:

- (a) the set of matches is the set of `R0` (the 2047e97 engine run on the same 21
  pairs: same pairs, 50 matches, 47 in `ra1`);
- (b) `ai_only_confirmed` is 0.

If either fails, the implementation is wrong and is fixed; the rule is not changed.
`ai_only_confirmed_before`, `ra1_equal_downgraded_before`, `other_downgraded_before`,
`match_before` and `match_correct_before` come from a real run of the 2047e97 engine
(built from git by `bench/run.py`), never from an estimate. The precision and recall of
'same' kept are reported as they fall and are not used to adopt. Nothing is changed
after scoring.

### Scores (written after scoring, MOL-175)

`bench/results/realdata.json` `ai_disagree`: the engine with rule `S` and the 2047e97
engine, each run on the 21 pairs. Nothing was changed after scoring.

| | 2047e97 (`R0`) | `S` |
|---|---:|---:|
| `ai_only_confirmed` (AI cases only, downgraded) | 98 | **0** |
| `ra1_equal_downgraded` (of 75) | 72 | 7 |
| `other_downgraded` (of 35) | 34 | 1 |
| Statuses of the 110 | difference 101, discarded 5, unconfirmed 4 | difference 5, discarded 3, unconfirmed 102 |
| Matches, correct | 50, 47 | 50, 47 (the same pairs) |
| 'Same' kept: precision, recall | 0.804, 0.301 | 0.733, 0.552 |

Both conditions hold: (a) the matches are the same pairs as `R0`'s, and every row other
than the 98 `ai_cases_disagree` rows has the relation, status and reason the 2047e97
engine gave it (`rows_changed_otherwise` 0); (b) `ai_only_confirmed` is 0. The 98 rows
suggest narrower 40, broader 13, overlaps 43, and 2 discards (`ai_cases_suggest`). 102
of the 110 are AI cases only; the other 4 of them were already unconfirmed and residual
(`data_and_definition_disagree`) and stay so. In the 8 that keep a downgrade (7 in `ra1`
'='), 'same' is refuted without any AI-typed case: 3 are discarded, and 5 are
differences whose relation the cases gave (`confof:Event`–`edas:ConferenceEvent`,
`confof:Working_event`–`edas:AcademicEvent`, `conference:Paper`–`ekaw:Paper`,
`edas:AcademicEvent`–`ekaw:Scientific_Event`, `edas:ConferenceEvent`–`ekaw:Event`). 'Same' kept now holds the 98
unconfirmed rows too, so its precision falls and its recall rises; neither was used.
