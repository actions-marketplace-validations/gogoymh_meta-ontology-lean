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

The precision is also split by where a candidate came from (`by_origin`): `data` (made by
the engine from shared cases, with no AI proposal and no shared name), `name` (shared
name, no AI proposal) and `ai` (an AI proposal, with or without the others).
