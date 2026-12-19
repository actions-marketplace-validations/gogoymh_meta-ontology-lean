# Ontology diff on pull requests

`meta-ontology semdiff <old> <new>` compares two versions of an ontology by what
they **mean**, not by their text. This repository ships it as a GitHub Action
(`action.yml`): on a pull request that touches ontology files, it posts one short
comment with a verdict per file.

```yaml
# .github/workflows/ontology-diff.yml
name: Ontology diff
on:
  pull_request:
    paths: ["**/*.ttl", "**/*.owl", "**/*.rdf", "**/*.linkml.yaml"]
permissions:
  contents: read
  pull-requests: write
jobs:
  semdiff:
    runs-on: ubuntu-latest
    steps:
      - uses: actions/checkout@v4
        with:
          fetch-depth: 0
      - uses: gogoymh/meta-ontology-lean@v0.2.0
        with:
          fail-on: breaking        # or never: report only
          # workspace: ontologies   # a meta-ontology workspace: check its mappings too
```

Use `fetch-depth: 0` so both commits are available. For summary-only runs, set `comment: "false"` and grant only `contents: read`. The report is always written to the job summary. Posting the comment needs a token that can write to the pull request. A pull request opened from a fork gives the default token read-only access, so that step warns and leaves the report in the job summary instead of failing the job.

## What the comment says

One line per file, the verdict first, then only what changed:

| Verdict | When |
|---|---|
| 🔴 **breaking** | a rule the old version stated no longer follows, a class can no longer have members, the old facts contradict the new rules, a proved mapping of the workspace no longer holds, or the file was removed |
| 🟡 **additive** | rules were only added (or the file is new) |
| 🟢 **no rule change** | the same rules, even across notations (Turtle to RDF/XML, OWL to LinkML) |

Every lost rule comes with a snippet **in the new file's own notation** that
restores it (Turtle, RDF/XML, OWL/XML, Functional, Manchester, LinkML, SQL, JSON
Schema, Neo4j OGS), read back by the same readers before it is offered. Lost
rules and emptied classes carry the proof the Lean kernel checked: a countermodel
for a lost rule, an `Entails` theorem for an emptied class or broken data.

Example (the fixtures in `bench/semdiff/`):

```text
#### `onto/shop.ttl`: 🔴 breaking

1 rule lost, 1 class became empty, 1 data contradiction, 2 rules added; 6 unchanged.

Lost — the new version no longer says:
- employs is the inverse of employer. · restore (Turtle, append to the file):
  <https://example.org/shop/employs> owl:inverseOf <https://example.org/shop/employer> .
Became empty:
- Nothing can be a Manager any more (proof checked by the Lean kernel)
Data — these facts contradict the new rules: bob is a Manager.
```

## Inputs

| Input | Default | What |
|---|---|---|
| `base` | the pull request's base commit | what to compare with |
| `patterns` | `*.ttl *.owl *.rdf *.nt *.jsonld *.owx *.ofn *.omn *.linkml.yaml *.neo4j.yaml` | which changed files are ontologies |
| `workspace` | none | a meta-ontology workspace (`ontologies/`, `mappings/`): its proved mappings are checked with the base and the head version of the file it holds |
| `fail-on` | `breaking` | `never` only reports |
| `comment` | `true` | post or update one comment (marked `<!-- meta-ontology-semdiff -->`) |
| `github-token` | `${{ github.token }}` | token for posting the PR comment |

Output `verdict`: `breaking`, `additive` or `no rule change`.

## Locally

```sh
lake build meta-ontology
lake exe meta-ontology semdiff old.ttl new.ttl --md report.md -o report.json     # exit 1: breaking
lake exe meta-ontology semdiff old.owl new.linkml.yaml --data instances.ttl --workspace ws/
BASE=origin/main TOOL=.lake/build/bin/meta-ontology sh scripts/semdiff-pr.sh       # every changed file, as the Action does
```

Rules both versions state word for word are not asked again, so a small edit
of a large ontology is quick. `scripts/check-semdiff.sh` runs the fixtures and
the pull-request script on a throwaway repository.

## Publish v0.2.0 to GitHub Marketplace

1. Open the [v0.2.0 release editor](https://github.com/gogoymh/meta-ontology-lean/releases/edit/v0.2.0). Under **Release Action**, select **Publish this Action to the GitHub Marketplace**. If GitHub disables the checkbox, the repository owner must first review and accept the **GitHub Marketplace Developer Agreement**.
2. Check the name and metadata validation for **Everything looks good!** and choose **Code quality** as the primary category.
3. To publish the listing, keep the existing tag and release notes, select **Update release**, and complete GitHub's two-factor authentication (2FA) prompt if requested.

[GitHub's Marketplace publishing guide](https://docs.github.com/en/actions/how-tos/create-and-publish-actions/publish-in-github-marketplace)
