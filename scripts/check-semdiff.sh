#!/bin/sh
# Semantic diff of ontology versions and its GitHub Action (MOL-121). Exits 0 only when
#   - shop-v1 -> shop-v2-breaking (Turtle) is breaking: the inverse lost with a
#     Turtle patch read back as exactly that rule, Manager emptied and bob's
#     facts contradicted with kernel proofs, the crm/shop Team mapping of
#     bench/semdiff/workspace broken, two rules added; exit 1;
#   - shop-v1 -> shop-v3-additive is additive (exit 0), shop-v1.ttl -> shop-v1.rdf
#     has no rule change (exit 0), and Turtle -> LinkML (shop-v4) loses the
#     disjointness with a LinkML patch that reads back exactly;
#   - scripts/semdiff-pr.sh, run on a throwaway git repository the way action.yml
#     runs it, writes one Markdown report with the verdict of each changed file
#     and exits 1 on the breaking change;
#   - action.yml runs scripts/semdiff-pr.sh, and docs/github-action.md documents it.
# Seconds; no network.
set -eu
cd "$(dirname "$0")/.."
ROOT="$(pwd)"
export PATH="/opt/homebrew/bin:$HOME/.elan/bin:$PATH"
lake build meta-ontology >/dev/null
T="$ROOT/.lake/build/bin/meta-ontology"
OUT="$(mktemp -d "${TMPDIR:-/tmp}/meta-ontology-semdiff.XXXXXX")"
trap 'rm -rf "$OUT"' EXIT
F=bench/semdiff
run() { # name expected-exit old new [args]
  name=$1; want=$2; shift 2
  set +e
  "$T" semdiff "$@" --out "$OUT/$name" -o "$OUT/$name.json" --md "$OUT/$name.md" 2>"$OUT/$name.log"
  code=$?
  set -e
  [ "$code" = "$want" ] || { echo "check-semdiff: $name exited $code, expected $want"; tail -3 "$OUT/$name.log"; exit 1; }
}
run breaking 1 $F/shop-v1.ttl $F/shop-v2-breaking.ttl --workspace $F/workspace
run additive 0 $F/shop-v1.ttl $F/shop-v3-additive.ttl
run same 0 $F/shop-v1.ttl $F/shop-v1.rdf
run linkml 1 $F/shop-v1.ttl $F/shop-v4.linkml.yaml
python3 -I - "$OUT" <<'PY'
import json, sys
out = sys.argv[1]
J = lambda n: json.load(open(f"{out}/{n}.json"))
b = J("breaking")
assert b["verdict"] == "breaking", b["verdict"]
assert [x["text"] for x in b["lost"]] == ["employs is the inverse of employer."], b["lost"]
r = b["lost"][0]["restore"]
assert r["form"] == "Turtle" and r["read_back"] == "exactly this rule" and "owl:inverseOf" in r["text"], r
assert [e["class"] for e in b["emptied"]] == ["Manager"] and b["emptied"][0]["level"] == "kernel proof", b["emptied"]
d = b["data_broken"]
assert d and d["level"] == "kernel proof" and "bob is a Manager." in d["because"], d
assert [(m["source"], m["target"], m["before"]) for m in b["mappings_broken"]] == [("crm:Team", "shop:Team", "difference narrower")], b["mappings_broken"]
assert sorted(x["text"] for x in b["added"]) == ["Every Manager is a Company.", "Nothing is both Team and Company."], b["added"]
k = b["kernel"]
assert k["proofs"] >= 2 and k["axiom_audit_refused"] == 0, k
a = J("additive")
assert a["verdict"] == "additive" and [x["text"] for x in a["added"]] == ["Every Intern is a Person."] and not a["lost"], a["summary"]
s = J("same")
assert s["verdict"] == "no rule change" and s["old"]["notation"] == "Turtle" and s["new"]["notation"] == "RDF/XML", s["summary"]
l = J("linkml")
assert l["verdict"] == "breaking" and l["new"]["notation"] == "LinkML", l["summary"]
assert [x["text"] for x in l["lost"]] == ["Nothing is both Company and Person."], l["lost"]
lr = l["lost"][0]
assert lr["level"] == "kernel proof" and lr["restore"]["form"] == "LinkML" and lr["restore"]["read_back"] == "exactly this rule", lr
md = open(f"{out}/breaking.md").read()
assert md.startswith("#### ") and "breaking" in md.splitlines()[0] and len(md.splitlines()) < 40, md
print(f"check-semdiff: breaking ({b['summary']}), additive, no rule change across Turtle/RDF-XML, Turtle->LinkML breaking with a LinkML patch")
PY
# the pull-request step on a throwaway repository: one file made breaking, one added
R="$OUT/repo"
mkdir -p "$R/onto"
cp $F/shop-v1.ttl "$R/onto/shop.ttl"
( cd "$R" && git init -q && git add -A && git -c user.name=t -c user.email=t@example.org commit -qm base )
cp $F/shop-v2-breaking.ttl "$R/onto/shop.ttl"
cp $F/shop-v4.linkml.yaml "$R/onto/shop.linkml.yaml"
( cd "$R" && git add -A && git -c user.name=t -c user.email=t@example.org commit -qm head )
set +e
( cd "$R" && BASE=HEAD~1 TOOL="$T" OUT="$R/report.md" sh "$ROOT/scripts/semdiff-pr.sh" > "$R/pr.out" 2>&1 )
code=$?
set -e
[ "$code" = 1 ] || { echo "check-semdiff: semdiff-pr.sh exited $code on a breaking change"; cat "$R/pr.out"; exit 1; }
grep -q '^<!-- meta-ontology-semdiff -->' "$R/report.md" || { echo "check-semdiff: the report has no comment marker"; exit 1; }
grep -q 'Ontology changes: \*\*🔴 breaking' "$R/report.md" || { echo "check-semdiff: the report has no breaking verdict"; cat "$R/report.md"; exit 1; }
grep -q '`onto/shop.ttl`: \*\*🔴 breaking' "$R/report.md" || { echo "check-semdiff: onto/shop.ttl is not reported breaking"; exit 1; }
grep -q '`onto/shop.linkml.yaml`: \*\*🟡 additive' "$R/report.md" || { echo "check-semdiff: the added LinkML file is not reported additive"; exit 1; }
tail -1 "$R/pr.out" | grep -q 'verdict: breaking' || { echo "check-semdiff: the last line does not give the verdict"; exit 1; }
# the Action and its docs
grep -q 'scripts/semdiff-pr.sh' action.yml || { echo "check-semdiff: action.yml does not run scripts/semdiff-pr.sh"; exit 1; }
for k in "using: composite" "fail-on:" "workspace:" "<!-- meta-ontology-semdiff -->" "GITHUB_STEP_SUMMARY"; do
  grep -q -- "$k" action.yml || { echo "check-semdiff: action.yml lacks $k"; exit 1; }
done
grep -q 'uses: ./' .github/workflows/ontology-diff.yml || { echo "check-semdiff: no workflow uses the action"; exit 1; }
grep -q 'semdiff' docs/github-action.md && grep -q 'docs/github-action.md' README.md || { echo "check-semdiff: docs/github-action.md or its README link is missing"; exit 1; }
echo "check-semdiff: the pull-request report lists both files with their verdicts and exits 1 on the breaking one"
