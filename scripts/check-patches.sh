#!/bin/sh
# Verdicts as native patches (MOL-121). Exits 0 only when
#   - `meta-ontology patch` on bench/patches/workspace (Turtle, LinkML, JSON
#     Schema, Neo4j OGS, OWL Functional, Manchester, OWL/XML, with a person's
#     decisions) writes each proved mapping as a snippet in the file of the side
#     that defines its subject, and at least 16 snippets read back as exactly the
#     proved rule, in Turtle, LinkML, OWL Functional, Manchester OWL and OWL/XML;
#     a snippet that cannot name a term of another vocabulary (JSON Schema, OGS)
#     is not offered and says why;
#   - on the demo (its expected report), every proved mapping whose subject is
#     read from N-Triples gets an N-Triples triple that reads back exactly;
#   - `semdiff` offers, for each rule a SQL, JSON Schema or Neo4j OGS file lost
#     (a key, a list of values, a subclass, a required value), a snippet in that
#     file's notation that reads back as exactly that rule;
#   - every offered snippet was read back (read_back = "exactly this rule").
# Seconds; no network.
set -eu
cd "$(dirname "$0")/.."
export PATH="/opt/homebrew/bin:$HOME/.elan/bin:$PATH"
lake build meta-ontology >/dev/null
T="$(pwd)/.lake/build/bin/meta-ontology"
OUT="$(mktemp -d "${TMPDIR:-/tmp}/meta-ontology-patches.XXXXXX")"
trap 'rm -rf "$OUT"' EXIT
"$T" patch bench/patches/workspace --out "$OUT/w" -o "$OUT/fixture.json" --md "$OUT/fixture.md" 2>"$OUT/fixture.log"
"$T" patch demo demo/expected/report.json --out "$OUT/d" -o "$OUT/demo.json" 2>"$OUT/demo.log"
F=bench/semdiff
for pair in shop:sql api:schema.json graph:neo4j.yaml; do
  n=${pair%%:*}; e=${pair#*:}
  set +e
  "$T" semdiff "$F/$n-v1.$e" "$F/$n-v2.$e" --no-kernel --out "$OUT/s-$n" -o "$OUT/semdiff-$n.json" 2>"$OUT/s-$n.log"
  code=$?
  set -e
  [ "$code" = 1 ] || { echo "check-patches: semdiff $n exited $code, expected 1 (breaking)"; tail -3 "$OUT/s-$n.log"; exit 1; }
done
python3 -I - "$OUT" <<'PY'
import json, sys
out = sys.argv[1]
J = lambda n: json.load(open(f"{out}/{n}.json"))
fx = J("fixture")
ok = [p for p in fx["patches"] if p.get("read_back") == "exactly this rule"]
bad = [p for p in fx["patches"] if "read_back" in p and p["read_back"] != "exactly this rule"]
assert not bad, f"offered snippets that do not read back exactly: {bad}"
assert len(ok) >= 16, f"only {len(ok)} snippets read back exactly"
forms = {p["form"] for p in ok}
need = {"Turtle", "LinkML", "OWL Functional", "Manchester OWL", "OWL/XML"}
assert need <= forms, f"no exact snippet in {need - forms}"
for p in ok:
    subj = p["rule"].replace("Nothing is both ", "").replace("Every ", "").split(" and ")[0].split(" is ")[0]
    assert subj.endswith(f"({p['ontology']})"), f"snippet in {p['ontology']} about {subj}"
kinds = {p["rule"].split()[0] for p in ok}
assert {"Every", "Nothing"} <= kinds, "no subclass or no disjointness snippet"
nots = [p for p in fx["patches"] if "none" in p]
assert all("another vocabulary" in p["none"] for p in nots), nots
want = {("hr", "Turtle", "Nothing is both Department (hr) and Person (staff)"),
        ("staff", "LinkML", "Every Worker (staff) is Worker (api)"),
        ("ox", "OWL/XML", "Every Company (ox) is Organization (mn)")}
got = {(p["ontology"], p["form"], p["rule"]) for p in ok}
assert want <= got, want - got
d = J("demo")
dok = [p for p in d["patches"] if p.get("read_back") == "exactly this rule"]
assert len(dok) >= 8 and all(p["form"] == "N-Triples" for p in dok), d["patches"]
assert any(p["rule"] == "Every Project (foaf) is Project (schema.org)" for p in dok), "no patch for the foaf Project verdict"
assert not [p for p in d["patches"] if "read_back" in p and p["read_back"] != "exactly this rule"]
seen = {}
for n, form in [("shop", "SQL DDL"), ("api", "JSON Schema"), ("graph", "Neo4j OGS")]:
    s = J(f"semdiff-{n}")
    assert s["lost"], n
    for x in s["lost"]:
        r = x["restore"]
        assert r and r.get("form") == form and r.get("read_back") == "exactly this rule", (n, x)
        seen.setdefault(form, []).append(x["kind"])
print(f"check-patches: {len(ok)} mapping snippets read back exactly in {', '.join(sorted(forms))}; "
      f"{len(dok)} on the demo; restores of lost rules: " +
      "; ".join(f"{f}: {', '.join(k)}" for f, k in seen.items()))
PY
