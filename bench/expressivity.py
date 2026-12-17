"""Expressivity map: which notation can state which rule, measured.

  python3 -I bench/expressivity.py           write bench/results/expressivity.json and the README table
  python3 -I bench/expressivity.py --check   rebuild both and exit 1 unless they equal the committed ones

Two measurements, no guesses:

1. Probes (`bench-tool expressivity`): each construct (subclass, disjointness,
   cardinality, keys, enums, property chains, inverse, edge properties, n-ary
   relations, ...) is written in each notation by the patch writer and read
   back by our own reader. A cell is
     expressed  the reading gives exactly that rule;
     partly     the reading gives the rule and more (LinkML `key` is also single-valued);
     reader gap the notation has a standard form, our reader does not read it back yet;
     lost       no form that our writer writes and our reader reads back.
   A notation with no probe for a construct leaves the cell blank.
2. Corpus: what ohi.dev's converter lost per rule kind when it turned the OWL
   ontologies of bench/ohi (W3C packages) and bench/results/ohi-wild.json into
   LinkML and Neo4j OGS, as measured by `meta-ontology conversion`.
"""
import json
import os
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
RES = os.path.join(ROOT, "bench", "results", "expressivity.json")
README = os.path.join(ROOT, "README.md")
START, END = "<!-- expressivity:start -->", "<!-- expressivity:end -->"
GROUP = ["Turtle", "N-Triples", "RDF/XML", "JSON-LD"]
COLUMNS = ["RDF", "OWL/XML", "OWL Functional", "Manchester OWL", "SHACL", "SQL DDL", "JSON Schema",
           "LinkML", "Neo4j OGS", "Ontology Anything"]
SHORT = {"OWL Functional": "OWL FSS", "Manchester OWL": "Manchester", "Ontology Anything": "Ontology Anything"}
MARK = {"expressed": "✓", "partly": "◐", "reader gap": "⚠", "lost": "✗"}


def status(cell):
    if cell["status"] == "expressed":
        return "expressed"
    if cell["status"] == "no writer":
        return "lost"
    why = cell.get("why", "")
    if "adds more than the intended rule" in why:
        return "partly"
    return "reader gap"


def probes(work):
    tool = os.path.join(ROOT, ".lake", "build", "bin", "bench-tool")
    out = subprocess.run([tool, "expressivity", work], capture_output=True, text=True, check=True).stdout
    cells = json.loads(out)["cells"]
    for c in cells:
        # the reason may name the throwaway folder: keep the result independent of it
        c["why"] = c.get("why", "").replace(work.rstrip("/") + "/", "")
        c["result"] = status(c)
    return cells


def corpus():
    rows = {}
    def add(target, by, key):
        t = rows.setdefault(target, {"lost_by_kind": {}, "lost_not_warned_by_kind": {}, "ontologies": 0,
                                     "original_rules": 0, "preserved": 0, "lost": 0})
        for k, n in (by.get("lost_by_kind") or {}).items():
            t["lost_by_kind"][k] = t["lost_by_kind"].get(k, 0) + n
        for k, n in (by.get("lost_not_warned_by_kind") or {}).items():
            t["lost_not_warned_by_kind"][k] = t["lost_not_warned_by_kind"].get(k, 0) + n
        t["ontologies"] += 1
        t["original_rules"] += by.get("original_rules", 0)
        t["preserved"] += by.get("preserved", 0)
        t["lost"] += by.get("lost", 0)
    ohi = json.load(open(os.path.join(ROOT, "bench", "results", "ohi.json")))
    for target, v in ohi["conversions"].items():
        add(target, v, ohi.get("ontology"))
    wild = json.load(open(os.path.join(ROOT, "bench", "results", "ohi-wild.json")))
    for r in wild["rows"]:
        for target, v in (r.get("conversions") or {}).items():
            add(target, v, r.get("ontology"))
    for t in rows.values():
        t["lost_by_kind"] = dict(sorted(t["lost_by_kind"].items()))
        t["lost_not_warned_by_kind"] = dict(sorted(t["lost_not_warned_by_kind"].items()))
    return dict(sorted(rows.items()))


def build():
    with tempfile.TemporaryDirectory(prefix="meta-ontology-expressivity.") as work:
        cells = probes(work)
    constructs = []
    for c in cells:
        if c["construct"] not in constructs:
            constructs.append(c["construct"])
    table = {}
    for k in constructs:
        row = {}
        for c in cells:
            if c["construct"] != k:
                continue
            row[c["form"]] = c["result"]
        table[k] = row
    # the four RDF syntaxes form one column when they agree on every construct
    same = all(len({table[k].get(f) for f in GROUP}) == 1 for k in constructs)
    return {
        "made_by": "bench/expressivity.py",
        "legend": {"expressed": "read back as exactly that rule", "partly": "read back as that rule and more",
                   "reader gap": "the notation has a standard form; our reader does not read it back yet",
                   "lost": "no form that our writer writes and our reader reads back"},
        "rdf_syntaxes_agree": same,
        "table": table,
        "counts": {s: sum(1 for c in cells if c["result"] == s) for s in MARK},
        "cells": cells,
        "corpus": corpus(),
        "corpus_note": "what ohi.dev's converter lost (meta-ontology conversion; bench/results/ohi.json and ohi-wild.json)",
    }


def render(d):
    t = d["table"]
    cols = COLUMNS if d["rdf_syntaxes_agree"] else GROUP + COLUMNS[1:]
    head = ["Construct"] + [("RDF¹" if c == "RDF" else SHORT.get(c, c)) for c in cols]
    L = ["| " + " | ".join(head) + " |", "|" + "---|" + ":-:|" * len(cols)]
    for k, row in t.items():
        cells = []
        for c in cols:
            v = row.get("Turtle") if c == "RDF" else row.get(c)
            cells.append(MARK.get(v, "") if v else "")
        L.append(f"| {k} | " + " | ".join(cells) + " |")
    n = d["counts"]
    L.append("")
    L.append(f"✓ read back as exactly that rule ({n['expressed']}) · ◐ that rule and more ({n['partly']}) · "
             f"⚠ the notation has it, our reader does not read it back yet ({n['reader gap']}) · "
             f"✗ no form our writer and reader share ({n['lost']}) · blank: not measured. "
             "¹ Turtle, N-Triples, RDF/XML and JSON-LD, identical. Each cell writes the construct with "
             "`meta-ontology`'s patch writer and reads it back (`bench-tool expressivity`).")
    parts = []
    for target, v in d["corpus"].items():
        top = sorted(v["lost_by_kind"].items(), key=lambda x: -x[1])[:6]
        name = {"linkml": "LinkML", "neo4j_ogs": "Neo4j OGS"}.get(target, target)
        parts.append(f"to {name}, {v['lost']} of {v['original_rules']} rules over {v['ontologies']} conversions "
                     f"({', '.join(f'{k} {n}' for k, n in top)})")
    L.append("")
    L.append("Lost by ohi.dev's converter on the measured corpus: " + "; ".join(parts) +
             " ([`expressivity.json`](bench/results/expressivity.json)).")
    return "\n".join(L)


def splice(text, block):
    if START not in text or END not in text:
        raise SystemExit(f"expressivity: README.md has no {START} ... {END} block")
    a = text.index(START) + len(START)
    b = text.index(END)
    return text[:a] + "\n" + block + "\n" + text[b:]


def main():
    check = "--check" in sys.argv[1:]
    subprocess.run(["lake", "build", "bench-tool"], cwd=ROOT, check=True, capture_output=True)
    d = build()
    text = json.dumps(d, indent=1, ensure_ascii=False) + "\n"
    readme = open(README).read()
    new_readme = splice(readme, render(d))
    if check:
        bad = []
        if not os.path.exists(RES) or open(RES).read() != text:
            bad.append("bench/results/expressivity.json differs from a fresh measurement")
        if new_readme != readme:
            bad.append("the README table differs from bench/results/expressivity.json")
        for b in bad:
            print(f"expressivity: {b}")
        if bad:
            raise SystemExit(1)
        print(f"expressivity: {len(d['cells'])} cells measured again, equal to bench/results/expressivity.json "
              f"and the README table ({d['counts']})")
        return
    open(RES, "w").write(text)
    open(README, "w").write(new_readme)
    print(f"expressivity: wrote {len(d['cells'])} cells ({d['counts']})")


if __name__ == "__main__":
    main()
