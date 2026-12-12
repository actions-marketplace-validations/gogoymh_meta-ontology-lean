"""Compares what `meta-ontology check` proposed on each recorded round 0 with the gold schemas.

Usage: python replay_check.py <this folder> <folder of replayed runs>
"""
import json, os, sys

HERE, WORK = sys.argv[1:3]


def ends(schema):
    return {r["name"]: (r["source"], r["target"]) for r in schema["relation_types"]}


bad = []
totals = {"draft": [0, 0], "gold": [0, 0]}  # runs, proposals
findings = kernel = 0
for tag in sorted(os.listdir(WORK)):
    out = os.path.join(WORK, tag, "out")
    if not os.path.isfile(os.path.join(out, "report.json")):
        continue
    domain, arm = tag.split("-")[:2]
    gold = ends(json.load(open(os.path.join(HERE, "gold-schemas", domain + ".json"))))
    rv = json.load(open(os.path.join(out, "report.json")))["schema_review"]
    props = rv["proposals"]
    totals[arm][0] += 1
    totals[arm][1] += len(props)
    for p in props:
        want = gold[p["relation"]][0 if p["end"] == "source" else 1]
        if p["to"] != want:
            bad.append(f"{tag}: {p['relation']} {p['end']} -> {p['to']}, the gold schema says {want}")
    for r in rv["rules"]:
        for f in r["facts"]:
            findings += 1
            kernel += f["level"] == "kernel proof"
    written = os.path.join(out, "schema", domain + ".json")
    if props and not os.path.isfile(written):
        bad.append(f"{tag}: proposals but no {written}")
    if not props and os.path.exists(written):
        bad.append(f"{tag}: no proposal but a revised schema was written")
    # the revised schema is the one the recorded loop extracted with in round 1
    r1 = os.path.join(HERE, "trilogy", "rounds", tag[:-1] + "1", "schema.json")
    if props and os.path.isfile(r1) and ends(json.load(open(written))) != ends(json.load(open(r1))):
        bad.append(f"{tag}: the revised schema differs from the recorded round 1 schema")
    print(f"{tag}: held {rv['held']}, used {rv['used']}, proved {rv['proved']}, proposals "
          + (", ".join(f"{p['relation']}.{p['end']} {p['from']}->{p['to']}" for p in props) or "none"))
print(f"replay: {totals['draft'][0]} runs from a wrong schema proposed {totals['draft'][1]} changes; "
      f"{totals['gold'][0]} runs from the gold schema proposed {totals['gold'][1]}; "
      f"{kernel} of {findings} findings checked by the kernel")
if totals["draft"] != [10, 23]:
    bad.append(f"expected 10 runs from a wrong schema with 23 proposals, got {totals['draft']}")
if totals["gold"] != [5, 0]:
    bad.append(f"expected 5 runs from the gold schema with no proposal, got {totals['gold']}")
if findings == 0 or kernel != findings:
    bad.append(f"{findings - kernel} of {findings} findings are not at the level kernel proof")
for b in bad:
    print("replay: FAIL " + b)
sys.exit(1 if bad else 0)
