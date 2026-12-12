"""Schema repair loop across the trilogy, on documents with hand-written gold.

Each round:
  1. Ontology Anything extracts every document under the current schema (strict).
     A fact that breaks the schema is not dropped: it is moved to `held` as
     `schema_violation`, with its quote checked against the source.
  2. The Lean judge of Meta Ontology Lean is asked, for each held fact, whether the
     schema and the fact together have no model. The minimal rule set of each proof
     names the schema rule the fact breaks. Every proof is then written as a theorem
     and checked by the Lean kernel.
  3. A relation rule broken by at least two quoted facts, and by more facts than it
     admits, is rewritten to the type those facts show. Then the next round starts.
The output of every round is scored against the gold.

Arms: `gold` starts from the hand-written schema; `draft` starts from that schema
with three relation rules made wrong at random (seeded).

Usage: python trilogy_loop.py <oa> <strategy> <judgefacts> <mol dir> <domains dir> <work> <out.json> <seed> <arm> domain...
"""
import collections, copy, json, os, random, re, subprocess, sys
from concurrent.futures import ThreadPoolExecutor

OA, STRATEGY, JUDGE, MOL, DOMAINS, WORK, OUT = sys.argv[1:8]
WORK = os.path.abspath(WORK)
SEED, ARM = int(sys.argv[8]), sys.argv[9]
NAMES = sys.argv[10:]
MAX_ROUNDS = 4
TITLES = re.compile(r"^(dr|mr|mrs|ms|prof|professor)\.?\s+", re.I)


def norm(s):
    s = re.sub(r"\s+", " ", str(s)).strip().strip(".,;:").lower()
    return TITLES.sub("", s)


def mutate(schema, rng):
    """Three relation rules made wrong: source and target swapped, or one end set to another type."""
    types = [t["name"] for t in schema["entity_types"]]
    rels = schema["relation_types"]
    changes = []
    for i in rng.sample(range(len(rels)), min(3, len(rels))):
        r = rels[i]
        ops = ["wrong_source", "wrong_target"] + (["swap"] if r["source"] != r["target"] else [])
        op = rng.choice(ops)
        before = (r["source"], r["target"])
        if op == "swap":
            r["source"], r["target"] = r["target"], r["source"]
        elif op == "wrong_source":
            r["source"] = rng.choice([t for t in types if t not in before])
        else:
            r["target"] = rng.choice([t for t in types if t not in before])
        changes.append({"relation": r["name"], "op": op, "before": list(before), "after": [r["source"], r["target"]]})
    return changes


def wrong_ends(schema, gold_schema):
    g = {r["name"]: (r["source"], r["target"]) for r in gold_schema["relation_types"]}
    return sum((r["source"] != g[r["name"]][0]) + (r["target"] != g[r["name"]][1]) for r in schema["relation_types"])


def extract(args):
    path, schema_path, out = args
    for attempt in range(3):
        p = subprocess.run([OA, "extract", path, "-s", schema_path, "-m", "strict", "--strategy", STRATEGY,
                            "-f", "property_graph", "-o", out], capture_output=True, text=True)
        if p.returncode == 0 and os.path.exists(out):
            return json.load(open(out))
    raise RuntimeError(f"extract failed for {path}: {p.stderr[-400:]}")


def score(docs, outs):
    te = pe = ge = tr = pr = gr = 0
    for d, o in zip(docs, outs):
        alias = {}
        gold_e = set()
        for g in d["entities"]:
            gold_e.add((g["type"], g["key"]))
            for n in [g["key"], g["name"]] + list(g.get("aliases", [])):
                alias[norm(n)] = g["key"]
        canon = lambda n: alias.get(norm(n), norm(n))
        pred_e = {(e["type"], canon(e["properties"].get("name", ""))) for e in o["entities"]}
        names = {e["id"]: e["properties"].get("name", "") for e in o["entities"]}
        gold_r = {(r["type"], canon(r["source"]), canon(r["target"])) for r in d["relations"]}
        pred_r = {(r["type"], canon(names.get(r["source_id"], "")), canon(names.get(r["target_id"], ""))) for r in o["relations"]}
        te += len(pred_e & gold_e); pe += len(pred_e); ge += len(gold_e)
        tr += len(pred_r & gold_r); pr += len(pred_r); gr += len(gold_r)
    f = lambda t, p, g: {"correct": t, "found": p, "gold": g, "precision": round(t / p, 3) if p else 0.0,
                         "recall": round(t / g, 3) if g else 0.0, "f1": round(2 * t / (p + g), 3) if p + g else 0.0}
    return f(te, pe, ge), f(tr, pr, gr)


def lean_step(schema, outs, docs, tag):
    types = [t["name"] for t in schema["entity_types"]]
    tid = {t: i for i, t in enumerate(types)}
    rels = schema["relation_types"]
    rid = {r["name"]: len(types) + i for i, r in enumerate(rels)}
    rules, meaning = [], []
    for i in range(len(types)):
        for j in range(i + 1, len(types)):
            rules.append({"k": "disj", "a": [i, j]}); meaning.append(("disj", types[i], types[j]))
    for r in rels:
        if r["source"] in tid:
            rules.append({"k": "dom", "a": [rid[r["name"]], tid[r["source"]]]}); meaning.append(("source", r["name"], r["source"]))
        if r["target"] in tid:
            rules.append({"k": "rng", "a": [rid[r["name"]], tid[r["target"]]]}); meaning.append(("target", r["name"], r["target"]))
    cases, info, held_total, unresolved = [], {}, 0, 0
    for d, o in zip(docs, outs):
        by_name = collections.defaultdict(set)
        for e in o["entities"]:
            by_name[norm(e["properties"].get("name", ""))].add(e["type"])
        for k, h in enumerate(o.get("held", [])):
            if h.get("reason") != "schema_violation":
                continue
            held_total += 1
            prov = h.get("provenance") or {}
            prov = prov[0] if isinstance(prov, list) and prov else prov
            if h.get("kind") != "relation" or h.get("type") not in rid or not prov.get("verified") or " -> " not in h.get("name", ""):
                unresolved += 1
                continue
            s, t = h["name"].split(" -> ", 1)
            st, tt = by_name.get(norm(s), set()), by_name.get(norm(t), set())
            if len(st) != 1 or len(tt) != 1:
                unresolved += 1
                continue
            st, tt = next(iter(st)), next(iter(tt))
            cid = f"{d['id']}#{k}"
            cases.append({"id": cid, "facts": [{"k": "isA", "a": [0, tid[st]]}, {"k": "isA", "a": [1, tid[tt]]},
                                                {"k": "edge", "a": [rid[h["type"]], 0, 1]}]})
            info[cid] = {"doc": d["id"], "relation": h["type"], "source": s, "target": t, "source_type": st, "target_type": tt,
                         "quote": prov.get("evidence", "")}
    req = os.path.join(WORK, tag + ".judge.json")
    json.dump({"schema": rules, "cases": cases}, open(req, "w"))
    res = json.loads(subprocess.run([JUDGE, req], capture_output=True, text=True).stdout or "[]")
    against = collections.defaultdict(collections.Counter)
    theorems, proved_facts = {}, 0

    def lean_rule(r):
        if r["k"] in ("disj", "dom", "rng", "isA"):
            return f".{r['k']} {r['a'][0]} {r['a'][1]}"
        return f".edge {r['a'][0]} {r['a'][1]} {r['a'][2]}"

    findings = []
    for c in res:
        if not c["sets"]:
            continue
        proved_facts += 1
        x = info[c["id"]]
        facts = next(cs for cs in cases if cs["id"] == c["id"])["facts"]
        for st in c["sets"]:
            body = ", ".join([lean_rule(rules[i]) for i in st["schema"]] + [lean_rule(facts[i]) for i in st["facts"]])
            theorems.setdefault(body, len(theorems))
            for i in st["schema"]:
                side, rel, typ = meaning[i]
                if side in ("source", "target"):
                    against[(rel, side)][x[side + "_type"]] += 1
                    findings.append({**x, "breaks": f"{rel}.{side} = {typ}", "theorem": f"held_{theorems[body]}"})
    proof = os.path.join(WORK, tag + ".Proofs.lean")
    with open(proof, "w") as fh:
        fh.write("import MetaOntology\nopen MetaOntology\n\n")
        for body, n in theorems.items():
            fh.write(f"theorem held_{n} : Entails [{body}] (.incons) :=\n  proved_sound' (by decide +kernel)\n\n")
    kernel_ok = None
    if theorems:
        p = subprocess.run(["lake", "env", "lean", proof], cwd=MOL, capture_output=True, text=True)
        kernel_ok = p.returncode == 0 and "sorry" not in p.stdout + p.stderr and "error" not in p.stdout + p.stderr
    support = collections.Counter(r["type"] for o in outs for r in o["relations"])
    return {"held_schema_violations": held_total, "held_not_usable": unresolved, "facts_proved_against_schema": proved_facts,
            "theorems": len(theorems), "kernel_checked": kernel_ok, "findings": findings}, against, support


def repair(schema, against, support):
    changes = []
    for r in schema["relation_types"]:
        for side in ("source", "target"):
            c = against.get((r["name"], side))
            if not c:
                continue
            n = sum(c.values())
            if n >= 2 and n > support[r["name"]]:
                new = c.most_common(1)[0][0]
                if new != r[side]:
                    changes.append({"relation": r["name"], "end": side, "from": r[side], "to": new, "facts_against": n,
                                    "facts_admitted": support[r["name"]]})
                    r[side] = new
    return changes


def run(domain):
    base = os.path.join(DOMAINS, domain)
    gold_schema = json.load(open(os.path.join(base, "schema.json")))
    docs = json.load(open(os.path.join(base, "test", "gold.json")))["docs"]
    schema = copy.deepcopy(gold_schema)
    seeded = mutate(schema, random.Random(f"{domain}-{SEED}")) if ARM == "draft" else []
    tag0 = f"{domain}-{ARM}-s{SEED}"
    rounds = []
    for rnd in range(MAX_ROUNDS):
        tag = f"{tag0}-r{rnd}"
        d = os.path.join(WORK, tag)
        os.makedirs(d, exist_ok=True)
        sp = os.path.join(d, "schema.json")
        json.dump(schema, open(sp, "w"), indent=1)
        with ThreadPoolExecutor(6) as ex:
            outs = list(ex.map(extract, [(os.path.join(base, "test", x["file"]), sp, os.path.join(d, x["id"] + ".json")) for x in docs]))
        ent, rel = score(docs, outs)
        lean, against, support = lean_step(schema, outs, docs, tag)
        changes = repair(schema, against, support)
        rounds.append({"round": rnd, "wrong_relation_ends": wrong_ends(json.load(open(sp)), gold_schema), "entities": ent, "relations": rel,
                       "lean": lean, "repairs": changes})
        print(tag, "wrong ends", rounds[-1]["wrong_relation_ends"], "| ent f1", ent["f1"], "rel f1", rel["f1"], "P", rel["precision"], "R", rel["recall"],
              "| held", lean["held_schema_violations"], "proved", lean["facts_proved_against_schema"], "kernel", lean["kernel_checked"],
              "| repairs", [(c["relation"], c["end"], c["from"], "->", c["to"]) for c in changes], flush=True)
        if not changes:
            break
    return {"domain": domain, "arm": ARM, "seed": SEED, "seeded_wrong_rules": seeded, "rounds": rounds,
            "wrong_relation_ends_final": wrong_ends(schema, gold_schema)}


if __name__ == "__main__":
    os.makedirs(WORK, exist_ok=True)
    with ThreadPoolExecutor(min(2, len(NAMES))) as ex:
        rows = list(ex.map(run, NAMES))
    json.dump(rows, open(OUT, "w"), indent=1, ensure_ascii=False)
