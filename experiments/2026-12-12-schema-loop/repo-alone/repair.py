"""Schema repair loop driven by Lean-checked findings, on one ontology at a time.

A published ontology is taken as the reference. Wrong rules are added at random
(subclass, disjointness, domain, range). Then the loop runs:
  check -> every class the Lean judge proves necessarily empty, with the minimal
  rule set behind it (each one a theorem the Lean kernel checks) -> take one rule
  out -> check again, until nothing new is proved empty.

Two ways of choosing the rule:
  blind  the rule named by the most minimal rule sets; ties broken at random
  gate   the same, but only rules that were just proposed (the added ones) may go

Usage: python repair.py <meta-ontology> <terms> <dump> <nt dir> <work dir> <out.json> <seeds> name...
"""
import collections, json, os, random, re, shutil, subprocess, sys
from multiprocessing import Pool

EXE, TERMS, DUMP, NT, WORK, OUT = sys.argv[1:7]
SEEDS = int(sys.argv[7])
NAMES = sys.argv[8:]
RDFS = "http://www.w3.org/2000/01/rdf-schema#"
OWL = "http://www.w3.org/2002/07/owl#"
RDF = "http://www.w3.org/1999/02/22-rdf-syntax-ns#"
SUB, DISJ, DOM, RNG, EQ, TYPE = (f"<{RDFS}subClassOf>", f"<{OWL}disjointWith>", f"<{RDFS}domain>",
                                 f"<{RDFS}range>", f"<{OWL}equivalentClass>", f"<{RDF}type>")
LINE = re.compile(r"^(<[^>]+>) (<[^>]+>) (<[^>]+>) \.$")


def run_check(ws, lines, kernel=True):
    d = os.path.join(ws, "ontologies", "x")
    os.makedirs(d, exist_ok=True)
    with open(os.path.join(d, "x.nt"), "w") as fh:
        fh.write("\n".join(lines) + "\n")
    out = os.path.join(ws, "out")
    shutil.rmtree(out, ignore_errors=True)
    cmd = [EXE, "check", ws, "--out", out, "--lang", "en"] + ([] if kernel else ["--no-kernel"])
    p = subprocess.run(cmd, capture_output=True, text=True)
    rep = json.load(open(os.path.join(out, "report.json")))
    terms = json.loads(subprocess.run([TERMS, ws], capture_output=True, text=True).stdout)["terms"]
    iri = {t["id"]: t["iri"] for t in terms}
    items = []
    for it in rep["items"]:
        if it.get("mapping"):
            continue
        cf = it.get("claim_form") or {}
        items.append({"kind": it["kind"], "level": it.get("level"), "claim": (cf.get("kind"), tuple(iri.get(a, str(a)) for a in cf.get("args", []))),
                      "rules": [(r["rule"]["kind"], tuple(iri.get(a, str(a)) if isinstance(a, int) else str(a) for a in r["rule"]["args"])) for r in it["rules"]]})
    kernel_line = [l for l in p.stderr.splitlines() + p.stdout.splitlines() if "kernel" in l]
    return items, rep["ontologies"][0], kernel_line


def lines_for(rule, present):
    kind, a = rule
    if kind == "sub" and len(a) == 2:
        c = [f"<{a[0]}> {SUB} <{a[1]}> ."]
        if c[0] not in present:
            c = [f"<{a[0]}> {EQ} <{a[1]}> .", f"<{a[1]}> {EQ} <{a[0]}> ."]
    elif kind == "disj" and len(a) == 2:
        c = [f"<{a[0]}> {DISJ} <{a[1]}> .", f"<{a[1]}> {DISJ} <{a[0]}> ."]
    elif kind == "dom" and len(a) == 2:
        c = [f"<{a[0]}> {DOM} <{a[1]}> ."]
    elif kind == "rng" and len(a) == 2:
        c = [f"<{a[0]}> {RNG} <{a[1]}> ."]
    else:
        c = []
    return [x for x in c if x in present]


def make_faults(lines, derived_sub, rng):
    classes, props, oprops = set(), set(), set()
    for l in lines:
        m = LINE.match(l)
        if not m:
            continue
        s, p, o = m.groups()
        if p == TYPE and o in (f"<{OWL}Class>", f"<{RDFS}Class>"):
            classes.add(s)
        if p == TYPE and o in (f"<{OWL}ObjectProperty>", f"<{OWL}DatatypeProperty>", f"<{RDF}Property>"):
            props.add(s)
            if o == f"<{OWL}ObjectProperty>":
                oprops.add(s)
    classes, props, oprops = sorted(classes), sorted(props), sorted(oprops)
    present = set(lines)
    faults = []

    def add(kind, line):
        if line not in present and line not in [f[1] for f in faults]:
            faults.append((kind, line))
            return True
        return False

    def pick(kind, n, gen):
        tries = 0
        got = 0
        while got < n and tries < 200:
            tries += 1
            line = gen()
            if line and add(kind, line):
                got += 1

    if len(classes) >= 4:
        def g_sub():
            a, b = rng.sample(classes, 2)
            return None if (a[1:-1], b[1:-1]) in derived_sub else f"{a} {SUB} {b} ."
        def g_disj():
            a, b = rng.sample(classes, 2)
            return None if f"{b} {DISJ} {a} ." in present else f"{a} {DISJ} {b} ."
        pick("sub", 3, g_sub)
        pick("disj", 3, g_disj)
        if props:
            pick("dom", 1, lambda: f"{rng.choice(props)} {DOM} {rng.choice(classes)} .")
        if oprops:
            pick("rng", 1, lambda: f"{rng.choice(oprops)} {RNG} {rng.choice(classes)} .")
    return faults, len(classes)


def loop(ws, gold, faults, baseline, policy, rng):
    fault_lines = {f[1]: f[0] for f in faults}
    cur = list(gold) + [f[1] for f in faults]
    trace, removed_faults, removed_gold, stuck, kernel_proofs = [], [], [], False, 0
    for rnd in range(1, 80):
        items, onto, kl = run_check(ws, cur)
        new = [it for it in items if it["claim"] not in baseline]
        if not new and not onto.get("contradicts_itself"):
            trace.append({"round": rnd, "new_findings": 0})
            break
        kernel_proofs += sum(1 for it in new if it["level"] == "kernel proof")
        present = set(cur)
        blame = collections.Counter()
        for it in new:
            for r in it["rules"]:
                for l in lines_for(r, present):
                    if policy == "blind" or l in fault_lines:
                        blame[l] += 1
        if not blame:
            stuck = True
            trace.append({"round": rnd, "new_findings": len(new), "stuck": True})
            break
        top = max(blame.values())
        choice = rng.choice(sorted(l for l, c in blame.items() if c == top))
        cur.remove(choice)
        is_fault = choice in fault_lines
        (removed_faults if is_fault else removed_gold).append(choice)
        trace.append({"round": rnd, "new_findings": len(new), "all_kernel": all(it["level"] == "kernel proof" for it in new),
                      "took_out": choice, "was_wrong_rule": is_fault, "named_by": top})
    return {"policy": policy, "rounds": len(trace), "removed_wrong": len(removed_faults), "removed_right": len(removed_gold),
            "removed_wrong_kinds": [fault_lines[l] for l in removed_faults], "stuck": stuck, "kernel_proofs": kernel_proofs,
            "trace": trace, "final": cur}


def task(arg):
    name, seed = arg
    gold = [l for l in open(os.path.join(NT, name + ".nt")).read().splitlines() if l.strip()]
    ws0 = os.path.join(WORK, f"{name}-{seed}-base")
    items0, onto0, _ = run_check(ws0, gold, kernel=False)
    baseline = {it["claim"] for it in items0}
    d = json.loads(subprocess.run([DUMP, ws0], capture_output=True, text=True).stdout)[0]
    derived = {(a, b) for a, b in d["sub"]}
    rng = random.Random(f"{name}-{seed}")
    faults, n_classes = make_faults(gold, derived, rng)
    row = {"ontology": name, "seed": seed, "classes": n_classes, "rules": onto0["rules"], "unread": onto0["unread_count"],
           "empty_before": len(baseline), "wrong_rules": [{"kind": k, "line": l} for k, l in faults]}
    if not faults:
        return row
    ws = os.path.join(WORK, f"{name}-{seed}")
    items1, _, _ = run_check(ws, gold + [f[1] for f in faults], kernel=False)
    row["new_empty_after_wrong_rules"] = len([it for it in items1 if it["claim"] not in baseline])
    for policy in ("blind", "gate"):
        r = loop(os.path.join(WORK, f"{name}-{seed}-{policy}"), gold, faults, baseline, policy, random.Random(f"{name}-{seed}-{policy}"))
        final = r.pop("final")
        with open(os.path.join(WORK, f"{name}-{seed}-{policy}.final.nt"), "w") as fh:
            fh.write("\n".join(final) + "\n")
        row[policy] = r
    with open(os.path.join(WORK, f"{name}-{seed}.wrong.nt"), "w") as fh:
        fh.write("\n".join(gold + [f[1] for f in faults]) + "\n")
    print(name, seed, "wrong", len(faults), "| blind: wrong out", row["blind"]["removed_wrong"], "right out", row["blind"]["removed_right"],
          "rounds", row["blind"]["rounds"], "| gate: wrong out", row["gate"]["removed_wrong"], flush=True)
    return row


if __name__ == "__main__":
    os.makedirs(WORK, exist_ok=True)
    tasks = [(n, s) for n in NAMES for s in range(SEEDS)]
    with Pool(4) as pool:
        rows = pool.map(task, tasks, chunksize=1)
    json.dump(rows, open(OUT, "w"), indent=1)
    done = [r for r in rows if "blind" in r]
    tot = lambda f: sum(f(r) for r in done)
    print("runs", len(done), "wrong rules", tot(lambda r: len(r["wrong_rules"])),
          "| blind: wrong out", tot(lambda r: r["blind"]["removed_wrong"]), "right out", tot(lambda r: r["blind"]["removed_right"]),
          "| gate: wrong out", tot(lambda r: r["gate"]["removed_wrong"]))
