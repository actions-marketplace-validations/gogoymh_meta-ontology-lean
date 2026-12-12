"""Benchmarks behind bench/results/. Called by scripts/bench.sh.

Usage: python -I bench/run.py <repo root> <bench/data> <java executable>

Every measurement runs from stored files: the OAEI ontologies and reference
alignments (downloaded by bench/fetch.sh with checksums), the AI proposals in
bench/oaei/proposals/ (written once, never regenerated here), the fresh
Ontology Anything pair in bench/fresh/, the public ontologies of bench/wild/
(two of them downloaded by bench/fetch.sh), and generated data that is committed.
No model is called. HermiT (bundled with owlready2) is the reference reasoner
and runs only here.
"""
import json, os, random, re, shutil, subprocess, sys, time

ROOT, DATA, JAVA = sys.argv[1], sys.argv[2], sys.argv[3]
MO = os.path.join(ROOT, ".lake/build/bin/meta-ontology")
BT = os.path.join(ROOT, ".lake/build/bin/bench-tool")
RES = os.path.join(ROOT, "bench/results")
WORK = os.path.join(DATA, "work")
os.makedirs(RES, exist_ok=True)
NAMES = {"cmt": "cmt", "conference": "Conference", "confof": "confOf", "edas": "edas",
         "ekaw": "ekaw", "iasted": "iasted", "sigkdd": "sigkdd"}
PAIRS = sorted(f[:-5] for f in os.listdir(os.path.join(ROOT, "bench/oaei/proposals")))


def log(msg):
    print(f"[bench] {msg}", file=sys.stderr, flush=True)


def write(name, obj):
    with open(os.path.join(RES, name), "w") as fh:
        json.dump(obj, fh, indent=1, sort_keys=True, ensure_ascii=False)
        fh.write("\n")


def onto_key(name):
    return name.lower()


def local(iri):
    return re.split(r"[#/]", iri)[-1]


def read_ra1(pair):
    o1, o2 = pair.split("-")
    text = open(os.path.join(DATA, "oaei/ref", f"{o1}-{o2}.rdf")).read()
    cells = re.findall(r"<entity1 rdf:resource=[\"']([^\"']+)[\"']\s*/>\s*<entity2 rdf:resource=[\"']([^\"']+)[\"']\s*/>.*?<relation>([^<]+)</relation>", text, re.S)
    return [(local(a), local(b), r.strip()) for a, b, r in cells]


def make_ws(dirname, pair, mappings=None, decisions=None, cases=None):
    d = os.path.join(WORK, dirname)
    if os.path.exists(d):
        shutil.rmtree(d)
    for o in pair.split("-"):
        od = os.path.join(d, "ontologies", onto_key(o))
        os.makedirs(od)
        shutil.copy(os.path.join(DATA, "oaei/nt", NAMES[onto_key(o)] + ".nt"), os.path.join(od, "o.nt"))
        if cases and o in cases:
            json.dump({"cases": cases[o]}, open(os.path.join(od, "cases.json"), "w"))
    if mappings is not None:
        os.makedirs(os.path.join(d, "mappings"))
        json.dump({"mappings": mappings}, open(os.path.join(d, "mappings/m.json"), "w"))
    if decisions is not None:
        os.makedirs(os.path.join(d, "decisions"))
        json.dump({"mappings": decisions}, open(os.path.join(d, "decisions/d.json"), "w"))
    return d


def check(ws, kernel=False):
    out = ws + "-out"
    args = [MO, "check", ws, "--out", out, "--lang", "en"] + ([] if kernel else ["--no-kernel"])
    p = subprocess.run(args, capture_output=True, text=True)
    if p.returncode not in (0, 1):
        raise RuntimeError(p.stderr[-2000:])
    return json.load(open(os.path.join(out, "report.json")))


def proposals(pair):
    o1, o2 = pair.split("-")
    raw = json.load(open(os.path.join(ROOT, "bench/oaei/proposals", pair + ".json")))
    return [{"from": f"{onto_key(o1)}:{x['a']}", "to": f"{onto_key(o2)}:{x['b']}", "relation": "same",
             "confidence": x["confidence"], "by": "ai"} for x in raw]


def label_pair(row):
    return (row["source"].lower(), row["target"].lower())


def norm_pairs(pair, items):
    o1, o2 = pair.split("-")
    out = set()
    for a, b in items:
        out.add((f"{onto_key(o1)}:{a}".lower(), f"{onto_key(o2)}:{b}".lower()))
    return out


def prf(sel, ref):
    tp = len(sel & ref)
    p = tp / len(sel) if sel else 0.0
    r = tp / len(ref) if ref else 0.0
    f = 2 * p * r / (p + r) if p + r else 0.0
    return tp, p, r, f


def selected_same(report):
    out = set()
    for m in report["mappings"]:
        if m["relation"] == "same":
            a, b = label_pair(m)
            out.add((a, b))
            out.add((b, a))
    return out


# ---------------------------------------------------------------- OAEI (criterion 6)
_CLASSES = {}


def classes_of(k):
    if k not in _CLASSES:
        s = set()
        for line in open(os.path.join(DATA, "oaei/nt", NAMES[k] + ".nt")):
            m = re.match(r"<([^>]+)> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://www.w3.org/2002/07/owl#Class> \.", line)
            if m:
                s.add(local(m.group(1)).lower())
        _CLASSES[k] = s
    return _CLASSES[k]


def oaei():
    """Class mappings made without a person, against the class correspondences of ra1."""
    rows = []
    tot = {k: [0, 0, 0] for k in ("kept_same", "same_or_weakened", "proposals")}
    resid = cons = 0
    for pair in PAIRS:
        o1, o2 = [onto_key(x) for x in pair.split("-")]
        is_cls = lambda x: x[0].split(":", 1)[1] in classes_of(o1)
        ref = {x for x in norm_pairs(pair, [(a, b) for a, b, r in read_ra1(pair) if r == "="]) if is_cls(x)}
        rep = check(make_ws(f"oaei-{pair}", pair, mappings=proposals(pair)))
        same, weak = set(), set()
        for m in rep["mappings"]:
            a, b = label_pair(m)
            if not a.startswith(o1 + ":"):
                a, b = b, a
            if m["relation"] == "same":
                same.add((a, b))
            elif m["proposed_relation"] == "same" and m["reason"] == "weakened_new_rule":
                weak.add((a, b))
        raw = {x for x in ((m["from"].lower(), m["to"].lower()) for m in proposals(pair)) if is_cls(x)}
        variants = {"kept_same": same, "same_or_weakened": same | weak, "proposals": raw}
        row = {"pair": pair, "reference": len(ref)}
        for k, sel in variants.items():
            tp, p, r, f = prf(sel, ref)
            t = tot[k]; t[0] += tp; t[1] += len(sel); t[2] += len(ref)
            row[k] = {"selected": len(sel), "correct": tp, "precision": round(p, 3), "recall": round(r, 3), "f1": round(f, 3)}
        s = rep["summary"]["residual"]
        row["residual"] = s["count"]; row["candidates"] = s["of"]; row["status"] = rep["summary"]["status"]
        resid += s["count"]; cons += s["of"]
        rows.append(row)
        log(f"oaei {pair}: kept-same F1 {row['kept_same']['f1']}")
    micro = {}
    for k, (tp, sel, ref) in tot.items():
        p = tp / sel if sel else 0.0
        r = tp / ref if ref else 0.0
        micro[k] = {"precision": round(p, 3), "recall": round(r, 3), "f1": round(2 * p * r / (p + r) if p + r else 0.0, 3),
                    "correct": tp, "selected": sel, "reference": ref}
    out = {"compared_with": "OAEI Conference ra1: the '=' correspondences between classes (majority vote of three assessors)",
           "proposals": "bench/oaei/proposals/*.json, written once by an AI that saw only bench/data/summaries (never ra1)",
           "measured": "kept_same: the class mappings meta-ontology keeps as 'same' after its checks (the result). "
                       "same_or_weakened: also counts proposals it kept with a weaker relation because 'same' added a rule. "
                       "proposals: the stored proposals before any check.",
           "pairs": len(PAIRS), "f1": micro["kept_same"]["f1"], "precision": micro["kept_same"]["precision"],
           "recall": micro["kept_same"]["recall"], "micro": micro,
           "residual_rate": round(resid / cons, 3) if cons else 0.0, "residual": resid, "candidates": cons,
           "target_f1": 0.667, "meets_target": micro["kept_same"]["f1"] > 0.667, "rows": rows}
    write("oaei.json", out)
    return out


# ---------------------------------------------------------------- ra1 table and HermiT (criterion 7)
HERMIT = r'''
import json, sys, owlready2
owlready2.JAVA_EXE = sys.argv[1]
spec = json.load(open(sys.argv[2]))
def load(world, path):
    return world.get_ontology("file://" + path).load(format="ntriples")
def reason(world):
    try:
        owlready2.sync_reasoner_hermit(world, infer_property_values=False, debug=0)
        return True
    except owlready2.OwlReadyInconsistentOntologyError:
        return False
def named(o):
    return [c for c in o.classes() if c.iri.startswith(o.base_iri.rstrip("#/"))]
def ancestors(world, o):
    out = {}
    nothing = set(world.inconsistent_classes())
    for c in named(o):
        if c in nothing:
            continue
        out[c.name] = sorted(a.name for a in c.ancestors() if a is not c and a in set(named(o)) and a not in nothing)
    return out
res = {}
alone = {}
for key, path in spec["ontologies"].items():
    w = owlready2.World()
    o = load(w, path)
    ok = reason(w)
    alone[key] = {"consistent": ok, "unsat": sorted(c.name for c in w.inconsistent_classes() if c in set(named(o))),
                  "anc": ancestors(w, o) if ok else {}}
res["alone"] = alone
pairs = {}
for pair, p in spec["pairs"].items():
    w = owlready2.World()
    a = load(w, spec["ontologies"][p["o1"]]); b = load(w, spec["ontologies"][p["o2"]])
    with a:
        for x, y in p["eq"]:
            cx = a[x] if a[x] is not None else None
            cy = b[y] if b[y] is not None else None
            if cx is None or cy is None:
                continue
            if isinstance(cx, owlready2.ThingClass) and isinstance(cy, owlready2.ThingClass):
                cx.equivalent_to.append(cy)
            elif isinstance(cx, owlready2.PropertyClass) and isinstance(cy, owlready2.PropertyClass) and type(cx) == type(cy):
                cx.equivalent_to.append(cy)
    ok = reason(w)
    nothing = set(w.inconsistent_classes())
    pairs[pair] = {"consistent": ok,
                   "unsat": sorted([p["o1"] + ":" + c.name for c in named(a) if c in nothing] + [p["o2"] + ":" + c.name for c in named(b) if c in nothing]),
                   "anc": {p["o1"]: ancestors(w, a) if ok else {}, p["o2"]: ancestors(w, b) if ok else {}}}
res["pairs"] = pairs
json.dump(res, open(sys.argv[3], "w"))
'''


def venv_python():
    return os.path.join(ROOT, "bench/.venv/bin/python")


def run_hermit(spec):
    sp = os.path.join(WORK, "hermit-spec.json")
    out = os.path.join(WORK, "hermit-out.json")
    script = os.path.join(WORK, "hermit_run.py")
    open(script, "w").write(HERMIT)
    json.dump(spec, open(sp, "w"))
    p = subprocess.run([venv_python(), "-I", script, JAVA, sp, out], capture_output=True, text=True)
    if p.returncode != 0:
        raise RuntimeError(p.stderr[-3000:])
    return json.load(open(out))


def reasoner_copy(k):
    """The N-Triples of an ontology with xsd:date and xsd:time replaced by rdfs:Literal:
    HermiT rejects both (they are not in the OWL 2 datatype map)."""
    out = os.path.join(WORK, "hermit-" + k + ".nt")
    with open(out, "w") as fh:
        for line in open(os.path.join(DATA, "oaei/nt", NAMES[k] + ".nt")):
            for dt in ("date", "time"):
                line = line.replace(f"<http://www.w3.org/2001/XMLSchema#{dt}> .", "<http://www.w3.org/2000/01/rdf-schema#Literal> .")
            fh.write(line)
    return out


def ra1_table():
    spec = {"ontologies": {k: reasoner_copy(k) for k in NAMES}, "pairs": {}}
    rows = []
    ours = {}
    for pair in PAIRS:
        o1, o2 = [onto_key(x) for x in pair.split("-")]
        cells = read_ra1(pair)
        eq = [(a, b) for a, b, r in cells if r == "="]
        spec["pairs"][pair] = {"o1": o1, "o2": o2, "eq": eq}
        decs = [{"from": f"{o1}:{a}", "to": f"{o2}:{b}", "relation": "same"} for a, b in eq]
        ws = make_ws(f"ra1-{pair}", pair, decisions=decs)
        rep = check(ws)
        facts = json.loads(subprocess.run([BT, "merge", ws], capture_output=True, text=True, check=True).stdout)
        ours[pair] = facts
        st = rep["summary"]["status"]
        rows.append({"pair": pair, "mappings": len(eq), "match": st["match"], "difference": st["difference"],
                     "conflict": st["conflict"], "unconfirmed": st["unconfirmed"],
                     "merge_empty_classes": len([u for u in facts["unsat_merged"] if u not in facts["unsat_alone"]]),
                     "new_subclass_rules": len(facts["new_sub"]),
                     "items": len(rep["items"])})
        log(f"ra1 {pair}: {st}")
    t0 = time.time()
    h = run_hermit(spec)
    log(f"hermit: {time.time() - t0:.1f} s")
    agree_unsat = True
    unsat_rows = []
    tp = fp = fn = 0
    for pair in PAIRS:
        o1, o2 = [onto_key(x) for x in pair.split("-")]
        hp = h["pairs"][pair]
        our_unsat = {u.lower() for u in ours[pair]["unsat_merged"]}
        h_unsat = {u.lower() for u in hp["unsat"]}
        missing = sorted(our_unsat - h_unsat)
        if missing or not hp["consistent"] and our_unsat:
            agree_unsat = agree_unsat and not missing
        unsat_rows.append({"pair": pair, "ours": len(our_unsat), "hermit": len(h_unsat),
                           "ours_not_hermit": missing, "hermit_consistent": hp["consistent"]})
        # new subclass rules among one ontology's classes
        h_new = set()
        for o in (o1, o2):
            al = h["alone"][o]["anc"]
            for c, ancs in hp["anc"][o].items():
                if c not in al:
                    continue
                for a in ancs:
                    if a not in al[c] and a != "Thing":
                        h_new.add((f"{o}:{c}".lower(), f"{o}:{a}".lower()))
        o_new = {(a.lower(), b.lower()) for a, b in ours[pair]["new_sub"]}
        o_new = {x for x in o_new if x[0] not in h_unsat}
        tp += len(o_new & h_new); fp += len(o_new - h_new); fn += len(h_new - o_new)
    prec = tp / (tp + fp) if tp + fp else 1.0
    rec = tp / (tp + fn) if tp + fn else 1.0
    out = {"rows": rows, "unsat": unsat_rows, "unsat_all_agree_with_hermit": agree_unsat,
           "reasoner_note": "xsd:date and xsd:time are read as rdfs:Literal by HermiT, which rejects both; data ranges take no part in the class reasoning compared here",
           "new_rule_check": {"compared_with": "HermiT (owlready2 0.47) on the same merge; subclass rules between named classes of one ontology",
                              "true_positive": tp, "false_positive": fp, "false_negative": fn,
                              "precision": round(prec, 3), "recall": round(rec, 3)}}
    write("ra1.json", out)
    return out


# ---------------------------------------------------------------- 1,000 random core ontologies (criterion 8)
def hermit_classify(nt_path):
    """Run the HermiT jar bundled with owlready2 on an N-Triples file, the way
    owlready2 calls it, and return (subclass pairs, equivalence groups)."""
    import importlib.util
    spec = subprocess.run([venv_python(), "-I", "-c", "import owlready2, os; print(os.path.dirname(owlready2.__file__))"],
                          capture_output=True, text=True, check=True).stdout.strip()
    h = os.path.join(spec, "hermit")
    p = subprocess.run([JAVA, "-Xmx2000M", "-cp", f"{h}:{h}/HermiT.jar", "org.semanticweb.HermiT.cli.CommandLine",
                        "-c", "-O", "-D", "-I", "file://" + nt_path], capture_output=True, text=True)
    if p.returncode != 0:
        raise RuntimeError(p.stderr[-2000:])
    subs, eqs = [], []
    for line in p.stdout.splitlines():
        ids = re.findall(r"<([^>]+)>", line)
        if line.startswith("SubClassOf(") and len(ids) == 2:
            subs.append((ids[0], ids[1]))
        elif line.startswith("EquivalentClasses("):
            eqs.append(ids)
    return subs, eqs


def random_core(n=1000, seed=20261212):
    rnd = random.Random(seed)
    items = []
    for _ in range(n):
        nc = rnd.randint(4, 9)
        npr = rnd.randint(1, 3)
        rules = []
        for _ in range(rnd.randint(nc - 2, nc + 4)):
            a, b = rnd.sample(range(nc), 2)
            rules.append({"kind": "sub", "args": [a, b]})
        for _ in range(rnd.randint(0, 3)):
            a, b = rnd.sample(range(nc), 2)
            rules.append({"kind": "disj", "args": [a, b]})
        for _ in range(rnd.randint(0, 2)):
            if npr > 1:
                p, q = rnd.sample(range(npr), 2)
                rules.append({"kind": "subProp", "args": [nc + p, nc + q]})
        for _ in range(rnd.randint(0, 3)):
            rules.append({"kind": rnd.choice(["dom", "rng"]), "args": [nc + rnd.randrange(npr), rnd.randrange(nc)]})
        claims = []
        for _ in range(4):
            kind = rnd.choice(["sub", "sub", "disj", "empty"])
            if kind == "empty":
                claims.append({"kind": "empty", "args": [rnd.randrange(nc)]})
            else:
                a, b = rnd.sample(range(nc), 2)
                claims.append({"kind": kind, "args": [a, b]})
        items.append({"rules": rules, "claims": claims})
    inp = os.path.join(WORK, "random-in.json")
    json.dump({"items": items}, open(inp, "w"))
    ours = json.loads(subprocess.run([BT, "judge", inp], capture_output=True, text=True, check=True).stdout)
    # the same rules as OWL, one namespace per ontology, all in one file
    T = "http://www.w3.org/1999/02/22-rdf-syntax-ns#type"
    OWL = "http://www.w3.org/2002/07/owl#"
    RDFS = "http://www.w3.org/2000/01/rdf-schema#"
    lines = [f"<http://meta-ontology.bench/random> <{T}> <{OWL}Ontology> ."]
    def c(k, i): return f"<http://meta-ontology.bench/r{k}#c{i}>"
    def q(k, j): return f"<http://meta-ontology.bench/r{k}#q{j}>"
    queries = []
    for k, it in enumerate(items):
        ids = set()
        for r in it["rules"]:
            ids.update(r["args"])
        for cl in it["claims"]:
            ids.update(cl["args"])
        props = {a for r in it["rules"] for a in (r["args"][:1] if r["kind"] in ("dom", "rng") else r["args"] if r["kind"] == "subProp" else [])}
        for i in sorted(ids - props):
            lines.append(f"{c(k, i)} <{T}> <{OWL}Class> .")
        for i in sorted(props):
            lines.append(f"{c(k, i)} <{T}> <{OWL}ObjectProperty> .")
        for r in it["rules"]:
            a = r["args"]
            pred = {"sub": RDFS + "subClassOf", "disj": OWL + "disjointWith", "subProp": RDFS + "subPropertyOf",
                    "dom": RDFS + "domain", "rng": RDFS + "range"}[r["kind"]]
            lines.append(f"{c(k, a[0])} <{pred}> {c(k, a[1])} .")
        row = []
        for j, cl in enumerate(it["claims"]):
            a = cl["args"]
            if cl["kind"] == "disj":
                lines += [f"{q(k, j)} <{T}> <{OWL}Class> .", f"{q(k, j)} <{OWL}equivalentClass> _:i{k}x{j} .",
                          f"_:i{k}x{j} <{T}> <{OWL}Class> .",
                          f"_:i{k}x{j} <{OWL}intersectionOf> _:l{k}x{j}a .",
                          f"_:l{k}x{j}a <http://www.w3.org/1999/02/22-rdf-syntax-ns#first> {c(k, a[0])} .",
                          f"_:l{k}x{j}a <http://www.w3.org/1999/02/22-rdf-syntax-ns#rest> _:l{k}x{j}b .",
                          f"_:l{k}x{j}b <http://www.w3.org/1999/02/22-rdf-syntax-ns#first> {c(k, a[1])} .",
                          f"_:l{k}x{j}b <http://www.w3.org/1999/02/22-rdf-syntax-ns#rest> <http://www.w3.org/1999/02/22-rdf-syntax-ns#nil> ."]
                row.append(("empty", q(k, j)[1:-1]))
            elif cl["kind"] == "empty":
                row.append(("empty", c(k, a[0])[1:-1]))
            else:
                row.append(("sub", c(k, a[0])[1:-1], c(k, a[1])[1:-1]))
        queries.append(row)
    nt = os.path.join(WORK, "random.nt")
    open(nt, "w").write("\n".join(lines) + "\n")
    t0 = time.time()
    subs, eqs = hermit_classify(nt)
    log(f"hermit random: {time.time() - t0:.1f} s")
    nothing = OWL + "Nothing"
    up = {}
    for x, y in subs:
        up.setdefault(x, set()).add(y)
    empty = set()
    for g in eqs:
        for x in g:
            for y in g:
                if x != y:
                    up.setdefault(x, set()).add(y)
        if nothing in g:
            empty.update(g)
    def ancestors(x):
        seen, todo = set(), [x]
        while todo:
            z = todo.pop()
            for w in up.get(z, ()):
                if w not in seen:
                    seen.add(w); todo.append(w)
        return seen
    hermit = []
    for row in queries:
        out = []
        for qq in row:
            if qq[0] == "empty":
                out.append(qq[1] in empty or nothing in ancestors(qq[1]))
            else:
                out.append(qq[1] in empty or nothing in ancestors(qq[1]) or qq[2] in ancestors(qq[1]))
        hermit.append(out)
    total = agree = undecided = proved = 0
    disagreements = []
    for k, (o, h) in enumerate(zip(ours, hermit)):
        for j, (v, e) in enumerate(zip(o, h)):
            total += 1
            if v == "undecided":
                undecided += 1
            if (v == "proved") == e and v != "undecided":
                agree += 1
            else:
                disagreements.append({"ontology": k, "claim": items[k]["claims"][j], "ours": v, "hermit": e})
            proved += v == "proved"
    out = {"ontologies": n, "claims": total, "agree": agree, "undecided": undecided, "proved": proved,
           "refuted": total - proved - undecided, "seed": seed, "all_agree": agree == total,
           "disagreements": disagreements[:20],
           "compared_with": "HermiT (owlready2 0.47); claims: subclass, disjointness (as emptiness of the intersection), emptiness"}
    write("random.json", out)
    log(f"random: {agree} of {total} agree")
    return out


# ---------------------------------------------------------------- cross-question test (criterion 15)
def crossq():
    """Questions in one ontology's terms, moved along kept 'same' mappings, answered
    from the other ontology's data, compared with the answers in the first ontology's
    data. The data is generated from the reference alignment and committed in
    bench/crossq/ so the test can be rerun without generation."""
    base = os.path.join(ROOT, "bench/crossq")
    os.makedirs(base, exist_ok=True)
    rows = []
    for pair in PAIRS:
        o1, o2 = [onto_key(x) for x in pair.split("-")]
        f = os.path.join(base, pair + ".json")
        if not os.path.exists(f):
            eq = [(a, b) for a, b, r in read_ra1(pair) if r == "="]
            cls1 = sorted({a for a, _ in eq})
            data = {o1: [], o2: []}
            for a, b in eq:
                for k in range(2):
                    key = f"{pair}-{a}-{k}"
                    data[o1].append({"type": a, "key": key})
                    data[o2].append({"type": b, "key": key})
            json.dump({"pair": pair, "cases": data, "questions": [f"{o1}:{c}" for c in cls1]},
                      open(f, "w"), indent=1, sort_keys=True)
        spec = json.load(open(f))
        rep = check(make_ws(f"crossq-{pair}", pair, mappings=proposals(pair), cases=spec["cases"]))
        # answers: keys of each class, from the data the tool read (subclasses included)
        ws = os.path.join(WORK, f"crossq-{pair}")
        def keys_of(onto, cls):
            return {c["key"] for c in spec["cases"][onto] if c["type"].lower() == cls.lower()}
        def closure(onto, cls, anc):
            # keys of cls and of every class below it, from the reasoner-free reading: the rows' types
            out = set()
            for c in spec["cases"][onto]:
                if c["type"].lower() == cls.lower() or cls.lower() in anc.get(c["type"].lower(), set()):
                    out.add(c["key"])
            return out
        moved = correct = 0
        details = []
        sup = superclasses(pair)
        for m in rep["mappings"]:
            if m["relation"] != "same" or m["status"] not in ("match", "unconfirmed"):
                continue
            a, b = m["source"], m["target"]
            if not a.lower().startswith(o1 + ":"):
                a, b = b, a
            q = a.split(":", 1)[1]
            t = b.split(":", 1)[1]
            known2 = {c["key"] for c in spec["cases"][o2]}
            ref = closure(o1, q, sup[o1]) & known2
            got = closure(o2, t, sup[o2])
            if not ref and not got:
                continue
            moved += 1
            ok = ref == got
            correct += ok
            details.append({"question": f"{o1}:{q}", "moved_to": f"{o2}:{t}", "status": m["status"], "correct": ok})
        rows.append({"pair": pair, "moved": moved, "correct": correct,
                     "match_moved": sum(1 for d in details if d["status"] == "match"),
                     "match_correct": sum(1 for d in details if d["status"] == "match" and d["correct"]),
                     "wrong": [d for d in details if not d["correct"]][:5]})
    tot = sum(r["moved"] for r in rows)
    cor = sum(r["correct"] for r in rows)
    mm = sum(r["match_moved"] for r in rows)
    mc = sum(r["match_correct"] for r in rows)
    out = {"questions_moved": tot, "correct": cor, "match_moved": mm, "match_correct": mc,
           "all_match_answers_correct": mm == mc and mm > 0,
           "data": "bench/crossq/*.json: two cases per reference correspondence, typed on both sides; the question is a class of the first ontology",
           "answer_key": "the cases of a class and of every class HermiT places below it, in each ontology alone",
           "rows": rows}
    write("crossq.json", out)
    return out


_SUP = {}


def superclasses(pair):
    """Named superclasses of each class as HermiT classifies each ontology alone:
    the answer key does not depend on meta-ontology's own reading."""
    if not _SUP:
        h = run_hermit({"ontologies": {k: reasoner_copy(k) for k in NAMES}, "pairs": {}})
        for k, a in h["alone"].items():
            _SUP[k] = {c.lower(): {x.lower() for x in xs} for c, xs in a["anc"].items()}
    return {onto_key(o): _SUP[onto_key(o)] for o in pair.split("-")}


# ---------------------------------------------------------------- fresh Ontology Anything pair (criterion 16)
def fresh():
    base = os.path.join(ROOT, "bench/fresh")
    d = os.path.join(WORK, "fresh")
    if os.path.exists(d):
        shutil.rmtree(d)
    for g in ("library", "bookstore"):
        os.makedirs(os.path.join(d, "ontologies", g))
        shutil.copy(os.path.join(base, g, "property_graph.json"), os.path.join(d, "ontologies", g, "pg.json"))
    os.makedirs(os.path.join(d, "mappings"))
    shutil.copy(os.path.join(base, "proposals.json"), os.path.join(d, "mappings", "ai.json"))
    rep = check(d)
    gold = {tuple(x) for x in json.load(open(os.path.join(base, "reference.json")))["same"]}
    gold = {(a.lower(), b.lower()) for a, b in gold}
    sel = {x for x in selected_same(rep) if x[0].startswith("library:")}
    tp, p, r, f = prf(sel, gold)
    s = rep["summary"]
    out = {"pair": "library / bookstore, extracted by Ontology Anything offline (see bench/fresh/README.md)",
           "reference": sorted(gold), "kept_same": sorted(sel), "correct": tp,
           "precision": round(p, 3), "recall": round(r, 3), "f1": round(f, 3),
           "residual_rate": s["residual"]["rate"], "residual": s["residual"]["count"], "candidates": s["residual"]["of"],
           "status": s["status"]}
    write("fresh.json", out)
    return out


# ---------------------------------------------------------------- public ontologies never used before (criterion 26)
# (name, file): files in bench/wild/ are committed; the others are downloaded by
# bench/fetch.sh into bench/data/wild/ (no redistribution license stated)
WILD = [("bibo", "bibo.owl"), ("dcat", "dcat.ttl"), ("doap", "doap.rdf"), ("food", "food.rdf"),
        ("geo", "geo.rdf"), ("goodrelations", "goodrelations.owl"), ("org", "org.ttl"), ("pizza", "pizza.owl"),
        ("prov", "prov.ttl"), ("shacl", "shacl.ttl"), ("sioc", "sioc.rdf"), ("skos", "skos.rdf"),
        ("sosa", "sosa.ttl"), ("ssn", "ssn.ttl"), ("time", "time.ttl"), ("vcard", "vcard.ttl"), ("wine", "wine.rdf")]
OWL_NOTHING, OWL_THING = "http://www.w3.org/2002/07/owl#Nothing", "http://www.w3.org/2002/07/owl#Thing"
XSD = "http://www.w3.org/2001/XMLSchema#"
# the datatypes of the OWL 2 datatype map; HermiT rejects the other xsd types
OWL2_XSD = {"decimal", "integer", "nonNegativeInteger", "nonPositiveInteger", "positiveInteger", "negativeInteger",
            "long", "int", "short", "byte", "unsignedLong", "unsignedInt", "unsignedShort", "unsignedByte",
            "double", "float", "string", "normalizedString", "token", "language", "Name", "NCName", "NMTOKEN",
            "boolean", "hexBinary", "base64Binary", "anyURI", "dateTime", "dateTimeStamp"}


def wild_source(f):
    p = os.path.join(ROOT, "bench/wild", f)
    return p if os.path.exists(p) else os.path.join(DATA, "wild", f)


def to_ntriples(src, dst):
    """rdflib's reading of a Turtle or RDF/XML file as sorted N-Triples, blank
    nodes relabelled in a fixed order (the conversion step used before
    meta-ontology read these notations itself)."""
    import rdflib
    g = rdflib.Graph()
    g.parse(src, format="turtle" if src.endswith(".ttl") else "xml")
    out = rdflib.Graph()
    ids = {}
    def term(t):
        if isinstance(t, rdflib.BNode):
            if t not in ids:
                ids[t] = rdflib.BNode(f"b{len(ids)}")
            return ids[t]
        return t
    for a, b, c in sorted(g, key=lambda t: (isinstance(t[0], rdflib.BNode), str(t[0]), str(t[1]), str(t[2]))):
        out.add((term(a), b, term(c)))
    lines = sorted(set(out.serialize(format="nt").splitlines()))
    with open(dst, "w") as fh:
        fh.write("\n".join(l for l in lines if l.strip()) + "\n")
    return g


def reasoner_input(nt, dst):
    """The copy HermiT gets: no owl:imports (it would fetch them), and xsd
    datatypes outside the OWL 2 datatype map read as rdfs:Literal."""
    def fix(m):
        return m.group(0) if m.group(1) in OWL2_XSD else "<http://www.w3.org/2000/01/rdf-schema#Literal>"
    with open(dst, "w") as out:
        for line in open(nt):
            if "<http://www.w3.org/2002/07/owl#imports>" in line:
                continue
            out.write(re.sub(r"<http://www\.w3\.org/2001/XMLSchema#([A-Za-z]+)>", fix, line))


def hermit_hierarchy(nt):
    """HermiT's classification: subclass pairs and equivalence groups (with
    owl:Nothing for unsatisfiable classes)."""
    out = subprocess.run([venv_python(), "-I", "-c", "import owlready2, os; print(os.path.dirname(owlready2.__file__))"],
                         capture_output=True, text=True, check=True).stdout.strip()
    h = os.path.join(out, "hermit")
    p = subprocess.run([JAVA, "-Xmx3000M", "-cp", f"{h}:{h}/HermiT.jar", "org.semanticweb.HermiT.cli.CommandLine",
                        "-c", "-O", "-D", "-I", "file://" + nt], capture_output=True, text=True, timeout=600)
    if p.returncode != 0:
        raise RuntimeError(f"HermiT on {nt}: " + p.stderr[-2000:])
    sub, eq = set(), []
    for line in p.stdout.splitlines():
        ids = re.findall(r"<([^>]+)>", line)
        if line.startswith("SubClassOf(") and len(ids) == 2:
            sub.add((ids[0], ids[1]))
        elif line.startswith("EquivalentClasses("):
            eq.append(ids + ([OWL_NOTHING] if "owl:Nothing" in line else []) + ([OWL_THING] if "owl:Thing" in line else []))
    return sub, eq


def closure(sub, eq, classes):
    up = {}
    for a, b in sub:
        up.setdefault(a, set()).add(b)
    for g in eq:
        for a in g:
            for b in g:
                if a != b:
                    up.setdefault(a, set()).add(b)
    out = set()
    for c in classes:
        seen, todo = set(), [c]
        while todo:
            x = todo.pop()
            for y in up.get(x, ()):
                if y not in seen:
                    seen.add(y)
                    todo.append(y)
        out |= {(c, y) for y in seen if y != c}
    return out


# HermiT's subclass pairs this tool missed before it read value restrictions and
# intersection definitions (measured at commit 029181f, 2026-12-12)
MISSED_BEFORE = {"pizza": 155, "food": 70, "wine": 240}


def wild():
    import rdflib
    from rdflib.compare import isomorphic
    d = os.path.join(WORK, "wild")
    if os.path.exists(d):
        shutil.rmtree(d)
    os.makedirs(d)
    rows = []
    for name, f in WILD:
        src = wild_source(f)
        conv = os.path.join(d, name + ".nt")
        to_ntriples(src, conv)
        counts = {}
        for kind, path in (("direct", src), ("converted", conv)):
            ws = os.path.join(d, f"{kind}-{name}")
            os.makedirs(os.path.join(ws, "ontologies", name))
            shutil.copy(path, os.path.join(ws, "ontologies", name, os.path.basename(path)))
            t = time.time()
            rep = check(ws)
            secs = time.time() - t
            o = rep["ontologies"][0]
            counts[kind] = {k: o[k] for k in ("terms", "rules", "unread_count", "declarations")}
            counts[kind]["unread_files"] = len(o["unread_files"])
            if kind == "direct":
                direct_ws, direct_secs = ws, secs
        # the triples meta-ontology reads from the original, against rdflib's
        mine = subprocess.run([BT, "triples", src], capture_output=True, text=True, check=True).stdout
        g1 = rdflib.Graph().parse(data=mine, format="nt")
        g2 = rdflib.Graph().parse(conv, format="nt")
        iso = isomorphic(g1, g2)
        # HermiT on rdflib's conversion; ours from the original as read by check
        facts = json.loads(subprocess.run([BT, "classes", direct_ws], capture_output=True, text=True, check=True).stdout)[0]
        classes = {c for c in facts["classes"] if c.startswith("http")}
        ours_unsat = set(facts["unsat"])
        ours = {(a, b) for a, b in facts["sub"] if a in classes and b in classes and a not in ours_unsat}
        hin = os.path.join(d, name + ".hermit.nt")
        reasoner_input(conv, hin)
        t = time.time()
        sub, eq = hermit_hierarchy(hin)
        hsecs = time.time() - t
        h_unsat = set()
        for g in eq:
            if OWL_NOTHING in g:
                h_unsat |= {x for x in g if x != OWL_NOTHING}
        hs = {(a, b) for a, b in closure(sub, eq, classes)
              if a in classes and b in classes and b not in (OWL_THING, OWL_NOTHING) and a not in h_unsat}
        ours_cmp = {(a, b) for a, b in ours if a not in h_unsat}
        wrong, missed = sorted(ours_cmp - hs), sorted(hs - ours_cmp)
        same = counts["direct"] == counts["converted"] and counts["direct"]["unread_files"] == 0
        rows.append({"ontology": name, "file": f, "committed": os.path.dirname(src).endswith("bench/wild"),
                     "triples": len(g2), "direct": counts["direct"], "converted": counts["converted"],
                     "direct_equals_converted": same, "triples_isomorphic": iso,
                     "check_seconds": round(direct_secs, 2), "reasoner_seconds": round(hsecs, 1),
                     "classes": len(classes), "ours_sub": len(ours_cmp), "reasoner_sub": len(hs),
                     "ours_not_reasoner": len(wrong), "reasoner_not_ours": len(missed),
                     "ours_unsat": sorted(ours_unsat), "reasoner_unsat": sorted(h_unsat & classes),
                     "wrong_examples": wrong[:5], "missed_examples": missed[:5]})
        log(f"wild {name}: same {same}, isomorphic {iso}, sub ours {len(ours_cmp)} / HermiT {len(hs)}, "
            f"ours not HermiT {len(wrong)}, HermiT not ours {len(missed)}")
    out = {"ontologies": len(rows),
           "direct_equals_converted": all(r["direct_equals_converted"] for r in rows),
           "triples_isomorphic": all(r["triples_isomorphic"] for r in rows),
           "classes": sum(r["classes"] for r in rows),
           "ours_sub": sum(r["ours_sub"] for r in rows), "reasoner_sub": sum(r["reasoner_sub"] for r in rows),
           "ours_not_reasoner": sum(r["ours_not_reasoner"] for r in rows),
           "reasoner_not_ours": sum(r["reasoner_not_ours"] for r in rows),
           "reasoner_not_ours_by_ontology": {r["ontology"]: r["reasoner_not_ours"] for r in rows},
           "missed_total_before": sum(MISSED_BEFORE.values()),
           "missed_total_before_by_ontology": MISSED_BEFORE,
           "missed_total_before_commit": "029181f",
           "missed_total": sum(r["reasoner_not_ours"] for r in rows),
           "unread_by_ontology": {r["ontology"]: r["direct"]["unread_count"] for r in rows},
           "unsat_agree": all(r["ours_unsat"] == r["reasoner_unsat"] for r in rows),
           "max_check_seconds": max(r["check_seconds"] for r in rows),
           "compared_with": "HermiT (owlready2 0.47) on rdflib 7.6.0's N-Triples of each file, without owl:imports and with xsd datatypes outside the OWL 2 datatype map read as rdfs:Literal; subclass pairs between named classes of one ontology, that ontology alone",
           "direct_note": "direct: meta-ontology check on the published Turtle or RDF/XML file; converted: on rdflib's N-Triples of it; compared: terms, rules, unread rules, declarations",
           "rows": rows}
    write("wild.json", out)
    return out


if __name__ == "__main__":
    os.makedirs(WORK, exist_ok=True)
    t0 = time.time()
    steps = sys.argv[4:] or ["oaei", "ra1", "random", "crossq", "fresh", "wild"]
    times = {}
    for s in steps:
        t = time.time()
        globals()[{"oaei": "oaei", "ra1": "ra1_table", "random": "random_core", "crossq": "crossq", "fresh": "fresh", "wild": "wild"}[s]]()
        times[s] = round(time.time() - t, 1)
        log(f"{s}: {times[s]} s")
    json.dump(times, open(os.path.join(WORK, "step-times.json"), "w"))
