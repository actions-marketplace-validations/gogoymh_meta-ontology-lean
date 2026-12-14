"""Benchmarks behind bench/results/. Called by scripts/bench.sh.

Usage:
  python -I bench/run.py [<repo root> <bench/data> <java executable>] [--only <name>] [steps...]

Every measurement runs from stored files: the OAEI ontologies and reference
alignments (downloaded by bench/fetch.sh with checksums), the AI proposals in
bench/oaei/proposals/ (written once, never regenerated here), the fresh
Ontology Anything pair in bench/fresh/, the public ontologies of bench/wild/
(two of them downloaded by bench/fetch.sh), generated data that is committed,
and deterministic self-contained fixtures for OWL 2 DL, multi-format, and AI
autonomy benchmarks. No model is called. HermiT (bundled with owlready2) is the
reference reasoner and runs only here.
"""
from concurrent.futures import ThreadPoolExecutor
import json, os, random, re, shutil, subprocess, sys, time

WORKERS = min(8, os.cpu_count() or 4)

ALL_STEPS = ["oaei", "ra1", "random", "crossq", "fresh", "wild", "owl2dl", "formats", "autonomy"]


def _default_java():
    env_java = os.environ.get("JAVA", "")
    if env_java:
        return env_java
    brew_java = "/opt/homebrew/opt/openjdk@21/bin/java"
    if os.path.exists(brew_java):
        return brew_java
    return shutil.which("java") or "java"


def parse_cli(argv):
    only = []
    pos = []
    i = 0
    while i < len(argv):
        a = argv[i]
        if a == "--only":
            if i + 1 >= len(argv):
                raise SystemExit("error: --only requires a benchmark name")
            only.extend(x.strip() for x in argv[i + 1].split(",") if x.strip())
            i += 2
        elif a.startswith("--only="):
            only.extend(x.strip() for x in a.split("=", 1)[1].split(",") if x.strip())
            i += 1
        elif a in ("-h", "--help"):
            print(f"Usage: bench/run.py [ROOT DATA JAVA] [--only <name>]\nBenchmarks: {', '.join(ALL_STEPS)}")
            raise SystemExit(0)
        else:
            pos.append(a)
            i += 1
    default_root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    if pos and pos[0] in ALL_STEPS:
        root, data, java = default_root, os.path.join(default_root, "bench/data"), _default_java()
        extra_steps = pos
    elif len(pos) >= 3:
        root, data, java = pos[0], pos[1], pos[2]
        extra_steps = pos[3:]
    elif not pos:
        root, data, java = default_root, os.path.join(default_root, "bench/data"), _default_java()
        extra_steps = []
    else:
        raise SystemExit(f"error: expected 0 or 3+ positional arguments (ROOT DATA JAVA), got {len(pos)}")
    steps = only or extra_steps or list(ALL_STEPS)
    unknown = [s for s in steps if s not in ALL_STEPS]
    if unknown:
        raise SystemExit(f"error: unknown benchmark(s): {', '.join(unknown)}. Valid: {', '.join(ALL_STEPS)}")
    return root, data, java, steps


ROOT, DATA, JAVA, CLI_STEPS = parse_cli(sys.argv[1:])
# Ensure elan/homebrew are on PATH for standalone --only runs that invoke Lean kernel checks
_elan = os.path.join(os.path.expanduser("~"), ".elan/bin")
for _p in (_elan, "/opt/homebrew/bin"):
    if os.path.isdir(_p) and _p not in os.environ.get("PATH", "").split(":"):
        os.environ["PATH"] = _p + ":" + os.environ.get("PATH", "")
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
    for k in NAMES:
        classes_of(k)

    def one(pair):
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
        counts = {}
        for k, sel in variants.items():
            tp, p, r, f = prf(sel, ref)
            counts[k] = (tp, len(sel), len(ref))
            row[k] = {"selected": len(sel), "correct": tp, "precision": round(p, 3), "recall": round(r, 3), "f1": round(f, 3)}
        s = rep["summary"]["residual"]
        row["residual"] = s["count"]; row["candidates"] = s["of"]; row["status"] = rep["summary"]["status"]
        log(f"oaei {pair}: kept-same F1 {row['kept_same']['f1']}")
        return row, counts, s["count"], s["of"]

    with ThreadPoolExecutor(max_workers=WORKERS) as ex:
        results = list(ex.map(one, PAIRS))
    rows = []
    tot = {k: [0, 0, 0] for k in ("kept_same", "same_or_weakened", "proposals")}
    resid = cons = 0
    for row, counts, r_cnt, c_cnt in results:
        rows.append(row)
        for k, (tp, sel_n, ref_n) in counts.items():
            t = tot[k]; t[0] += tp; t[1] += sel_n; t[2] += ref_n
        resid += r_cnt; cons += c_cnt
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

    def one(pair):
        o1, o2 = [onto_key(x) for x in pair.split("-")]
        cells = read_ra1(pair)
        eq = [(a, b) for a, b, r in cells if r == "="]
        decs = [{"from": f"{o1}:{a}", "to": f"{o2}:{b}", "relation": "same"} for a, b in eq]
        ws = make_ws(f"ra1-{pair}", pair, decisions=decs)
        rep = check(ws)
        facts = json.loads(subprocess.run([BT, "merge", ws], capture_output=True, text=True, check=True).stdout)
        st = rep["summary"]["status"]
        row = {"pair": pair, "mappings": len(eq), "match": st["match"], "difference": st["difference"],
               "conflict": st["conflict"], "unconfirmed": st["unconfirmed"],
               "merge_empty_classes": len([u for u in facts["unsat_merged"] if u not in facts["unsat_alone"]]),
               "new_subclass_rules": len(facts["new_sub"]),
               "items": len(rep["items"])}
        log(f"ra1 {pair}: {st}")
        return pair, {"o1": o1, "o2": o2, "eq": eq}, facts, row

    with ThreadPoolExecutor(max_workers=WORKERS) as ex:
        results = list(ex.map(one, PAIRS))
    rows = []
    ours = {}
    for pair, pspec, facts, row in results:
        spec["pairs"][pair] = pspec
        ours[pair] = facts
        rows.append(row)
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

    def one(pair):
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
        return {"pair": pair, "moved": moved, "correct": correct,
                "match_moved": sum(1 for d in details if d["status"] == "match"),
                "match_correct": sum(1 for d in details if d["status"] == "match" and d["correct"]),
                "wrong": [d for d in details if not d["correct"]][:5]}

    superclasses(PAIRS[0])
    with ThreadPoolExecutor(max_workers=WORKERS) as ex:
        rows = list(ex.map(one, PAIRS))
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


# ---------------------------------------------------------------- OWL 2 DL axioms vs HermiT (MOL-25 / MOL-27)
OWL2DL_PREFIX = (
    "@prefix owl: <http://www.w3.org/2002/07/owl#> .\n"
    "@prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> .\n"
    "@prefix rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#> .\n"
    "@prefix : <http://meta-ontology.bench/owl2dl#> .\n"
)

OWL2DL_CASES = [
    ("has_value_reverse", ["hasValue", "hasValRev"],
     OWL2DL_PREFIX + """
:Pizza a owl:Class .
:Region a owl:Class .
:France a :Region .
:Italy a :Region .
:locatedIn a owl:ObjectProperty .
:FrenchPizza a owl:Class ;
  owl:equivalentClass [ a owl:Class ;
    owl:intersectionOf ( :Pizza [ a owl:Restriction ; owl:onProperty :locatedIn ; owl:hasValue :France ] ) ] .
:ParisianPizza a owl:Class ;
  rdfs:subClassOf :Pizza , [ a owl:Restriction ; owl:onProperty :locatedIn ; owl:hasValue :France ] .
:ItalianPizza a owl:Class ;
  rdfs:subClassOf :Pizza , [ a owl:Restriction ; owl:onProperty :locatedIn ; owl:hasValue :Italy ] .
"""),
    ("some_values_reverse", ["someValuesFrom", "someValRev", "allValuesFrom"],
     OWL2DL_PREFIX + """
:Pizza a owl:Class .
:Topping a owl:Class .
:Cheese a owl:Class ; rdfs:subClassOf :Topping .
:Mozzarella a owl:Class ; rdfs:subClassOf :Cheese .
:Meat a owl:Class ; rdfs:subClassOf :Topping ; owl:disjointWith :Cheese .
:hasTopping a owl:ObjectProperty .
:CheeseyPizza a owl:Class ;
  owl:equivalentClass [ a owl:Class ;
    owl:intersectionOf ( :Pizza [ a owl:Restriction ; owl:onProperty :hasTopping ; owl:someValuesFrom :Cheese ] ) ] .
:Margherita a owl:Class ;
  rdfs:subClassOf :Pizza , [ a owl:Restriction ; owl:onProperty :hasTopping ; owl:someValuesFrom :Mozzarella ] .
:VegetarianPizza a owl:Class ;
  rdfs:subClassOf :Pizza , [ a owl:Restriction ; owl:onProperty :hasTopping ; owl:allValuesFrom :Cheese ] .
:ConflictingPizza a owl:Class ;
  rdfs:subClassOf :VegetarianPizza , [ a owl:Restriction ; owl:onProperty :hasTopping ; owl:someValuesFrom :Meat ] .
"""),
    ("union_of", ["unionOf"],
     OWL2DL_PREFIX + """
:Food a owl:Class .
:Topping a owl:Class ; rdfs:subClassOf :Food .
:Cheese a owl:Class ; rdfs:subClassOf :Topping .
:Meat a owl:Class ; rdfs:subClassOf :Topping .
:Vegetable a owl:Class ; rdfs:subClassOf :Topping ; owl:disjointWith :Meat .
:SavoryTopping a owl:Class ; owl:unionOf ( :Cheese :Meat ) .
:AllTopping a owl:Class ; owl:unionOf ( :Cheese :Meat :Vegetable ) .
"""),
    ("complement_of", ["complementOf"],
     OWL2DL_PREFIX + """
:Topping a owl:Class .
:Cheese a owl:Class ; rdfs:subClassOf :Topping .
:Meat a owl:Class ; rdfs:subClassOf :Topping ; owl:disjointWith :Cheese .
:NonCheese a owl:Class ; owl:complementOf :Cheese .
:ImpossibleCheese a owl:Class ;
  owl:equivalentClass [ a owl:Class ; owl:intersectionOf ( :Cheese :NonCheese ) ] .
"""),
    ("inverse_of", ["inverseOf"],
     OWL2DL_PREFIX + """
:Pizza a owl:Class .
:Topping a owl:Class .
:Cheese a owl:Class ; rdfs:subClassOf :Topping .
:hasTopping a owl:ObjectProperty ; owl:inverseOf :isToppingOf .
:isToppingOf a owl:ObjectProperty ; rdfs:range :Pizza ; rdfs:domain :Topping .
:ToppedItem a owl:Class ;
  rdfs:subClassOf [ a owl:Restriction ; owl:onProperty :hasTopping ; owl:someValuesFrom :Cheese ] .
"""),
    ("transitive_property", ["TransitiveProperty", "hasValue", "hasValRev"],
     OWL2DL_PREFIX + """
:Pizza a owl:Class .
:Region a owl:Class .
:locatedIn a owl:ObjectProperty , owl:TransitiveProperty .
:Alsace a :Region ; :locatedIn :France .
:France a :Region ; :locatedIn :Europe .
:Europe a :Region .
:EuropeanPizza a owl:Class ;
  owl:equivalentClass [ a owl:Class ;
    owl:intersectionOf ( :Pizza [ a owl:Restriction ; owl:onProperty :locatedIn ; owl:hasValue :Europe ] ) ] .
:FrenchPizza a owl:Class ;
  owl:equivalentClass [ a owl:Class ;
    owl:intersectionOf ( :Pizza [ a owl:Restriction ; owl:onProperty :locatedIn ; owl:hasValue :France ] ) ] .
:AlsatianPizza a owl:Class ;
  rdfs:subClassOf :Pizza , [ a owl:Restriction ; owl:onProperty :locatedIn ; owl:hasValue :Alsace ] .
"""),
    ("symmetric_property", ["SymmetricProperty"],
     OWL2DL_PREFIX + """
:Region a owl:Class .
:Person a owl:Class ; owl:disjointWith :Region .
:adjacentTo a owl:ObjectProperty , owl:SymmetricProperty ; rdfs:range :Region .
:BorderArea a owl:Class ;
  rdfs:subClassOf [ a owl:Restriction ; owl:onProperty :adjacentTo ; owl:someValuesFrom :Region ] .
:BadEntity a owl:Class ;
  rdfs:subClassOf :Person , [ a owl:Restriction ; owl:onProperty :adjacentTo ; owl:someValuesFrom :Region ] .
"""),
    ("combined_owl2dl", ["hasValue", "someValuesFrom", "someValRev", "hasValRev", "unionOf", "complementOf", "inverseOf", "TransitiveProperty", "SymmetricProperty"],
     OWL2DL_PREFIX + """
:Pizza a owl:Class .
:Topping a owl:Class .
:Cheese a owl:Class ; rdfs:subClassOf :Topping .
:Mozzarella a owl:Class ; rdfs:subClassOf :Cheese .
:Meat a owl:Class ; rdfs:subClassOf :Topping ; owl:disjointWith :Cheese .
:Region a owl:Class ; owl:disjointWith :Pizza .
:Alsace a :Region ; :locatedIn :France .
:France a :Region .
:hasTopping a owl:ObjectProperty ; owl:inverseOf :isToppingOf .
:isToppingOf a owl:ObjectProperty ; rdfs:range :Pizza .
:locatedIn a owl:ObjectProperty , owl:TransitiveProperty .
:adjacentTo a owl:ObjectProperty , owl:SymmetricProperty ; rdfs:range :Region .
:CheeseyPizza a owl:Class ;
  owl:equivalentClass [ a owl:Class ;
    owl:intersectionOf ( :Pizza [ a owl:Restriction ; owl:onProperty :hasTopping ; owl:someValuesFrom :Cheese ] ) ] .
:FrenchPizza a owl:Class ;
  owl:equivalentClass [ a owl:Class ;
    owl:intersectionOf ( :Pizza [ a owl:Restriction ; owl:onProperty :locatedIn ; owl:hasValue :France ] ) ] .
:AlsatianMargherita a owl:Class ;
  rdfs:subClassOf :Pizza ,
    [ a owl:Restriction ; owl:onProperty :hasTopping ; owl:someValuesFrom :Mozzarella ] ,
    [ a owl:Restriction ; owl:onProperty :locatedIn ; owl:hasValue :Alsace ] .
:AnyTopping a owl:Class ; owl:unionOf ( :Cheese :Meat ) .
:NonCheese a owl:Class ; owl:complementOf :Cheese .
:BorderRegion a owl:Class ;
  rdfs:subClassOf [ a owl:Restriction ; owl:onProperty :adjacentTo ; owl:someValuesFrom :Region ] .
:ImpossiblePizza a owl:Class ;
  rdfs:subClassOf :AlsatianMargherita , [ a owl:Restriction ; owl:onProperty :adjacentTo ; owl:someValuesFrom :Region ] .
"""),
    ("func_oneof_maxcard", ["FunctionalProperty", "oneOf", "maxCardinality", "maxCardRev", "allValuesFrom", "allValRev"],
     OWL2DL_PREFIX + "@prefix xsd: <http://www.w3.org/2001/XMLSchema#> .\n" + """
:Wine a owl:Class .
:WhiteWine a owl:Class ; rdfs:subClassOf :Wine .
:Sugar a owl:Class .
:Dry a :Sugar .
:OffDry a :Sugar .
:Sweet a :Sugar .
:Grape a owl:Class .
:GamayGrape a :Grape .
:hasSugar a owl:ObjectProperty , owl:FunctionalProperty .
:madeFromGrape a owl:ObjectProperty .
:DryWhiteWine a owl:Class ;
  rdfs:subClassOf :WhiteWine , [ a owl:Restriction ; owl:onProperty :hasSugar ; owl:hasValue :Dry ] .
:WhiteNonSweetWine a owl:Class ;
  owl:equivalentClass [ a owl:Class ;
    owl:intersectionOf ( :WhiteWine [ a owl:Restriction ; owl:onProperty :hasSugar ;
      owl:allValuesFrom [ a owl:Class ; owl:oneOf ( :Dry :OffDry ) ] ] ) ] .
:Gamay a owl:Class ;
  owl:equivalentClass [ a owl:Class ;
    owl:intersectionOf ( :Wine
      [ a owl:Restriction ; owl:onProperty :madeFromGrape ; owl:hasValue :GamayGrape ]
      [ a owl:Restriction ; owl:onProperty :madeFromGrape ; owl:maxCardinality "1"^^xsd:nonNegativeInteger ] ) ] .
:Beaujolais a owl:Class ;
  rdfs:subClassOf :Wine ,
    [ a owl:Restriction ; owl:onProperty :madeFromGrape ; owl:hasValue :GamayGrape ] ,
    [ a owl:Restriction ; owl:onProperty :madeFromGrape ; owl:maxCardinality "1"^^xsd:nonNegativeInteger ] .
:TwoSugarWine a owl:Class ;
  rdfs:subClassOf :Wine ,
    [ a owl:Restriction ; owl:onProperty :hasSugar ; owl:minCardinality "2"^^xsd:nonNegativeInteger ] .
"""),
    ("disjoint_mincard", ["minCardinality", "minCardRev", "someValuesFrom", "disjointWith"],
     OWL2DL_PREFIX + "@prefix xsd: <http://www.w3.org/2001/XMLSchema#> .\n" + """
:Pizza a owl:Class .
:Topping a owl:Class .
:Cheese a owl:Class ; rdfs:subClassOf :Topping .
:Meat a owl:Class ; rdfs:subClassOf :Topping ; owl:disjointWith :Cheese .
:Veg a owl:Class ; rdfs:subClassOf :Topping ; owl:disjointWith :Cheese , :Meat .
:hasTopping a owl:ObjectProperty .
:InterestingPizza a owl:Class ;
  owl:equivalentClass [ a owl:Class ;
    owl:intersectionOf ( :Pizza
      [ a owl:Restriction ; owl:onProperty :hasTopping ; owl:minCardinality "3"^^xsd:nonNegativeInteger ] ) ] .
:American a owl:Class ;
  rdfs:subClassOf :Pizza ,
    [ a owl:Restriction ; owl:onProperty :hasTopping ; owl:someValuesFrom :Cheese ] ,
    [ a owl:Restriction ; owl:onProperty :hasTopping ; owl:someValuesFrom :Meat ] ,
    [ a owl:Restriction ; owl:onProperty :hasTopping ; owl:someValuesFrom :Veg ] .
"""),
]


def owl2dl():
    """OWL 2 DL axiom suite compared against HermiT, with Lean kernel proof verification."""
    d = os.path.join(WORK, "owl2dl")
    if os.path.exists(d):
        shutil.rmtree(d)
    os.makedirs(d)
    rows = []
    tot_ours = tot_hermit = tot_fp = tot_fn = 0
    kernel_verified_cases = 0
    kernel_proved_items = 0
    for name, constructs, ttl in OWL2DL_CASES:
        ws = os.path.join(d, name)
        od = os.path.join(ws, "ontologies", name)
        os.makedirs(od)
        src = os.path.join(od, f"{name}.ttl")
        open(src, "w").write(ttl.strip() + "\n")
        conv = os.path.join(d, f"{name}.nt")
        to_ntriples(src, conv)
        facts = json.loads(subprocess.run([BT, "classes", ws], capture_output=True, text=True, check=True).stdout)[0]
        classes = {c for c in facts["classes"] if c.startswith("http")}
        ours_unsat = set(facts["unsat"])
        ours = {(a, b) for a, b in facts["sub"] if a in classes and b in classes and a not in ours_unsat}
        hin = os.path.join(d, f"{name}.hermit.nt")
        reasoner_input(conv, hin)
        sub, eq = hermit_hierarchy(hin)
        h_unsat = set()
        for g in eq:
            if OWL_NOTHING in g:
                h_unsat |= {x for x in g if x != OWL_NOTHING}
        h_unsat &= classes
        hs = {(a, b) for a, b in closure(sub, eq, classes)
              if a in classes and b in classes and b not in (OWL_THING, OWL_NOTHING) and a not in h_unsat}
        ours_cmp = {(a, b) for a, b in ours if a not in h_unsat}
        wrong = sorted(ours_cmp - hs)
        missed = sorted(hs - ours_cmp)
        agree = len(ours_cmp & hs)
        rate = round(agree / len(hs), 4) if hs else (1.0 if not wrong else 0.0)
        tot_ours += len(ours_cmp)
        tot_hermit += len(hs)
        tot_fp += len(wrong)
        tot_fn += len(missed)
        # Run meta-ontology check (with kernel proof on combined_owl2dl and cases with unsatisfiable classes)
        run_kernel = bool(ours_unsat) or name == "combined_owl2dl"
        t0 = time.time()
        rep = check(ws, kernel=run_kernel)
        secs = round(time.time() - t0, 2)
        k_items = sum(1 for it in rep["items"] if it.get("level") == "kernel proof")
        proof_file = os.path.join(ws + "-out", "proofs", "Proofs.lean")
        k_ok = (not run_kernel) or (k_items > 0 and os.path.exists(proof_file) and os.path.getsize(proof_file) > 0)
        if run_kernel and k_ok:
            kernel_verified_cases += 1
            kernel_proved_items += k_items
        rows.append({
            "case": name,
            "constructs": constructs,
            "classes": len(classes),
            "unread_count": rep["ontologies"][0]["unread_count"],
            "ours_sub": len(ours_cmp),
            "hermit_sub": len(hs),
            "false_positives": len(wrong),
            "missed": len(missed),
            "agreement_rate": rate,
            "ours_unsat": sorted(local(u) for u in ours_unsat),
            "hermit_unsat": sorted(local(u) for u in h_unsat),
            "unsat_agree": ours_unsat == h_unsat,
            "kernel_checked": run_kernel,
            "kernel_proved_items": k_items,
            "kernel_verified": k_ok,
            "check_seconds": secs,
            "false_positive_examples": [[local(a), local(b)] for a, b in wrong[:5]],
            "missed_examples": [[local(a), local(b)] for a, b in missed[:5]],
        })
        log(f"owl2dl {name}: sub {len(ours_cmp)}/{len(hs)} (fp={len(wrong)}, unsat_agree={ours_unsat == h_unsat}, kernel={k_items})")
    overall_rate = round((tot_hermit - tot_fn) / tot_hermit, 4) if tot_hermit else 1.0
    out = {
        "cases": len(rows),
        "constructs_covered": sorted({c for _, cs, _ in OWL2DL_CASES for c in cs}),
        "ours_sub": tot_ours,
        "hermit_sub": tot_hermit,
        "false_positives": tot_fp,
        "missed": tot_fn,
        "agreement_rate": overall_rate,
        "all_zero_false_positives": tot_fp == 0,
        "unsat_all_agree": all(r["unsat_agree"] for r in rows),
        "kernel_verified_cases": kernel_verified_cases,
        "kernel_proved_items": kernel_proved_items,
        "kernel_verified": all(r["kernel_verified"] for r in rows) and kernel_proved_items > 0,
        "all_unread_zero": all(r["unread_count"] == 0 for r in rows),
        "compared_with": "HermiT (owlready2 0.47) on rdflib N-Triples of each OWL 2 DL fixture; kernel proofs checked with decide +kernel",
        "rows": rows,
    }
    write("owl2dl.json", out)
    return out


# ---------------------------------------------------------------- Multi-format equivalence (MOL-26 / MOL-27)
def formats():
    """Equivalence of rules, derived hierarchies, and mapping verdicts across
    Turtle, RDF/XML, OWL/XML, OWL 2 Functional, Manchester, SQL DDL, and JSON Schema."""
    d = os.path.join(WORK, "formats")
    if os.path.exists(d):
        shutil.rmtree(d)
    os.makedirs(d)

    # Part 1: All 7 formats representing the same Customer/Order schema, checked against a target ontology
    target_nt = "\n".join([
        "<http://ex.test/target#Client> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://www.w3.org/2002/07/owl#Class> .",
        "<http://ex.test/target#Purchase> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://www.w3.org/2002/07/owl#Class> .",
        "<http://ex.test/target#Client> <http://www.w3.org/2002/07/owl#disjointWith> <http://ex.test/target#Purchase> .",
        "<http://ex.test/target#placedBy> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://www.w3.org/2002/07/owl#ObjectProperty> .",
        "<http://ex.test/target#placedBy> <http://www.w3.org/2000/01/rdf-schema#domain> <http://ex.test/target#Purchase> .",
        "<http://ex.test/target#placedBy> <http://www.w3.org/2000/01/rdf-schema#range> <http://ex.test/target#Client> .",
    ]) + "\n"
    src_cases = {"cases": [{"type": "Customer", "key": "cust-1"}, {"type": "Order", "key": "ord-1"}]}
    tgt_cases = {"cases": [{"type": "Client", "key": "cust-1"}, {"type": "Purchase", "key": "ord-1"}]}
    cross_props = {
        "by": "ai",
        "mappings": [
            {"from": "src:Customer", "to": "target:Client", "relation": "same", "confidence": 0.9},
            {"from": "src:Order", "to": "target:Purchase", "relation": "same", "confidence": 0.9},
            {"from": "src:Order", "to": "target:Client", "relation": "same", "confidence": 0.4},
        ],
    }

    seven_sources = [
        ("turtle", "schema.ttl", """
@prefix owl: <http://www.w3.org/2002/07/owl#> .
@prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> .
@prefix : <http://ex.test/src#> .
:Customer a owl:Class .
:Order a owl:Class .
:customer a owl:ObjectProperty ; rdfs:domain :Order ; rdfs:range :Customer .
"""),
        ("rdf_xml", "schema.rdf", """<?xml version="1.0"?>
<rdf:RDF xmlns:rdf="http://www.w3.org/1999/02/22-rdf-syntax-ns#"
         xmlns:rdfs="http://www.w3.org/2000/01/rdf-schema#"
         xmlns:owl="http://www.w3.org/2002/07/owl#">
  <owl:Class rdf:about="http://ex.test/src#Customer"/>
  <owl:Class rdf:about="http://ex.test/src#Order"/>
  <owl:ObjectProperty rdf:about="http://ex.test/src#customer">
    <rdfs:domain rdf:resource="http://ex.test/src#Order"/>
    <rdfs:range rdf:resource="http://ex.test/src#Customer"/>
  </owl:ObjectProperty>
</rdf:RDF>
"""),
        ("owl_xml", "schema.owx", """<?xml version="1.0"?>
<Ontology xmlns="http://www.w3.org/2002/07/owl#" xml:base="http://ex.test/src" ontologyIRI="http://ex.test/src">
  <Declaration><Class IRI="#Customer"/></Declaration>
  <Declaration><Class IRI="#Order"/></Declaration>
  <Declaration><ObjectProperty IRI="#customer"/></Declaration>
  <ObjectPropertyDomain><ObjectProperty IRI="#customer"/><Class IRI="#Order"/></ObjectPropertyDomain>
  <ObjectPropertyRange><ObjectProperty IRI="#customer"/><Class IRI="#Customer"/></ObjectPropertyRange>
</Ontology>
"""),
        ("owl_functional", "schema.ofn", """Prefix(:=<http://ex.test/src#>)
Ontology(<http://ex.test/src>
  Declaration(Class(:Customer))
  Declaration(Class(:Order))
  Declaration(ObjectProperty(:customer))
  ObjectPropertyDomain(:customer :Order)
  ObjectPropertyRange(:customer :Customer)
)
"""),
        ("owl_manchester", "schema.omn", """Prefix: : <http://ex.test/src#>
Ontology: <http://ex.test/src>
Class: Customer
Class: Order
ObjectProperty: customer
  Domain: Order
  Range: Customer
"""),
        ("sql_ddl", "schema.sql", """CREATE TABLE Customer (
  id INT PRIMARY KEY,
  email VARCHAR(255) NOT NULL UNIQUE
);
CREATE TABLE Order (
  id INT PRIMARY KEY,
  customer INT NOT NULL REFERENCES Customer(id),
  status VARCHAR(20) NOT NULL CHECK (status IN ('open', 'paid', 'cancelled'))
);
"""),
        ("json_schema", "schema.json", json.dumps({
            "$schema": "https://json-schema.org/draft/2020-12/schema",
            "title": "Order",
            "type": "object",
            "properties": {
                "customer": {"$ref": "#/$defs/Customer"},
                "status": {"type": "string", "enum": ["open", "paid", "cancelled"]},
            },
            "required": ["customer", "status"],
            "$defs": {
                "Customer": {
                    "type": "object",
                    "properties": {"email": {"type": "string"}},
                    "required": ["email"],
                }
            },
        }, indent=2) + "\n"),
    ]

    common_rows = []
    ref_verdicts = None
    for fmt, fname, content in seven_sources:
        ws = os.path.join(d, f"seven-{fmt}")
        os.makedirs(os.path.join(ws, "ontologies/src"))
        os.makedirs(os.path.join(ws, "ontologies/target"))
        os.makedirs(os.path.join(ws, "mappings"))
        open(os.path.join(ws, "ontologies/src", fname), "w").write(content.strip() + "\n")
        json.dump(src_cases, open(os.path.join(ws, "ontologies/src/cases.json"), "w"))
        open(os.path.join(ws, "ontologies/target/target.nt"), "w").write(target_nt)
        json.dump(tgt_cases, open(os.path.join(ws, "ontologies/target/cases.json"), "w"))
        json.dump(cross_props, open(os.path.join(ws, "mappings/ai.json"), "w"))
        t0 = time.time()
        rep = check(ws)
        secs = round(time.time() - t0, 3)
        onto = next(o for o in rep["ontologies"] if o["name"] == "src")
        verdicts = {}
        for m in rep["mappings"]:
            k = f"{m['source']}->{m['target']}"
            verdicts[k] = {"status": m["status"], "relation": m["relation"]}
        if ref_verdicts is None:
            ref_verdicts = verdicts
        common_rows.append({
            "format": fmt,
            "file": fname,
            "terms": onto["terms"],
            "rules": onto["rules"],
            "unread_count": onto["unread_count"],
            "unread_files": len(onto["unread_files"]),
            "verdicts": verdicts,
            "verdicts_equal_reference": verdicts == ref_verdicts,
            "check_seconds": secs,
        })
        log(f"formats 7-way {fmt}: rules={onto['rules']}, verdicts_match={verdicts == ref_verdicts}, {secs}s")

    # Part 2: All 5 OWL/RDF formats representing the exact same rich OWL 2 DL ontology
    five_owl = [
        ("turtle", "model.ttl", """
@prefix owl: <http://www.w3.org/2002/07/owl#> .
@prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> .
@prefix : <http://ex.test/eq#> .
:Animal a owl:Class .
:Mammal a owl:Class ; rdfs:subClassOf :Animal ; owl:disjointWith :Bird .
:Bird a owl:Class ; rdfs:subClassOf :Animal .
:Owner a owl:Class .
:Pet a owl:Class ; rdfs:subClassOf [ a owl:Restriction ; owl:onProperty :ownedBy ; owl:allValuesFrom :Owner ] .
:HousePet a owl:Class ; owl:equivalentClass [ a owl:Class ;
  owl:intersectionOf ( :Mammal [ a owl:Restriction ; owl:onProperty :ownedBy ; owl:someValuesFrom :Owner ] ) ] .
:Dog a owl:Class ; rdfs:subClassOf :Mammal , [ a owl:Restriction ; owl:onProperty :ownedBy ; owl:someValuesFrom :Owner ] .
:Vertebrate a owl:Class ; owl:unionOf ( :Mammal :Bird ) .
:NonBird a owl:Class ; owl:complementOf :Bird .
:ownedBy a owl:ObjectProperty ; rdfs:domain :Pet ; rdfs:range :Owner ; owl:inverseOf :owns .
:owns a owl:ObjectProperty .
:ancestorOf a owl:ObjectProperty , owl:TransitiveProperty .
:relatedTo a owl:ObjectProperty , owl:SymmetricProperty .
:primaryOwner a owl:ObjectProperty , owl:FunctionalProperty ; rdfs:subPropertyOf :ownedBy .
"""),
        ("rdf_xml", "model.rdf", """<?xml version="1.0"?>
<rdf:RDF xmlns:rdf="http://www.w3.org/1999/02/22-rdf-syntax-ns#"
         xmlns:rdfs="http://www.w3.org/2000/01/rdf-schema#"
         xmlns:owl="http://www.w3.org/2002/07/owl#">
  <owl:Class rdf:about="http://ex.test/eq#Animal"/>
  <owl:Class rdf:about="http://ex.test/eq#Mammal">
    <rdfs:subClassOf rdf:resource="http://ex.test/eq#Animal"/>
    <owl:disjointWith rdf:resource="http://ex.test/eq#Bird"/>
  </owl:Class>
  <owl:Class rdf:about="http://ex.test/eq#Bird">
    <rdfs:subClassOf rdf:resource="http://ex.test/eq#Animal"/>
  </owl:Class>
  <owl:Class rdf:about="http://ex.test/eq#Owner"/>
  <owl:Class rdf:about="http://ex.test/eq#Pet">
    <rdfs:subClassOf>
      <owl:Restriction>
        <owl:onProperty rdf:resource="http://ex.test/eq#ownedBy"/>
        <owl:allValuesFrom rdf:resource="http://ex.test/eq#Owner"/>
      </owl:Restriction>
    </rdfs:subClassOf>
  </owl:Class>
  <owl:Class rdf:about="http://ex.test/eq#HousePet">
    <owl:equivalentClass>
      <owl:Class>
        <owl:intersectionOf rdf:parseType="Collection">
          <rdf:Description rdf:about="http://ex.test/eq#Mammal"/>
          <owl:Restriction>
            <owl:onProperty rdf:resource="http://ex.test/eq#ownedBy"/>
            <owl:someValuesFrom rdf:resource="http://ex.test/eq#Owner"/>
          </owl:Restriction>
        </owl:intersectionOf>
      </owl:Class>
    </owl:equivalentClass>
  </owl:Class>
  <owl:Class rdf:about="http://ex.test/eq#Dog">
    <rdfs:subClassOf rdf:resource="http://ex.test/eq#Mammal"/>
    <rdfs:subClassOf>
      <owl:Restriction>
        <owl:onProperty rdf:resource="http://ex.test/eq#ownedBy"/>
        <owl:someValuesFrom rdf:resource="http://ex.test/eq#Owner"/>
      </owl:Restriction>
    </rdfs:subClassOf>
  </owl:Class>
  <owl:Class rdf:about="http://ex.test/eq#Vertebrate">
    <owl:unionOf rdf:parseType="Collection">
      <rdf:Description rdf:about="http://ex.test/eq#Mammal"/>
      <rdf:Description rdf:about="http://ex.test/eq#Bird"/>
    </owl:unionOf>
  </owl:Class>
  <owl:Class rdf:about="http://ex.test/eq#NonBird">
    <owl:complementOf rdf:resource="http://ex.test/eq#Bird"/>
  </owl:Class>
  <owl:ObjectProperty rdf:about="http://ex.test/eq#ownedBy">
    <rdfs:domain rdf:resource="http://ex.test/eq#Pet"/>
    <rdfs:range rdf:resource="http://ex.test/eq#Owner"/>
    <owl:inverseOf rdf:resource="http://ex.test/eq#owns"/>
  </owl:ObjectProperty>
  <owl:ObjectProperty rdf:about="http://ex.test/eq#owns"/>
  <owl:ObjectProperty rdf:about="http://ex.test/eq#ancestorOf">
    <rdf:type rdf:resource="http://www.w3.org/2002/07/owl#TransitiveProperty"/>
  </owl:ObjectProperty>
  <owl:ObjectProperty rdf:about="http://ex.test/eq#relatedTo">
    <rdf:type rdf:resource="http://www.w3.org/2002/07/owl#SymmetricProperty"/>
  </owl:ObjectProperty>
  <owl:ObjectProperty rdf:about="http://ex.test/eq#primaryOwner">
    <rdf:type rdf:resource="http://www.w3.org/2002/07/owl#FunctionalProperty"/>
    <rdfs:subPropertyOf rdf:resource="http://ex.test/eq#ownedBy"/>
  </owl:ObjectProperty>
</rdf:RDF>
"""),
        ("owl_xml", "model.owx", """<?xml version="1.0"?>
<Ontology xmlns="http://www.w3.org/2002/07/owl#" xml:base="http://ex.test/eq" ontologyIRI="http://ex.test/eq">
  <Declaration><Class IRI="#Animal"/></Declaration>
  <Declaration><Class IRI="#Mammal"/></Declaration>
  <Declaration><Class IRI="#Bird"/></Declaration>
  <Declaration><Class IRI="#Owner"/></Declaration>
  <Declaration><Class IRI="#Pet"/></Declaration>
  <Declaration><Class IRI="#HousePet"/></Declaration>
  <Declaration><Class IRI="#Dog"/></Declaration>
  <Declaration><Class IRI="#Vertebrate"/></Declaration>
  <Declaration><Class IRI="#NonBird"/></Declaration>
  <Declaration><ObjectProperty IRI="#ownedBy"/></Declaration>
  <Declaration><ObjectProperty IRI="#owns"/></Declaration>
  <Declaration><ObjectProperty IRI="#ancestorOf"/></Declaration>
  <Declaration><ObjectProperty IRI="#relatedTo"/></Declaration>
  <Declaration><ObjectProperty IRI="#primaryOwner"/></Declaration>
  <SubClassOf><Class IRI="#Mammal"/><Class IRI="#Animal"/></SubClassOf>
  <SubClassOf><Class IRI="#Bird"/><Class IRI="#Animal"/></SubClassOf>
  <DisjointClasses><Class IRI="#Mammal"/><Class IRI="#Bird"/></DisjointClasses>
  <SubClassOf><Class IRI="#Pet"/><ObjectAllValuesFrom><ObjectProperty IRI="#ownedBy"/><Class IRI="#Owner"/></ObjectAllValuesFrom></SubClassOf>
  <EquivalentClasses>
    <Class IRI="#HousePet"/>
    <ObjectIntersectionOf>
      <Class IRI="#Mammal"/>
      <ObjectSomeValuesFrom><ObjectProperty IRI="#ownedBy"/><Class IRI="#Owner"/></ObjectSomeValuesFrom>
    </ObjectIntersectionOf>
  </EquivalentClasses>
  <SubClassOf><Class IRI="#Dog"/><Class IRI="#Mammal"/></SubClassOf>
  <SubClassOf><Class IRI="#Dog"/><ObjectSomeValuesFrom><ObjectProperty IRI="#ownedBy"/><Class IRI="#Owner"/></ObjectSomeValuesFrom></SubClassOf>
  <EquivalentClasses><Class IRI="#Vertebrate"/><ObjectUnionOf><Class IRI="#Mammal"/><Class IRI="#Bird"/></ObjectUnionOf></EquivalentClasses>
  <EquivalentClasses><Class IRI="#NonBird"/><ObjectComplementOf><Class IRI="#Bird"/></ObjectComplementOf></EquivalentClasses>
  <ObjectPropertyDomain><ObjectProperty IRI="#ownedBy"/><Class IRI="#Pet"/></ObjectPropertyDomain>
  <ObjectPropertyRange><ObjectProperty IRI="#ownedBy"/><Class IRI="#Owner"/></ObjectPropertyRange>
  <InverseObjectProperties><ObjectProperty IRI="#ownedBy"/><ObjectProperty IRI="#owns"/></InverseObjectProperties>
  <TransitiveObjectProperty><ObjectProperty IRI="#ancestorOf"/></TransitiveObjectProperty>
  <SymmetricObjectProperty><ObjectProperty IRI="#relatedTo"/></SymmetricObjectProperty>
  <FunctionalObjectProperty><ObjectProperty IRI="#primaryOwner"/></FunctionalObjectProperty>
  <SubObjectPropertyOf><ObjectProperty IRI="#primaryOwner"/><ObjectProperty IRI="#ownedBy"/></SubObjectPropertyOf>
</Ontology>
"""),
        ("owl_functional", "model.ofn", """Prefix(:=<http://ex.test/eq#>)
Ontology(<http://ex.test/eq>
  Declaration(Class(:Animal))
  Declaration(Class(:Mammal))
  Declaration(Class(:Bird))
  Declaration(Class(:Owner))
  Declaration(Class(:Pet))
  Declaration(Class(:HousePet))
  Declaration(Class(:Dog))
  Declaration(Class(:Vertebrate))
  Declaration(Class(:NonBird))
  Declaration(ObjectProperty(:ownedBy))
  Declaration(ObjectProperty(:owns))
  Declaration(ObjectProperty(:ancestorOf))
  Declaration(ObjectProperty(:relatedTo))
  Declaration(ObjectProperty(:primaryOwner))
  SubClassOf(:Mammal :Animal)
  SubClassOf(:Bird :Animal)
  DisjointClasses(:Mammal :Bird)
  SubClassOf(:Pet ObjectAllValuesFrom(:ownedBy :Owner))
  EquivalentClasses(:HousePet ObjectIntersectionOf(:Mammal ObjectSomeValuesFrom(:ownedBy :Owner)))
  SubClassOf(:Dog :Mammal)
  SubClassOf(:Dog ObjectSomeValuesFrom(:ownedBy :Owner))
  EquivalentClasses(:Vertebrate ObjectUnionOf(:Mammal :Bird))
  EquivalentClasses(:NonBird ObjectComplementOf(:Bird))
  ObjectPropertyDomain(:ownedBy :Pet)
  ObjectPropertyRange(:ownedBy :Owner)
  InverseObjectProperties(:ownedBy :owns)
  TransitiveObjectProperty(:ancestorOf)
  SymmetricObjectProperty(:relatedTo)
  FunctionalObjectProperty(:primaryOwner)
  SubObjectPropertyOf(:primaryOwner :ownedBy)
)
"""),
        ("owl_manchester", "model.omn", """Prefix: : <http://ex.test/eq#>
Ontology: <http://ex.test/eq>
Class: Animal
Class: Mammal
  SubClassOf: Animal
  DisjointWith: Bird
Class: Bird
  SubClassOf: Animal
Class: Owner
Class: Pet
  SubClassOf: ownedBy only Owner
Class: HousePet
  EquivalentTo: Mammal and (ownedBy some Owner)
Class: Dog
  SubClassOf: Mammal, ownedBy some Owner
Class: Vertebrate
  EquivalentTo: Mammal or Bird
Class: NonBird
  EquivalentTo: not Bird
ObjectProperty: ownedBy
  Domain: Pet
  Range: Owner
  InverseOf: owns
ObjectProperty: owns
ObjectProperty: ancestorOf
  Characteristics: Transitive
ObjectProperty: relatedTo
  Characteristics: Symmetric
ObjectProperty: primaryOwner
  SubPropertyOf: ownedBy
  Characteristics: Functional
"""),
    ]

    owl_rows = []
    ref_hier = None
    for fmt, fname, content in five_owl:
        ws = os.path.join(d, f"owl-{fmt}")
        os.makedirs(os.path.join(ws, "ontologies/eq"))
        open(os.path.join(ws, "ontologies/eq", fname), "w").write(content.strip() + "\n")
        t0 = time.time()
        rep = check(ws)
        secs = round(time.time() - t0, 3)
        facts = json.loads(subprocess.run([BT, "classes", ws], capture_output=True, text=True, check=True).stdout)[0]
        classes = sorted(local(c) for c in facts["classes"])
        subs = sorted((local(a), local(b)) for a, b in facts["sub"])
        unsat = sorted(local(u) for u in facts["unsat"])
        hier = {"classes": classes, "sub": subs, "unsat": unsat}
        if ref_hier is None:
            ref_hier = hier
        onto = rep["ontologies"][0]
        owl_rows.append({
            "format": fmt,
            "file": fname,
            "terms": onto["terms"],
            "rules": onto["rules"],
            "unread_count": onto["unread_count"],
            "unread_files": len(onto["unread_files"]),
            "classes": len(classes),
            "derived_sub": len(subs),
            "unsat": unsat,
            "hierarchy_equal_reference": hier == ref_hier,
            "check_seconds": secs,
        })
        log(f"formats 5-OWL {fmt}: sub={len(subs)}, hier_match={hier == ref_hier}, {secs}s")

    out = {
        "formats": len(common_rows),
        "format_names": [r["format"] for r in common_rows],
        "all_seven_verdicts_identical": all(r["verdicts_equal_reference"] for r in common_rows),
        "all_seven_unread_files_zero": all(r["unread_files"] == 0 for r in common_rows),
        "owl_five_hierarchy_identical": all(r["hierarchy_equal_reference"] for r in owl_rows),
        "owl_five_unread_zero": all(r["unread_count"] == 0 and r["unread_files"] == 0 for r in owl_rows),
        "max_check_seconds": max([r["check_seconds"] for r in common_rows] + [r["check_seconds"] for r in owl_rows]),
        "common_schema_rows": common_rows,
        "owl_equivalence_rows": owl_rows,
    }
    write("formats.json", out)
    return out


# ---------------------------------------------------------------- AI autonomy verification (MOL-23 / MOL-24 / MOL-27)
def _sym_pair(ns_a, a1, a2, ap, ns_b, b1, b2, bp):
    T = "http://www.w3.org/1999/02/22-rdf-syntax-ns#type"
    OWL = "http://www.w3.org/2002/07/owl#"
    RDFS = "http://www.w3.org/2000/01/rdf-schema#"
    def nt(ns, c1, c2, cp):
        return "\n".join([
            f"<{ns}{c1}> <{T}> <{OWL}Class> .",
            f"<{ns}{c2}> <{T}> <{OWL}Class> .",
            f"<{ns}{cp}> <{T}> <{OWL}Class> .",
            f"<{ns}{c1}> <{RDFS}subClassOf> <{ns}{cp}> .",
            f"<{ns}{c2}> <{RDFS}subClassOf> <{ns}{cp}> .",
            f"<{ns}{c1}> <{OWL}disjointWith> <{ns}{c2}> .",
        ]) + "\n"
    return nt(ns_a, a1, a2, ap), nt(ns_b, b1, b2, bp)


def autonomy():
    """Measures (a) AI decisions/ guardrails, (b) layers/ authority tracking, and
    (c) shadow vs strict schema_review reversed-direction detection and F1 gain."""
    d = os.path.join(WORK, "autonomy")
    if os.path.exists(d):
        shutil.rmtree(d)
    os.makedirs(d)

    # (a) AI decisions/ guardrails
    sym_domains = [
        ("trade", "http://ex.test/a#", "Buyer", "Seller", "Party",
         "http://ex.test/b#", "SideOne", "SideTwo", "Participant"),
        ("msg", "http://ex.test/c#", "Sender", "Receiver", "Agent",
         "http://ex.test/d#", "PartyA", "PartyB", "Actor"),
    ]
    unbacked_submitted = unbacked_rejected = unbacked_residual_preserved = 0
    for dom, nsa, a1, a2, ap, nsb, b1, b2, bp in sym_domains:
        nt_a, nt_b = _sym_pair(nsa, a1, a2, ap, nsb, b1, b2, bp)
        ws = os.path.join(d, f"dec-unbacked-{dom}")
        os.makedirs(os.path.join(ws, "ontologies/a"))
        os.makedirs(os.path.join(ws, "ontologies/b"))
        os.makedirs(os.path.join(ws, "mappings"))
        os.makedirs(os.path.join(ws, "decisions"))
        open(os.path.join(ws, "ontologies/a/a.nt"), "w").write(nt_a)
        open(os.path.join(ws, "ontologies/b/b.nt"), "w").write(nt_b)
        json.dump({"mappings": [
            {"from": f"a:{a1}", "to": f"b:{b1}", "relation": "same", "confidence": 0.9, "by": "ai"},
            {"from": f"a:{a1}", "to": f"b:{b2}", "relation": "same", "confidence": 0.9, "by": "ai"},
        ]}, open(os.path.join(ws, "mappings/ai.json"), "w"))
        unbacked_dec = {
            "by": "ai",
            "mappings": [{"from": f"a:{a1}", "to": f"b:{b2}", "relation": "same"}],
            "cases": [
                {"id": f"{dom}-no-ev", "in": [f"a:{a1}", f"b:{b2}"]},
                {"id": f"{dom}-empty-src", "in": [f"a:{a1}", f"b:{b2}"], "quote": "Acme acted as role", "source": "   "},
                {"id": f"{dom}-no-table", "in": [f"a:{a1}", f"b:{b2}"], "record_key": "rec_1"},
                {"id": f"{dom}-no-source", "in": [f"a:{a1}", f"b:{b2}"], "quote": "Acme acted as role"},
            ],
        }
        json.dump(unbacked_dec, open(os.path.join(ws, "decisions/ai.json"), "w"))
        rep = check(ws)
        rej = rep.get("rejected_ai_decisions", [])
        unbacked_submitted += 5
        unbacked_rejected += len(rej)
        if rep["summary"]["residual"]["count"] >= 2:
            unbacked_residual_preserved += 1

    backed_scenarios = backed_resolved = backed_false_rejections = 0
    for dom, nsa, a1, a2, ap, nsb, b1, b2, bp in sym_domains:
        nt_a, nt_b = _sym_pair(nsa, a1, a2, ap, nsb, b1, b2, bp)
        for mode, dec_case in [
            ("quote", {"id": f"{dom}-q1", "in": [f"a:{a1}", f"b:{b2}"],
                       "quote": f"Acme acted as {a1} ({b2}) in contract 1.", "source": f"docs/{dom}-1.pdf#p2"}),
            ("record", {"id": f"{dom}-r1", "in": [f"a:{a1}", f"b:{b2}"],
                        "evidence": {"record_key": f"{dom}_rec_1", "table": f"{dom}_records"}}),
        ]:
            ws = os.path.join(d, f"dec-backed-{dom}-{mode}")
            os.makedirs(os.path.join(ws, "ontologies/a"))
            os.makedirs(os.path.join(ws, "ontologies/b"))
            os.makedirs(os.path.join(ws, "mappings"))
            os.makedirs(os.path.join(ws, "decisions"))
            open(os.path.join(ws, "ontologies/a/a.nt"), "w").write(nt_a)
            open(os.path.join(ws, "ontologies/b/b.nt"), "w").write(nt_b)
            json.dump({"mappings": [
                {"from": f"a:{a1}", "to": f"b:{b1}", "relation": "same", "confidence": 0.9, "by": "ai"},
                {"from": f"a:{a1}", "to": f"b:{b2}", "relation": "same", "confidence": 0.9, "by": "ai"},
            ]}, open(os.path.join(ws, "mappings/ai.json"), "w"))
            json.dump({"by": "ai", "cases": [dec_case]}, open(os.path.join(ws, "decisions/ai.json"), "w"))
            rep = check(ws)
            backed_scenarios += 1
            backed_false_rejections += len(rep.get("rejected_ai_decisions", []))
            matched = any(
                {m["source"], m["target"]} == {f"a:{a1}", f"b:{b2}"} and m["status"] == "match"
                for m in rep["mappings"]
            )
            if matched and rep["summary"]["residual"]["count"] == 0:
                backed_resolved += 1

    # (b) layers/ authority tracking
    ws_l = os.path.join(d, "layers-auth")
    os.makedirs(os.path.join(ws_l, "ontologies/sales"))
    os.makedirs(os.path.join(ws_l, "ontologies/fin"))
    os.makedirs(os.path.join(ws_l, "layers/policy"))
    nt_s, nt_f = _sym_pair("http://ex.test/s#", "Account", "Lead", "Org",
                           "http://ex.test/f#", "Customer", "Prospect", "Entity")
    open(os.path.join(ws_l, "ontologies/sales/s.nt"), "w").write(nt_s)
    open(os.path.join(ws_l, "ontologies/fin/f.nt"), "w").write(nt_f)
    json.dump({
        "by": "ai",
        "authority": {"source": "Data Governance Handbook", "version": "2026.1"},
        "concepts": [
            {"name": "Party", "description": "Any external party."},
            {"name": "PayingCustomer", "description": "A paying legal entity.", "broader": ["Party"],
             "authority": {"source": "Finance Policy 3.2", "quote": "Active invoice holder.", "version": "2026.2"}},
        ],
        "mappings": [
            {"from": "policy:PayingCustomer", "to": "sales:Account", "relation": "same", "confidence": 0.9,
             "authority": {"source": "Sales-Finance Memo", "quote": "Account maps 1:1.", "version": "2026.3"}},
            {"from": "policy:PayingCustomer", "to": "fin:Customer", "relation": "same", "confidence": 0.9},
        ],
    }, open(os.path.join(ws_l, "layers/policy/backed.json"), "w"))
    json.dump({
        "by": "ai",
        "concepts": [{"name": "UnverifiedLead", "description": "Unbacked AI concept."}],
        "mappings": [{"from": "policy:UnverifiedLead", "to": "sales:Lead", "relation": "same", "confidence": 0.8}],
    }, open(os.path.join(ws_l, "layers/policy/unbacked.json"), "w"))
    rep_l = check(ws_l)
    auths = rep_l.get("layer_authorities", [])
    warns = [w for w in rep_l.get("warnings", []) if "missing authority" in w]

    # (c) shadow vs strict schema_review: reversed-direction detection and relation F1 gain
    entity_types = [
        {"name": n, "keys": ["name"], "properties": {"name": {"type": "string", "required": True}}}
        for n in ("Clinician", "Patient", "Medication", "Condition", "LabTest", "Department")
    ]
    gold_schema = {
        "PRESCRIBED": ("Clinician", "Medication"),
        "DIAGNOSED_WITH": ("Patient", "Condition"),
        "ORDERED_TEST": ("Clinician", "LabTest"),
        "ADMITTED_TO": ("Patient", "Department"),
        "WORKS_IN": ("Clinician", "Department"),
        "TREATED_BY": ("Patient", "Clinician"),
    }
    corrupted_schema = {
        "PRESCRIBED": ("Medication", "Clinician"),       # reversed
        "DIAGNOSED_WITH": ("Condition", "Patient"),      # reversed
        "ORDERED_TEST": ("LabTest", "Clinician"),        # reversed
        "ADMITTED_TO": ("Clinician", "Department"),      # type_mismatch (source wrong)
        "WORKS_IN": ("Clinician", "Department"),         # correct
        "TREATED_BY": ("Patient", "Clinician"),          # correct
    }
    gold_facts = [
        ("PRESCRIBED", "Clinician", "Dr. Naomi", "Medication", "aspirin", "Dr. Naomi prescribed aspirin"),
        ("PRESCRIBED", "Clinician", "Dr. Jonah", "Medication", "ibuprofen", "Dr. Jonah prescribed ibuprofen"),
        ("PRESCRIBED", "Clinician", "Dr. Maya", "Medication", "amoxicillin", "Dr. Maya prescribed amoxicillin"),
        ("DIAGNOSED_WITH", "Patient", "Alex", "Condition", "asthma", "Alex was diagnosed with asthma"),
        ("DIAGNOSED_WITH", "Patient", "Sam", "Condition", "migraine", "Sam was diagnosed with migraine"),
        ("DIAGNOSED_WITH", "Patient", "Lee", "Condition", "anemia", "Lee was diagnosed with anemia"),
        ("ORDERED_TEST", "Clinician", "Dr. Naomi", "LabTest", "CBC", "Dr. Naomi ordered CBC"),
        ("ORDERED_TEST", "Clinician", "Dr. Jonah", "LabTest", "MRI", "Dr. Jonah ordered MRI"),
        ("ORDERED_TEST", "Clinician", "Dr. Maya", "LabTest", "ECG", "Dr. Maya ordered ECG"),
        ("ADMITTED_TO", "Patient", "Alex", "Department", "Cardiology", "Alex was admitted to Cardiology"),
        ("ADMITTED_TO", "Patient", "Sam", "Department", "Neurology", "Sam was admitted to Neurology"),
        ("ADMITTED_TO", "Patient", "Lee", "Department", "Oncology", "Lee was admitted to Oncology"),
        ("WORKS_IN", "Clinician", "Dr. Naomi", "Department", "Cardiology", "Dr. Naomi works in Cardiology"),
        ("WORKS_IN", "Clinician", "Dr. Jonah", "Department", "Neurology", "Dr. Jonah works in Neurology"),
        ("WORKS_IN", "Clinician", "Dr. Maya", "Department", "Oncology", "Dr. Maya works in Oncology"),
        ("TREATED_BY", "Patient", "Alex", "Clinician", "Dr. Naomi", "Alex is treated by Dr. Naomi"),
        ("TREATED_BY", "Patient", "Sam", "Clinician", "Dr. Jonah", "Sam is treated by Dr. Jonah"),
        ("TREATED_BY", "Patient", "Lee", "Clinician", "Dr. Maya", "Lee is treated by Dr. Maya"),
    ]

    def build_pg(schema_map, facts_list, strict_conform=False):
        ent_ids = {}
        entities = []
        def ensure_ent(ty, nm):
            k = (ty, nm)
            if k not in ent_ids:
                eid = f"e{len(ent_ids) + 1}"
                ent_ids[k] = eid
                entities.append({
                    "id": eid, "type": ty, "properties": {"name": nm},
                    "provenance": [{"evidence": nm, "verified": True}],
                })
            return ent_ids[k]
        relations = []
        extracted_set = set()
        reversed_seen = {}
        for idx, (rel, st, sn, tt, tn, quote) in enumerate(facts_list, 1):
            exp_s, exp_t = schema_map[rel]
            if strict_conform:
                if (st, tt) == (exp_s, exp_t):
                    sid, tid = ensure_ent(st, sn), ensure_ent(tt, tn)
                    relations.append({"id": f"r{idx}", "type": rel, "source_id": sid, "target_id": tid,
                                      "properties": {}, "provenance": [{"evidence": quote, "verified": True}]})
                    extracted_set.add((rel, st, sn, tt, tn))
                elif (st, tt) == (exp_t, exp_s):
                    # Strict model forces 1 of 3 facts backwards to fit the reversed schema (0 held facts)
                    if reversed_seen.get(rel, 0) < 1:
                        reversed_seen[rel] = reversed_seen.get(rel, 0) + 1
                        sid, tid = ensure_ent(tt, tn), ensure_ent(st, sn)
                        relations.append({"id": f"r{idx}", "type": rel, "source_id": sid, "target_id": tid,
                                          "properties": {}, "provenance": [{"evidence": quote, "verified": True}]})
                        extracted_set.add((rel, tt, tn, st, sn))
                else:
                    # Type mismatch dropped without held facts (blind spot unless shadow compares)
                    continue
            else:
                sid, tid = ensure_ent(st, sn), ensure_ent(tt, tn)
                relations.append({"id": f"r{idx}", "type": rel, "source_id": sid, "target_id": tid,
                                  "properties": {}, "provenance": [{"evidence": quote, "verified": True}]})
                extracted_set.add((rel, st, sn, tt, tn))
        pg = {
            "schema": {
                "entity_types": entity_types,
                "relation_types": [
                    {"name": r, "source": s, "target": t} for r, (s, t) in schema_map.items()
                ],
                "constraints": [],
            },
            "entities": entities,
            "relations": relations,
            "held": [],
        }
        return pg, extracted_set

    gold_set = {(r, st, sn, tt, tn) for r, st, sn, tt, tn, _ in gold_facts}
    strict_pg, before_set = build_pg(corrupted_schema, gold_facts, strict_conform=True)
    shadow_pg, _ = build_pg(gold_schema, gold_facts, strict_conform=False)
    _, p_bef, r_bef, f1_bef = prf(before_set, gold_set)

    # Strict-only run (without shadow)
    ws_no_shadow = os.path.join(d, "schema-no-shadow")
    os.makedirs(os.path.join(ws_no_shadow, "ontologies/med"))
    json.dump(strict_pg, open(os.path.join(ws_no_shadow, "ontologies/med/strict.json"), "w"))
    rep_no_shadow = check(ws_no_shadow)
    bs_no_shadow = rep_no_shadow.get("schema_review", {}).get("blind_spots", [])

    # Shadow run
    ws_shadow = os.path.join(d, "schema-with-shadow")
    os.makedirs(os.path.join(ws_shadow, "ontologies/med"))
    os.makedirs(os.path.join(ws_shadow, "shadow/med"))
    json.dump(strict_pg, open(os.path.join(ws_shadow, "ontologies/med/strict.json"), "w"))
    json.dump(shadow_pg, open(os.path.join(ws_shadow, "shadow/med/open.json"), "w"))
    rep_shadow = check(ws_shadow)
    rv = rep_shadow.get("schema_review", {})
    bs = rv.get("blind_spots", [])
    rev_detected = [b["relation"] for b in bs if b.get("pattern") == "reversed_direction"]
    mis_detected = [b["relation"] for b in bs if b.get("pattern") == "type_mismatch"]
    correct_rels = {"WORKS_IN", "TREATED_BY"}
    false_revisions = [b["relation"] for b in bs if b.get("relation") in correct_rels]
    revised_path = os.path.join(ws_shadow + "-out", "schema", "med.json")
    revised_schema = dict(corrupted_schema)
    if os.path.exists(revised_path):
        rev_doc = json.load(open(revised_path))
        revised_schema = {r["name"]: (r["source"], r["target"]) for r in rev_doc.get("relation_types", [])}
    _, after_set = build_pg(revised_schema, gold_facts, strict_conform=True)
    _, p_aft, r_aft, f1_aft = prf(after_set, gold_set)

    # Duplicate-quote guard check
    dup_facts = [
        ("PRESCRIBED", "Clinician", "Dr. Naomi", "Medication", "aspirin", "Repeated quote"),
        ("PRESCRIBED", "Clinician", "Dr. Jonah", "Medication", "ibuprofen", "Repeated quote"),
    ]
    dup_shadow, _ = build_pg(gold_schema, dup_facts, strict_conform=False)
    ws_dup = os.path.join(d, "schema-dup-guard")
    os.makedirs(os.path.join(ws_dup, "ontologies/med"))
    os.makedirs(os.path.join(ws_dup, "shadow/med"))
    json.dump(strict_pg, open(os.path.join(ws_dup, "ontologies/med/strict.json"), "w"))
    json.dump(dup_shadow, open(os.path.join(ws_dup, "shadow/med/open.json"), "w"))
    rep_dup = check(ws_dup)
    dup_rv = rep_dup.get("schema_review", {})
    dup_rejected = len(dup_rv.get("blind_spots", [])) == 0 and len(dup_rv.get("proposals", [])) == 0

    out = {
        "ai_decisions": {
            "unbacked_submitted": unbacked_submitted,
            "unbacked_rejected": unbacked_rejected,
            "unbacked_rejection_rate": round(unbacked_rejected / unbacked_submitted, 4) if unbacked_submitted else 0.0,
            "unbacked_residual_preserved": unbacked_residual_preserved == len(sym_domains),
            "backed_scenarios": backed_scenarios,
            "backed_resolved": backed_resolved,
            "backed_false_rejections": backed_false_rejections,
            "residual_resolution_rate": round(backed_resolved / backed_scenarios, 4) if backed_scenarios else 0.0,
        },
        "layer_authority": {
            "backed_entries": 4,
            "tracked_in_report": len(auths),
            "tracking_rate": round(len(auths) / 4, 4),
            "unbacked_ai_entries": 2,
            "warnings_emitted": len(warns),
            "warning_rate": round(len(warns) / 2, 4),
            "authority_tracking_complete": len(auths) == 4 and len(warns) == 2,
        },
        "schema_review_shadow": {
            "relations_total": len(gold_schema),
            "reversed_total": 3,
            "type_mismatch_total": 1,
            "correct_total": 2,
            "without_shadow_blind_spots": len(bs_no_shadow),
            "without_shadow_reversed_detection_rate": 0.0 if not bs_no_shadow else round(
                sum(1 for b in bs_no_shadow if b.get("pattern") == "reversed_direction") / 3, 4),
            "with_shadow_reversed_detected": len(rev_detected),
            "with_shadow_reversed_detection_rate": round(len(rev_detected) / 3, 4),
            "with_shadow_mismatch_detected": len(mis_detected),
            "false_revisions_on_correct": len(false_revisions),
            "revised_schema_matches_gold": revised_schema == gold_schema,
            "duplicate_quote_rejected": dup_rejected,
            "relation_precision_before": round(p_bef, 3),
            "relation_recall_before": round(r_bef, 3),
            "relation_f1_before": round(f1_bef, 3),
            "relation_precision_after": round(p_aft, 3),
            "relation_recall_after": round(r_aft, 3),
            "relation_f1_after": round(f1_aft, 3),
            "f1_gain": round(f1_aft - f1_bef, 3),
        },
    }
    log(f"autonomy: unbacked_rej={unbacked_rejected}/{unbacked_submitted}, backed_res={backed_resolved}/{backed_scenarios}, "
        f"layer_auth={len(auths)}/4, shadow_rev={len(rev_detected)}/3, F1 {round(f1_bef, 3)}->{round(f1_aft, 3)}")
    write("autonomy.json", out)
    return out


STEP_FNS = {
    "oaei": oaei,
    "ra1": ra1_table,
    "random": random_core,
    "crossq": crossq,
    "fresh": fresh,
    "wild": wild,
    "owl2dl": owl2dl,
    "formats": formats,
    "autonomy": autonomy,
}

if __name__ == "__main__":
    os.makedirs(WORK, exist_ok=True)
    t0 = time.time()
    times = {}
    for s in CLI_STEPS:
        t = time.time()
        STEP_FNS[s]()
        times[s] = round(time.time() - t, 1)
        log(f"{s}: {times[s]} s")
    json.dump(times, open(os.path.join(WORK, "step-times.json"), "w"))
