"""Benchmarks behind bench/results/. Called by scripts/bench.sh.

Usage:
  python -I bench/run.py [<repo root> <bench/data> <java executable>] [--only <name>] [steps...]

Every measurement runs from stored files: the OAEI ontologies and reference
alignments (downloaded by bench/fetch.sh with checksums), the AI proposals in
bench/oaei/proposals/ (written once, never regenerated here), the fresh
Ontology Anything pair in bench/fresh/, the real ESWC 2023 cases of bench/realdata/
(typed once by a model that saw one ontology at a time), the public ontologies of bench/wild/
(two of them downloaded by bench/fetch.sh), the OAEI Anatomy track (downloaded
by bench/fetch.sh; its reference alignment is read only to score), generated
data that is committed,
and deterministic self-contained fixtures for OWL 2 DL, multi-format, and AI
autonomy benchmarks. No model is called. HermiT (bundled with owlready2) is the
reference reasoner and runs only here.
"""
from concurrent.futures import ThreadPoolExecutor, as_completed
import atexit, json, os, queue, random, re, shutil, subprocess, sys, tempfile, threading, time

WORKERS = max(1, int(os.environ.get("BENCH_WORKERS", str(min(12, os.cpu_count() or 4)))))
PROC_SEM = threading.Semaphore(WORKERS)
_REASONER_COPY_LOCK = threading.Lock()
_REASONER_COPY_CACHE = {}
_HERMIT_ALONE_LOCK = threading.Lock()
_HERMIT_ALONE_CACHE = {}
_SUP_LOCK = threading.Lock()
_CLASSES_LOCK = threading.Lock()

ALL_STEPS = ["oaei", "ra1", "random", "crossq", "fresh", "realdata", "wild", "owl2dl", "formats", "shacl", "autonomy", "scale", "anatomy", "joint", "ohi", "minimality", "propnew"]
# steps whose time has a limit or uses every core: a run without named steps leaves
# them out, and scripts/bench.sh runs each alone after the rest (`--only shacl`,
# `--only anatomy`, `--only joint`, `--only minimality`, `--only propnew`), so the load of the other benchmarks is not in their time
LATE_STEPS = ["shacl", "anatomy", "joint", "minimality", "propnew"]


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
    steps = only or extra_steps or [s for s in ALL_STEPS if s not in LATE_STEPS]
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


def _without_times(v):
    """The result with every timing left out (keys naming seconds)."""
    if isinstance(v, dict):
        return {k: _without_times(x) for k, x in v.items() if "seconds" not in k}
    if isinstance(v, list):
        return [_without_times(x) for x in v]
    return v


def write(name, obj):
    path = os.path.join(RES, name)
    # Only scripts/bench.sh (BENCH_REFRESH_TIMES=1) records new timings. A single
    # step run by hand or by the merge gate keeps the committed file when nothing
    # but timings would change, so checking a result never dirties the tree.
    if os.environ.get("BENCH_REFRESH_TIMES") != "1" and os.path.exists(path):
        try:
            old = json.load(open(path))
        except ValueError:
            old = None
        if old is not None and _without_times(old) == _without_times(json.loads(json.dumps(obj))):
            log(f"{name}: same results, only timings differ; kept the recorded file")
            return
    tmp = f"{path}.{os.getpid()}.{threading.get_ident()}.tmp"
    with open(tmp, "w") as fh:
        json.dump(obj, fh, indent=1, sort_keys=True, ensure_ascii=False)
        fh.write("\n")
    os.replace(tmp, path)


def onto_key(name):
    return name.lower()


def local(iri):
    return re.split(r"[#/]", iri)[-1]


def read_ra1(pair):
    o1, o2 = pair.split("-")
    text = open(os.path.join(DATA, "oaei/ref", f"{o1}-{o2}.rdf")).read()
    cells = re.findall(r"<entity1 rdf:resource=[\"']([^\"']+)[\"']\s*/>\s*<entity2 rdf:resource=[\"']([^\"']+)[\"']\s*/>.*?<relation>([^<]+)</relation>", text, re.S)
    return [(local(a), local(b), r.strip()) for a, b, r in cells]


def make_ws(dirname, pair, mappings=None, decisions=None, cases=None, cases_by=None):
    d = os.path.join(WORK, dirname)
    if os.path.exists(d):
        shutil.rmtree(d)
    for o in pair.split("-"):
        od = os.path.join(d, "ontologies", onto_key(o))
        os.makedirs(od)
        shutil.copy(os.path.join(DATA, "oaei/nt", NAMES[onto_key(o)] + ".nt"), os.path.join(od, "o.nt"))
        if cases and o in cases:
            # `by` says who put the things in the classes (an AI: the cases test a mapping
            # but never ground it, bench/realdata/match-rules.md Part 2)
            json.dump(({"by": cases_by} if cases_by else {}) | {"cases": cases[o]},
                      open(os.path.join(od, "cases.json"), "w"))
    if mappings is not None:
        os.makedirs(os.path.join(d, "mappings"))
        json.dump({"mappings": mappings}, open(os.path.join(d, "mappings/m.json"), "w"))
    if decisions is not None:
        os.makedirs(os.path.join(d, "decisions"))
        json.dump({"mappings": decisions}, open(os.path.join(d, "decisions/d.json"), "w"))
    return d


def check_timed(ws, kernel=False, env=None, mo=None):
    """`meta-ontology check` on a workspace: the report and the seconds the check
    itself ran (timed after a worker slot is free, so queueing is not counted).
    `mo`: another engine binary (`before_engine`)."""
    out = ws + "-out"
    args = [mo or MO, "check", ws, "--out", out, "--lang", "en"] + ([] if kernel else ["--no-kernel"])
    with PROC_SEM:
        t = time.perf_counter()
        p = subprocess.run(args, capture_output=True, text=True, env=None if env is None else {**os.environ, **env})
        secs = time.perf_counter() - t
    if p.returncode not in (0, 1):
        raise RuntimeError(p.stderr[-2000:])
    return json.load(open(os.path.join(out, "report.json"))), secs


def check(ws, kernel=False, env=None, mo=None):
    return check_timed(ws, kernel, env, mo)[0]


def run_bt(*args):
    with PROC_SEM:
        return subprocess.run([BT, *args], capture_output=True, text=True, check=True).stdout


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


def verdict_digest(report):
    """SHA-256 of a report's verdicts: the sorted (source, target, relation,
    status, reason, residual) rows. bench/speed-baseline.json holds the digests the
    engine gave before the MOL-89 speed work."""
    import hashlib
    rows = sorted([m["source"], m["target"], m["relation"] or "", m["status"], m["reason"], bool(m["residual"])]
                  for m in report["mappings"])
    return hashlib.sha256(json.dumps(rows, sort_keys=True).encode()).hexdigest()


def speed_baseline():
    return json.load(open(os.path.join(ROOT, "bench/speed-baseline.json")))


# ---------------------------------------------------------------- OAEI (criterion 6)
_CLASSES = {}


def classes_of(k):
    with _CLASSES_LOCK:
        if k not in _CLASSES:
            s = set()
            for line in open(os.path.join(DATA, "oaei/nt", NAMES[k] + ".nt")):
                m = re.match(r"<([^>]+)> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://www.w3.org/2002/07/owl#Class> \.", line)
                if m:
                    s.add(local(m.group(1)).lower())
            _CLASSES[k] = s
        return _CLASSES[k]


def _pair_priority(pair):
    # Dispatch slowest OAEI pairs first to avoid long-tail worker stalls.
    if pair == "edas-iasted":
        return (-100, pair)
    weight = 0
    for o in pair.split("-"):
        k = onto_key(o)
        if k == "iasted":
            weight += 3
        elif k in ("edas", "conference"):
            weight += 2
        elif k == "ekaw":
            weight += 1
    return (-weight, pair)


def _map_ordered(fn, items, priority_fn=None):
    indexed = list(enumerate(items))
    order = sorted(indexed, key=lambda it: priority_fn(it[1])) if priority_fn else indexed
    out = [None] * len(items)
    with ThreadPoolExecutor(max_workers=min(WORKERS, max(1, len(items)))) as ex:
        futs = {ex.submit(fn, item): idx for idx, item in order}
        for fut in as_completed(futs):
            out[futs[fut]] = fut.result()
    return out


def max_independent(nodes, edges):
    """Size of the largest set of `nodes` with no edge inside (exact). A greedy set
    gives a lower bound LB; a node with more than len(nodes) - LB neighbours is in
    no set larger than LB, so it is dropped; the rest is split into connected
    parts, each solved by branch and bound."""
    adj = {n: set() for n in nodes}
    for a, b in edges:
        if a in adj and b in adj and a != b:
            adj[a].add(b); adj[b].add(a)
    left, lb = set(adj), 0
    while left:
        v = min(left, key=lambda x: (len(adj[x] & left), x))
        left -= adj[v] | {v}
        lb += 1
    rest = {v for v in adj if len(adj) - len(adj[v]) >= lb}
    best_total, seen = 0, set()
    for start in sorted(rest):
        if start in seen:
            continue
        part, stack = {start}, [start]
        while stack:
            for w in adj[stack.pop()] & rest:
                if w not in part:
                    part.add(w); stack.append(w)
        seen |= part
        best = [0]

        def rec(cand, size):
            if size + len(cand) <= best[0]:
                return
            if not cand:
                best[0] = size
                return
            v = max(cand, key=lambda x: (len(adj[x] & cand), x))
            rec(cand - adj[v] - {v}, size + 1)
            if adj[v] & cand:
                rec(cand - {v}, size)

        rec(part, 0)
        best_total += best[0]
    return max(lb, best_total)


def same_bound(ws, pair, ref):
    """Most correct candidates (proposals and same names) that can stay 'same'
    together under strict safety: the largest set of them with no conflict alone or two at a time
    (bench-tool conflicts). Conflicts of three or more are not counted, so this is
    an upper bound for any way of choosing."""
    o1 = onto_key(pair.split("-")[0])
    g = json.loads(run_bt("conflicts", ws))
    labels = []
    for a, b in g["nodes"]:
        a, b = a.lower(), b.lower()
        if not a.startswith(o1 + ":"):
            a, b = b, a
        labels.append((a, b))
    single = set(g["single"])
    good = [i for i, x in enumerate(labels) if x in ref and i not in single]
    # the same correspondence proposed twice counts once
    firsts = {}
    for i in good:
        firsts.setdefault(labels[i], i)
    good = sorted(firsts.values())
    return max_independent(good, [tuple(e) for e in g["pairs"]]), len(good)


def conference_hermit(spec, ours):
    """HermiT on each Conference pair: both ontologies plus one owl:equivalentClass
    per mapping kept as 'same', against our merge with the same mappings."""
    t0 = time.time()
    h = run_hermit(spec)
    cmp_ = compare_merges(spec, ours, h)
    new_h = cmp_["false_negatives"]
    h_new_total = cmp_["tp"] + len(cmp_["false_negatives"])
    empty_not_ours = [[r["pair"], u] for r in cmp_["unsat_rows"] for u in r["hermit_not_ours"]]
    ours_new = sum(len(ours[p]["new_sub"]) for p in spec["pairs"])
    log(f"conference hermit: {h_new_total} new subclass rules from kept mappings, "
        f"{len(empty_not_ours)} classes empty only for HermiT, {time.time() - t0:.1f} s")
    return {"new_subclass_rules_from_kept": h_new_total,
            "ours_new_subclass_rules_from_kept": ours_new,
            "merge_empty_not_ours": len(empty_not_ours),
            "ours_empty_not_reasoner": sum(len(r["ours_not_hermit"]) for r in cmp_["unsat_rows"]),
            "reasoner_consistent": all(h["pairs"][p]["consistent"] for p in spec["pairs"]),
            "missed": new_h, "empty_not_ours": empty_not_ours,
            "false_positives": cmp_["false_positives"],
            "note": "HermiT (owlready2 0.47) on each pair's two ontologies plus one owl:equivalentClass per mapping "
                    "kept as 'same'; new subclass rules between named classes of one ontology that hold in the merge "
                    "but not in that ontology alone, and classes empty in the merge but not alone (strict safety: 0). "
                    "missed lists [pair, subclass, superclass] HermiT derives and the engine does not"}


def oaei():
    """Class mappings made without a person, against the class correspondences of ra1."""
    for k in NAMES:
        classes_of(k)

    def one(pair):
        o1, o2 = [onto_key(x) for x in pair.split("-")]
        is_cls = lambda x: x[0].split(":", 1)[1] in classes_of(o1)
        ref = {x for x in norm_pairs(pair, [(a, b) for a, b, r in read_ra1(pair) if r == "="]) if is_cls(x)}
        ws = make_ws(f"oaei-{pair}", pair, mappings=proposals(pair))
        rep = check(ws)
        bound, good = same_bound(ws, pair, ref)
        same, weak, kept = set(), set(), []
        for m in rep["mappings"]:
            a, b = label_pair(m)
            src, dst = m["source"], m["target"]
            if not a.startswith(o1 + ":"):
                a, b = b, a
                src, dst = dst, src
            if m["relation"] == "same":
                same.add((a, b))
                kept.append((src.split(":", 1)[1], dst.split(":", 1)[1]))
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
        row["new_rules_after_selection"] = rep["summary"]["new_rules_after_selection"]
        row["strict_safety_bound"] = {"correct_candidates": good, "can_stay_same": bound}
        row["same_as_speed_baseline"] = verdict_digest(rep) == speed_baseline()["conference"].get(pair)
        log(f"oaei {pair}: kept-same F1 {row['kept_same']['f1']}; strict-safety bound {bound} of {good} correct candidates")
        # our merge with only the kept 'same' mappings, for the HermiT recheck below
        decs = [{"from": f"{o1}:{a}", "to": f"{o2}:{b}", "relation": "same"} for a, b in sorted(kept)]
        facts = json.loads(run_bt("merge", make_ws(f"oaei-kept-{pair}", pair, decisions=decs)))
        return row, counts, s["count"], s["of"], (pair, {"o1": o1, "o2": o2, "eq": sorted(kept)}, facts)

    results = _map_ordered(one, PAIRS, priority_fn=_pair_priority)
    rows = []
    tot = {k: [0, 0, 0] for k in ("kept_same", "same_or_weakened", "proposals")}
    resid = cons = 0
    kept_spec = {"ontologies": {k: reasoner_copy(k) for k in NAMES}, "pairs": {}}
    kept_ours = {}
    for row, counts, r_cnt, c_cnt, (pair, pspec, facts) in results:
        kept_spec["pairs"][pair] = pspec
        kept_ours[pair] = facts
        rows.append(row)
        for k, (tp, sel_n, ref_n) in counts.items():
            t = tot[k]; t[0] += tp; t[1] += sel_n; t[2] += ref_n
        resid += r_cnt; cons += c_cnt
    # the most 'same' F1 any choice can reach under strict safety: keep only correct
    # proposals that never conflict (precision 1), as many as the bound allows
    b_ok = sum(r["strict_safety_bound"]["can_stay_same"] for r in rows)
    b_ref = tot["kept_same"][2]
    b_r = b_ok / b_ref if b_ref else 0.0
    bound_out = {"correct_can_stay_same": b_ok,
                 "correct_candidates": sum(r["strict_safety_bound"]["correct_candidates"] for r in rows),
                 "reference": b_ref, "recall_max": round(b_r, 3),
                 "f1_max": round(2 * b_r / (1 + b_r), 3) if b_r else 0.0,
                 "method": "bench-tool conflicts: each correct 'same' proposal or same-name candidate alone and every two together under "
                           "strict safety (no new subclass or disjointness rule in one ontology, no emptied class); "
                           "the largest conflict-free set, at precision 1. Larger conflicts are not counted, so this "
                           "bounds every choice from above."}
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
           "target_f1": 0.667, "meets_target": micro["kept_same"]["f1"] > 0.667,
           "new_rules_after_selection": sum(r["new_rules_after_selection"] for r in rows),
           "strict_safety_bound": bound_out,
           "hermit": conference_hermit(kept_spec, kept_ours),
           "same_verdicts_as_speed_baseline": all(r["same_as_speed_baseline"] for r in rows),
           "verdicts_equal_speed_baseline": all(r["same_as_speed_baseline"] for r in rows),
           "speed_baseline_note": "every pair's verdicts equal those of the engine before the MOL-89 speed work "
                                  f"(commit {speed_baseline()['commit']}, bench/speed-baseline.json)",
           "rows": rows}
    write("oaei.json", out)
    return out


# ---------------------------------------------------------------- the 7 Conference ontologies in one workspace
JOINT_BASELINE = os.path.join(ROOT, "bench/joint-baseline.json")
OWL_EQ = "<http://www.w3.org/2002/07/owl#equivalentClass>"


def joint_ws(dirname="joint", decisions=None):
    """One workspace with the 7 Conference ontologies and, without `decisions`,
    all stored AI proposals of the 21 pairs, in the order of `proposals()`."""
    d = os.path.join(WORK, dirname)
    if os.path.exists(d):
        shutil.rmtree(d)
    for k, n in NAMES.items():
        od = os.path.join(d, "ontologies", k)
        os.makedirs(od)
        shutil.copy(os.path.join(DATA, "oaei/nt", n + ".nt"), os.path.join(od, "o.nt"))
    if decisions is None:
        os.makedirs(os.path.join(d, "mappings"))
        ms = [m for pair in PAIRS for m in proposals(pair)]
        json.dump({"mappings": ms}, open(os.path.join(d, "mappings/m.json"), "w"))
    else:
        os.makedirs(os.path.join(d, "decisions"))
        json.dump({"mappings": decisions}, open(os.path.join(d, "decisions/d.json"), "w"))
    return d


def class_iris(k):
    """local name (lower case) -> IRI of the named classes of one Conference ontology."""
    out = {}
    for line in open(os.path.join(DATA, "oaei/nt", NAMES[k] + ".nt")):
        m = re.match(r"<([^>]+)> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://www.w3.org/2002/07/owl#Class> \.", line)
        if m:
            out[local(m.group(1)).lower()] = m.group(1)
    return out


def joint_hermit(kept, ours):
    """HermiT on the 7 ontologies together plus one owl:equivalentClass per mapping
    kept as 'same', against each ontology alone: new subclass rules between named
    classes of one ontology, and classes empty only in the merge. Blank nodes get
    a prefix per ontology (each file numbers its own from _:b0)."""
    t0 = time.time()
    iris = {k: class_iris(k) for k in NAMES}
    path = os.path.join(WORK, "hermit-joint.nt")
    tmp = path + ".tmp"
    with open(tmp, "w") as fh:
        for k in NAMES:
            for line in open(reasoner_copy(k)):
                fh.write(re.sub(r"_:([A-Za-z0-9]+)", lambda m: f"_:{k}_{m.group(1)}", line))
        for a, b in kept:
            (oa, la), (ob, lb) = a.split(":", 1), b.split(":", 1)
            fh.write(f"<{iris[oa][la.lower()]}> {OWL_EQ} <{iris[ob][lb.lower()]}> .\n")
    os.replace(tmp, path)
    key = sha256_file(path)[:24] + "-" + sha256_file(os.path.join(ROOT, "bench/HermitBatch.java"))[:8]
    cache = os.path.join(DATA, "hermit-cache", "joint-" + key + ".json")
    if os.path.exists(cache):
        d = json.load(open(cache))
    else:
        d, secs = HERMIT_POOL.classify_timed(path)
        d = {"consistent": d["consistent"], "unsat": d["unsat"], "sub": d["sub"], "eq": d["eq"],
             "c1": d["c1"], "seconds": round(secs, 1)}
        os.makedirs(os.path.dirname(cache), exist_ok=True)
        json.dump(d, open(cache + ".tmp", "w"))
        os.replace(cache + ".tmp", cache)
    alone = hermit_alone(list(NAMES))
    owner = {iri: k for k, m in iris.items() for iri in m.values()}
    unsat = set(d["unsat"])
    merged_unsat = {f"{owner[u]}:{local(u)}".lower() for u in unsat if u in owner}
    alone_unsat = {f"{k}:{u}".lower() for k in NAMES for u in alone[k]["unsat"]}
    our_unsat = {u.lower() for u in ours["unsat_merged"]} | {u.lower() for u in ours["unsat_alone"]}
    empty_not_ours = sorted(merged_unsat - alone_unsat - our_unsat)
    new_h = set()
    if d["consistent"]:
        for k in NAMES:
            cls = set(iris[k].values())
            anc = _ancestors_by_local(d["sub"], d["eq"], cls, unsat)
            al = alone[k]["anc"]
            for c, ancs in anc.items():
                if c not in al:
                    continue
                for a in ancs:
                    if a not in al[c] and a != "Thing":
                        new_h.add((f"{k}:{c}".lower(), f"{k}:{a}".lower()))
    ours_new = {(a.lower(), b.lower()) for a, b in ours["new_sub"] if a.lower() not in merged_unsat}
    log(f"joint hermit: {len(new_h)} new subclass rules from kept mappings, {len(empty_not_ours)} classes empty only "
        f"for HermiT, {time.time() - t0:.1f} s")
    return {"consistent": d["consistent"],
            "new_subclass_rules_from_kept": len(new_h),
            "ours_new_subclass_rules_from_kept": len(ours_new),
            "merge_empty_not_ours": len(empty_not_ours), "empty_not_ours": empty_not_ours,
            "missed": sorted(map(list, new_h - ours_new)), "false_positives": sorted(map(list, ours_new - new_h)),
            "reasoner_seconds": d.get("seconds"),
            "note": "HermiT (owlready2 0.47) on the 7 ontologies together (blank nodes prefixed per ontology) plus one "
                    "owl:equivalentClass per mapping kept as 'same'; new subclass rules between named classes of one "
                    "ontology that hold in the merge but not in that ontology alone, and classes empty in the merge but "
                    "not alone (strict safety: 0). Cached in bench/data/hermit-cache/ under the input's SHA-256"}


def joint():
    """The 7 Conference ontologies and all 281 stored AI proposals in one workspace:
    one check, against the union of ra1 '=' class correspondences of the 21 pairs."""
    ws = joint_ws()
    n_props = sum(len(proposals(pair)) for pair in PAIRS)
    rep, secs, rss, steps, notes = check_rss(ws, keep=("[meta-ontology] new rules after selection",))
    ref = set()
    for pair in PAIRS:
        o1, o2 = [onto_key(x) for x in pair.split("-")]
        for a, b in norm_pairs(pair, [(a, b) for a, b, r in read_ra1(pair) if r == "="]):
            if a.split(":", 1)[1] in classes_of(o1) and b.split(":", 1)[1] in classes_of(o2):
                ref.add(tuple(sorted((a, b))))
    same, weak, kept = set(), set(), []
    for m in rep["mappings"]:
        pr = tuple(sorted(label_pair(m)))
        if m["relation"] == "same":
            same.add(pr)
            kept.append(sorted((m["source"], m["target"])))
        elif m["proposed_relation"] == "same" and m["reason"] == "weakened_new_rule":
            weak.add(pr)
    variants = {}
    for k, sel in (("kept_same", same), ("same_or_weakened", same | weak)):
        tp, p, r, f = prf(sel, ref)
        variants[k] = {"selected": len(sel), "correct": tp, "reference": len(ref),
                       "precision": round(p, 3), "recall": round(r, 3), "f1": round(f, 3)}
    try:
        micro = json.load(open(os.path.join(RES, "oaei.json")))["micro"]
    except (OSError, ValueError, KeyError):
        micro = {}
    rounds = [l for l in steps if l.startswith("[meta-ontology] time: minimal weakening round ")]
    after = [int(re.search(r": (\d+)", l).group(1)) for l in notes]
    summ = rep["summary"]
    digest = verdict_digest(rep)
    try:
        base = json.load(open(JOINT_BASELINE))
    except (OSError, ValueError):
        base = {}
    same_as_base = digest == base.get("digest")
    if not same_as_base and base.get("rows"):
        was = {(r["from"], r["to"]): r for r in base["rows"]}
        diff = [[m["source"], m["target"], m["relation"], m["status"], m["reason"]] for m in rep["mappings"]
                if (lambda w: w is None or [w["relation"], w["status"], w["reason"]] != [m["relation"] or "", m["status"], m["reason"]])(
                    was.get((m["source"], m["target"])))]
        log(f"joint: {len(diff)} verdicts differ from bench/joint-baseline.json: {diff[:5]}")
    decs = [{"from": a, "to": b, "relation": "same"} for a, b in sorted(kept)]
    ours = json.loads(run_bt("merge", joint_ws("joint-kept", decisions=decs)))
    def phase(name):
        for l in steps:
            m = re.match(r"\[meta-ontology\] time: (.+?) (\d+) ms", l)
            if m and m.group(1) == name:
                return round(int(m.group(2)) / 1000, 1)
        return None
    out = {"ontologies": len(NAMES), "proposals": n_props, "candidates": summ["residual"]["of"],
           "check_seconds": round(secs, 1), "check_seconds_limit": 60, "peak_rss_mb": round(rss),
           "phase_seconds": {k: phase(k) for k in ("selection", "minimal weakening retry", "minimal weakening relations",
                                                   "minimal weakening", "power", "items")},
           "rounds": len(rounds), "status": summ["status"],
           "residual_rate": round(summ["residual"]["count"] / summ["residual"]["of"], 3) if summ["residual"]["of"] else 0.0,
           "residual": summ["residual"]["count"],
           "new_rules_after_selection": summ["new_rules_after_selection"],
           "new_rules_after_selection_log": after[0] if after else None,
           "kept_same": variants["kept_same"], "same_or_weakened": variants["same_or_weakened"],
           "pairwise": micro.get("kept_same", {}), "pairwise_same_or_weakened": micro.get("same_or_weakened", {}),
           "hermit": joint_hermit([tuple(x) for x in sorted(kept)], ours),
           "verdict_digest": digest,
           "same_verdicts_as_joint_baseline": same_as_base,
           "joint_baseline_note": "verdicts equal those of the engine before the MOL-112 speed work "
                                  f"(commit {base.get('commit', '?')}, bench/joint-baseline.json)",
           "compared_with": "the union of the ra1 '=' correspondences between classes of the 21 pairs; "
                            "pairwise is oaei.json micro (each pair checked alone)",
           "incremental_check_note": "issue #108: of the caches this check keeps, those that depend on one ontology "
                                     "alone (its class closures, and the memo of which two of its classes it already "
                                     "makes disjoint) stay valid when only mappings change and could be kept between "
                                     "runs under the ontology's hash; the merge closures depend on every kept mapping "
                                     "and are made again each round"}
    log(f"joint: {out['check_seconds']} s, {out['rounds']} rounds, kept-same F1 {variants['kept_same']['f1']} "
        f"(pairwise {micro.get('kept_same', {}).get('f1')}), same as baseline {same_as_base}")
    write("joint.json", out)
    return out


# ---------------------------------------------------------------- Persistent HermiT JVM pool
class _HermitWorker:
    def __init__(self, cp, main="HermitBatch"):
        self.proc = subprocess.Popen(
            [JAVA, "-Xmx3000M", "-cp", cp, main],
            stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
            text=True, bufsize=1,
        )

    def request(self, line):
        self.proc.stdin.write(line + "\n")
        self.proc.stdin.flush()
        resp = self.proc.stdout.readline()
        if not resp:
            err = self.proc.stderr.read()
            raise RuntimeError(f"HermitBatch terminated unexpectedly: {err[-2000:]}")
        data = json.loads(resp)
        if "error" in data:
            raise RuntimeError(f"HermitBatch error: {data['error']}")
        return data

    def close(self):
        try:
            if self.proc.poll() is None:
                self.proc.stdin.write("QUIT\n")
                self.proc.stdin.flush()
                self.proc.wait(timeout=5)
        except Exception:
            try:
                self.proc.kill()
            except Exception:
                pass


class HermitPool:
    """Pool of persistent JVMs running bench/HermitBatch.java (or `main`, another class
    of bench/) against owlready2's bundled HermiT.jar."""

    def __init__(self, size=4, main="HermitBatch"):
        self.main = main
        self.size = max(1, min(size, WORKERS))
        self._lock = threading.Lock()
        self._cp = None
        self._q = queue.Queue()
        self._workers = []

    def _ensure_compiled(self):
        if self._cp is not None:
            return self._cp
        with self._lock:
            if self._cp is not None:
                return self._cp
            owl_dir = subprocess.run(
                [venv_python(), "-I", "-c", "import owlready2, os; print(os.path.dirname(owlready2.__file__))"],
                capture_output=True, text=True, check=True,
            ).stdout.strip()
            h_dir = os.path.join(owl_dir, "hermit")
            jar_cp = f"{h_dir}:{h_dir}/HermiT.jar"
            cls_dir = os.path.join(WORK, "hermit-cls")
            os.makedirs(cls_dir, exist_ok=True)
            src = os.path.join(ROOT, "bench", self.main + ".java")
            cls_file = os.path.join(cls_dir, self.main + ".class")
            if not os.path.exists(cls_file) or os.path.getmtime(cls_file) < os.path.getmtime(src):
                javac = os.path.join(os.path.dirname(JAVA), "javac")
                if not os.path.exists(javac):
                    javac = shutil.which("javac") or "javac"
                p = subprocess.run([javac, "-cp", jar_cp, "-d", cls_dir, src], capture_output=True, text=True)
                if p.returncode != 0:
                    raise RuntimeError(f"javac {self.main}.java failed:\n{p.stderr[-2000:]}")
            self._cp = f"{cls_dir}:{jar_cp}"
            return self._cp

    def _acquire(self):
        try:
            return self._q.get_nowait()
        except queue.Empty:
            pass
        cp = self._ensure_compiled()
        with self._lock:
            if len(self._workers) < self.size:
                w = _HermitWorker(cp, self.main)
                self._workers.append(w)
                return w
        return self._q.get()

    def _release(self, w):
        self._q.put(w)

    def classify(self, nt_path):
        return self.classify_timed(nt_path)[0]

    def classify_timed(self, nt_path):
        """Classification and the seconds HermiT ran, timed after a JVM is free."""
        w = self._acquire()
        try:
            t = time.perf_counter()
            res = w.request(f"CLASSIFY\t{nt_path}")
            return res, time.perf_counter() - t
        finally:
            self._release(w)

    def merge(self, path1, path2, eq_pairs):
        eq_spec = ",".join(f"{a}={b}" for a, b in eq_pairs)
        w = self._acquire()
        try:
            return w.request(f"MERGE\t{path1}\t{path2}\t{eq_spec}")
        finally:
            self._release(w)

    def facts(self, nt_path):
        """CLASSIFY, plus the properties HermiT entails to be functional."""
        w = self._acquire()
        try:
            return w.request(f"FACTS\t{nt_path}")
        finally:
            self._release(w)

    def close(self):
        with self._lock:
            for w in self._workers:
                w.close()
            self._workers.clear()


HERMIT_POOL = HermitPool(size=4)
atexit.register(HERMIT_POOL.close)


def venv_python():
    return os.path.join(ROOT, "bench/.venv/bin/python")


def _ancestors_by_local(sub, eq, class_iris, unsat_set):
    clos = closure(sub, eq, class_iris)
    by_c = {}
    for a, b in clos:
        if a in class_iris and b in class_iris and a not in unsat_set and b not in unsat_set:
            by_c.setdefault(a, set()).add(b)
    out = {}
    for c in class_iris:
        if c in unsat_set:
            continue
        cname = local(c)
        out[cname] = sorted({local(b) for b in by_c.get(c, ()) if local(b) != cname})
    return out


def hermit_alone(keys):
    """Classify each OAEI ontology alone via persistent HermiT JVM pool (cached)."""
    missing = []
    with _HERMIT_ALONE_LOCK:
        for k in keys:
            if k not in _HERMIT_ALONE_CACHE:
                missing.append(k)
    if missing:
        def one(k):
            d = HERMIT_POOL.classify(reasoner_copy(k))
            cset = set(d["c1"])
            unsat_set = set(d["unsat"])
            ok = d["consistent"]
            return k, {
                "consistent": ok,
                "unsat": sorted(local(u) for u in unsat_set if u in cset),
                "anc": _ancestors_by_local(d["sub"], d["eq"], cset, unsat_set) if ok else {},
            }
        with ThreadPoolExecutor(max_workers=min(HERMIT_POOL.size, len(missing))) as ex:
            for k, val in ex.map(one, missing):
                with _HERMIT_ALONE_LOCK:
                    _HERMIT_ALONE_CACHE[k] = val
    with _HERMIT_ALONE_LOCK:
        return {k: _HERMIT_ALONE_CACHE[k] for k in keys}


def run_hermit(spec):
    alone = hermit_alone(list(spec["ontologies"].keys()))
    pairs = {}
    pair_items = list(spec["pairs"].items())
    if pair_items:
        def one_pair(item):
            pair, p = item
            d = HERMIT_POOL.merge(spec["ontologies"][p["o1"]], spec["ontologies"][p["o2"]], p["eq"])
            c1, c2 = set(d["c1"]), set(d["c2"])
            unsat_set = set(d["unsat"])
            ok = d["consistent"]
            return pair, {
                "consistent": ok,
                "unsat": sorted(
                    [p["o1"] + ":" + local(u) for u in c1 if u in unsat_set]
                    + [p["o2"] + ":" + local(u) for u in c2 if u in unsat_set]
                ),
                "anc": {
                    p["o1"]: _ancestors_by_local(d["sub"], d["eq"], c1, unsat_set) if ok else {},
                    p["o2"]: _ancestors_by_local(d["sub"], d["eq"], c2, unsat_set) if ok else {},
                },
            }
        with ThreadPoolExecutor(max_workers=min(HERMIT_POOL.size, len(pair_items))) as ex:
            for pair, val in ex.map(one_pair, pair_items):
                pairs[pair] = val
    return {"alone": alone, "pairs": pairs}


def reasoner_copy(k):
    """The N-Triples of an ontology with xsd:date and xsd:time replaced by rdfs:Literal:
    HermiT rejects both (they are not in the OWL 2 datatype map)."""
    with _REASONER_COPY_LOCK:
        if k in _REASONER_COPY_CACHE:
            return _REASONER_COPY_CACHE[k]
        out = os.path.join(WORK, "hermit-" + k + ".nt")
        tmp = out + ".tmp"
        with open(tmp, "w") as fh:
            for line in open(os.path.join(DATA, "oaei/nt", NAMES[k] + ".nt")):
                for dt in ("date", "time"):
                    line = line.replace(f"<http://www.w3.org/2001/XMLSchema#{dt}> .", "<http://www.w3.org/2000/01/rdf-schema#Literal> .")
                fh.write(line)
        os.replace(tmp, out)
        _REASONER_COPY_CACHE[k] = out
        return out


def compare_merges(spec, ours, h):
    """Our merge facts (`bench-tool merge` per pair) against HermiT's (`run_hermit`):
    new subclass rules among one ontology's named classes, named, and classes
    empty in the merge."""
    agree_unsat = True
    unsat_rows = []
    tp = 0
    fns, fps = [], []
    for pair in spec["pairs"]:
        o1, o2 = spec["pairs"][pair]["o1"], spec["pairs"][pair]["o2"]
        hp = h["pairs"][pair]
        our_unsat = {u.lower() for u in ours[pair]["unsat_merged"]}
        h_alone_unsat = {f"{o}:{u}".lower() for o in (o1, o2) for u in h["alone"][o]["unsat"]}
        h_unsat = {u.lower() for u in hp["unsat"]}
        missing = sorted(our_unsat - h_unsat)
        if missing or not hp["consistent"] and our_unsat:
            agree_unsat = agree_unsat and not missing
        new_h_unsat = h_unsat - h_alone_unsat - {u.lower() for u in ours[pair].get("unsat_alone", [])}
        unsat_rows.append({"pair": pair, "ours": len(our_unsat), "hermit": len(h_unsat),
                           "ours_not_hermit": missing, "hermit_consistent": hp["consistent"],
                           "hermit_not_ours": sorted(new_h_unsat - our_unsat)})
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
        tp += len(o_new & h_new)
        fps += [[pair, a, b] for a, b in sorted(o_new - h_new)]
        fns += [[pair, a, b] for a, b in sorted(h_new - o_new)]
    return {"agree_unsat": agree_unsat, "unsat_rows": unsat_rows, "tp": tp,
            "false_negatives": fns, "false_positives": fps}


def ra1_table():
    spec = {"ontologies": {k: reasoner_copy(k) for k in NAMES}, "pairs": {}}

    def one(pair):
        o1, o2 = [onto_key(x) for x in pair.split("-")]
        cells = read_ra1(pair)
        eq = [(a, b) for a, b, r in cells if r == "="]
        decs = [{"from": f"{o1}:{a}", "to": f"{o2}:{b}", "relation": "same"} for a, b in eq]
        ws = make_ws(f"ra1-{pair}", pair, decisions=decs)
        rep = check(ws)
        facts = json.loads(run_bt("merge", ws))
        st = rep["summary"]["status"]
        row = {"pair": pair, "mappings": len(eq), "match": st["match"], "difference": st["difference"],
               "conflict": st["conflict"], "unconfirmed": st["unconfirmed"],
               "merge_empty_classes": len([u for u in facts["unsat_merged"] if u not in facts["unsat_alone"]]),
               "new_subclass_rules": len(facts["new_sub"]),
               "items": len(rep["items"])}
        log(f"ra1 {pair}: {st}")
        return pair, {"o1": o1, "o2": o2, "eq": eq}, facts, row

    results = _map_ordered(one, PAIRS, priority_fn=_pair_priority)
    rows = []
    ours = {}
    for pair, pspec, facts, row in results:
        spec["pairs"][pair] = pspec
        ours[pair] = facts
        rows.append(row)
    t0 = time.time()
    h = run_hermit(spec)
    log(f"hermit: {time.time() - t0:.1f} s")
    cmp_ = compare_merges(spec, ours, h)
    agree_unsat = cmp_["agree_unsat"]
    unsat_rows = cmp_["unsat_rows"]
    tp, fp, fn = cmp_["tp"], len(cmp_["false_positives"]), len(cmp_["false_negatives"])
    prec = tp / (tp + fp) if tp + fp else 1.0
    rec = tp / (tp + fn) if tp + fn else 1.0
    out = {"rows": rows, "unsat": unsat_rows, "unsat_all_agree_with_hermit": agree_unsat,
           "reasoner_note": "xsd:date and xsd:time are read as rdfs:Literal by HermiT, which rejects both; data ranges take no part in the class reasoning compared here",
           "new_rule_check": {"compared_with": "HermiT (owlready2 0.47) on the same merge; subclass rules between named classes of one ontology",
                              "true_positive": tp, "false_positive": fp, "false_negative": fn,
                              "precision": round(prec, 3), "recall": round(rec, 3),
                              "false_negatives": cmp_["false_negatives"],
                              "false_positives": cmp_["false_positives"],
                              "lists_note": "each entry is [pair, subclass, superclass]: false_negatives are rules "
                                            "HermiT derives from the merge and the engine does not, false_positives "
                                            "the other way"}}
    write("ra1.json", out)
    return out


# ---------------------------------------------------------------- 1,000 random core ontologies (criterion 8)
def hermit_classify(nt_path):
    """Run HermiT (bundled with owlready2) on an N-Triples file via the persistent
    JVM batch pool and return (subclass pairs, equivalence groups)."""
    d = HERMIT_POOL.classify(nt_path)
    return [tuple(p) for p in d["sub"]], d["eq"]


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
    ours = json.loads(run_bt("judge", inp))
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

    rows = _map_ordered(one, PAIRS, priority_fn=_pair_priority)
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
    with _SUP_LOCK:
        if not _SUP:
            alone = hermit_alone(list(NAMES.keys()))
            for k, a in alone.items():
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


# ---------------------------------------------------------------- real cases made without the reference (MOL-118)
REALDATA = os.path.join(ROOT, "bench/realdata")


def norm_name(label):
    """A class's local name without case, '_' or '-' (`cmt:Reviewer` -> `reviewer`)."""
    return label.split(":", 1)[1].replace("_", "").replace("-", "").lower()


def some_count(k):
    """'some value' restrictions in an OAEI ontology's N-Triples."""
    with open(os.path.join(DATA, "oaei/nt", NAMES[k] + ".nt")) as f:
        return sum(1 for line in f if "#someValuesFrom>" in line)


# The candidate rules of bench/realdata/match-rules.md, committed before any of them
# was scored against ra1 (`preregistered_commit` in realdata.json). Each reads one
# 'same' row that the engine would have made a match before MOL-125 (`current`).
PREREGISTERED_COMMIT = "3b9695cd12f8389c2eb58743682e6f6a34c23cd3"
# Part 1 (MOL-125) was committed in the first, Part 2 (MOL-132) in the second
PREREGISTERED_COMMITS = {"MOL-125": "90166bb10fafb800a063563eedde6e0315d511f9", "MOL-132": PREREGISTERED_COMMIT}
MATCH_RULES_PART1 = [
    ("current", "some substitute is caught (power above 0): the engine before MOL-125",
     lambda m: True),
    ("identifiable", "no class with the same cases passes the checks in either side's place",
     lambda m: m.get("same_cases_rival") is None),
    ("identifiable_target", "no class with the same cases passes the checks in the target's place",
     lambda m: m.get("same_cases_rival") is None or m["same_cases_rival"]["side"] == "source"),
    ("identifiable_definitions", "as identifiable, but the definitions choose between the mapping and such a "
     "class (data first, then definitions, as among passing candidates): the engine's rule",
     lambda m: m.get("rival") is None),
    ("near_power", "a parent, child or sibling of the target is caught",
     lambda m: (m.get("power_near") or {}).get("caught", 0) > 0),
    ("near_data_power", "a parent, child or sibling of the target is caught by the cases",
     lambda m: (m.get("power_near") or {}).get("data", 0) > 0),
    ("min_cases_3", "the two classes share at least 3 cases",
     lambda m: m["evidence"]["data"]["both"] >= 3),
    ("identifiable_min_cases_3", "identifiable and min_cases_3",
     lambda m: m.get("same_cases_rival") is None and m["evidence"]["data"]["both"] >= 3),
]


def _applies(m):
    """Part 2 is about a mapping whose shared things rest on an AI's typing alone and
    that no person or declaration vouches for."""
    fr = m["evidence"]["from"]
    return m.get("cases_typed_by_ai") is True and "human" not in fr and not m["evidence"].get("declared_by")


def _nb(m, side):
    return (((m.get("neighbours_refuted") or {}).get(side)) or {}).get("refuted", 0) > 0


def _other_ground(m):
    return not _applies(m) or any(x != "data" for x in m["evidence"]["from"])


def _ai_rival(m):
    return not _applies(m) or m.get("same_cases_rival") is None


def _ai_neighbour(m):
    return not _applies(m) or (_nb(m, "source") and _nb(m, "target"))


MATCH_RULES = MATCH_RULES_PART1 + [
    ("other_ground", "Part 2 (a): an AI-typed mapping needs a ground other than the cases",
     lambda m: m.get("rival") is None and _other_ground(m)),
    ("ai_rival", "Part 2 (b): an AI-typed mapping has no same-cases rival on either side, whatever the definitions say",
     lambda m: m.get("rival") is None and _ai_rival(m)),
    ("ai_neighbour", "Part 2 (c): for an AI-typed mapping the cases refute a neighbour on each side",
     lambda m: m.get("rival") is None and _ai_neighbour(m)),
    ("ai_neighbour_target", "as ai_neighbour, on the target side only",
     lambda m: m.get("rival") is None and (not _applies(m) or _nb(m, "target"))),
    ("ai_neighbour_either", "as ai_neighbour, on either side",
     lambda m: m.get("rival") is None and (not _applies(m) or _nb(m, "source") or _nb(m, "target"))),
    ("tests_only", "other_ground, ai_rival and ai_neighbour: AI-typed cases test a mapping, they never ground it "
     "(the engine's rule)",
     lambda m: m.get("rival") is None and _other_ground(m) and _ai_rival(m) and _ai_neighbour(m)),
    ("non_ai_ground", "an AI-typed mapping needs a shared name, label or iri",
     lambda m: m.get("rival") is None and (not _applies(m) or any(
         x in ("name", "label", "iri-name", "synonym") for x in m["evidence"]["from"]))),
    ("other_ground_min_cases_2", "other_ground, and an AI-typed mapping's classes share at least 2 things",
     lambda m: m.get("rival") is None and _other_ground(m) and (not _applies(m) or m["evidence"]["data"]["both"] >= 2)),
]
CHOSEN_RULE = "tests_only"


# Part 4 (MOL-175): rule S. The engine decides as 2047e97 did and reports a downgrade
# that rests on AI-typed cases alone as an unconfirmed 'same' (`DataRule`,
# MetaOntology/Logic/DataRule.lean). 'before' is the 2047e97 engine itself, built
# from git and run on the same workspaces here, never an estimate.
DATA_RULE = "S"
DATA_RULE_PREREGISTERED_COMMIT = "a03bc2225a7a1edc6b914867b45a524eba5214bf"
BEFORE_ENGINE_COMMIT = "2047e9785cf0752a50be205f4ee4ea103d5ad9c9"
_before_lock = threading.Lock()


def before_engine():
    """The meta-ontology binary of BEFORE_ENGINE_COMMIT: a detached git worktree under
    bench/data/work (ignored by git), built once with lake."""
    d = os.path.join(WORK, "engine-" + BEFORE_ENGINE_COMMIT[:7])
    exe = os.path.join(d, ".lake/build/bin/meta-ontology")
    with _before_lock:
        if not os.path.exists(exe):
            if not os.path.isdir(d):
                subprocess.run(["git", "-C", ROOT, "worktree", "add", "--detach", d, BEFORE_ENGINE_COMMIT],
                               check=True, capture_output=True)
            log(f"realdata: building the engine of {BEFORE_ENGINE_COMMIT[:7]} in {d}")
            subprocess.run(["lake", "build", "meta-ontology"], cwd=d, check=True, capture_output=True)
        return exe


def _ws_digest(ws):
    """SHA-256 of every file of a workspace, by path: the key of a cached report."""
    import hashlib
    h = hashlib.sha256()
    for root, _, files in sorted(os.walk(ws)):
        for f in sorted(files):
            path = os.path.join(root, f)
            h.update(os.path.relpath(path, ws).encode() + b"\0")
            h.update(open(path, "rb").read())
    return h.hexdigest()


def check_before(ws, env=None):
    """The report of the 2047e97 engine on `ws`, cached by the workspace's bytes."""
    key = _ws_digest(ws) + BEFORE_ENGINE_COMMIT
    cache = ws + "-before.json"
    if os.path.exists(cache):
        c = json.load(open(cache))
        if c.get("key") == key:
            return c["report"]
    bws = ws + "-before"
    if os.path.exists(bws):
        shutil.rmtree(bws)
    shutil.copytree(ws, bws)
    rep = check(bws, env=env, mo=before_engine())
    rep = {"mappings": [{k: m.get(k) for k in ("source", "target", "relation", "status", "reason", "evidence")}
                        for m in rep["mappings"]]}
    json.dump({"key": key, "report": rep}, open(cache, "w"))
    return rep


def origin_of(m):
    """Where a candidate came from: an AI proposal, a shared name or label, or only
    the engine's own data candidates (bench/realdata/match-rules.md)."""
    fr = m["evidence"]["from"]
    if "ai" in fr:
        return "ai"
    if any(x in fr for x in ("name", "label", "iri-name", "synonym")):
        return "name"
    return "data" if fr == ["data"] else "other"


def realdata():
    """The 21 Conference pairs with the stored AI proposals and real ESWC 2023 cases.

    bench/realdata/cases/<ontology>.json holds the things of ESWC 2023 (DBLP and
    the conference pages) typed into one ontology's classes by a model that saw
    only that ontology, never ra1 (bench/realdata/README.md). Shared keys make the
    data evidence that gives the checks their power, so 'match' is reached here
    without any case written from the reference. ra1 is read only to score."""
    t0 = time.time()
    meta = json.load(open(os.path.join(REALDATA, "assign/meta.json")))
    ents = json.load(open(os.path.join(REALDATA, "entities.json")))["entities"]
    cases = {n: json.load(open(os.path.join(REALDATA, "cases", n + ".json")))["cases"] for n in NAMES.values()}
    for k in NAMES:
        classes_of(k)

    def one(pair):
        o1, o2 = [onto_key(x) for x in pair.split("-")]
        ra1 = read_ra1(pair)
        ref_all = norm_pairs(pair, [(a, b) for a, b, r in ra1 if r == "="])
        is_cls = lambda x: x[0].split(":", 1)[1] in classes_of(o1)
        ref = {x for x in ref_all if is_cls(x)}
        rel_of = {}
        for a, b, r in ra1:
            rel_of[(f"{o1}:{a}".lower(), f"{o2}:{b}".lower())] = r
        spec = {o: cases[NAMES[onto_key(o)]] for o in pair.split("-")}
        # an ontology rich in 'some value' axioms (iasted: 133) makes every check of a
        # real individual costly: such a pair runs on the engine's parallel path, which
        # gives the same report (MEMORY.md item 11)
        env = {"META_ONTOLOGY_PAR_MIN_RULES": "0"} if any(some_count(onto_key(o)) >= 100 for o in pair.split("-")) else None
        ws = make_ws(f"realdata-{pair}", pair, mappings=proposals(pair), cases=spec,
                     cases_by=f"ai:{meta['model']}")
        rep = check(ws, env=env)
        old = check_before(ws, env=env)
        keys = {o: {} for o in (o1, o2)}
        for o in pair.split("-"):
            for c in spec[o]:
                keys[onto_key(o)].setdefault(c["type"].lower(), set()).add(c["key"])
        sup = superclasses(pair)

        def closure(onto, cls):
            # the keys of cls and of every class HermiT places below it in that ontology alone
            out = set()
            for t, ks in keys[onto].items():
                if t == cls or cls in sup[onto].get(t, set()):
                    out |= ks
            return out

        known2 = set().union(*keys[o2].values()) if keys[o2] else set()
        same, matches, wrong, moved = set(), [], [], []
        # every row the engine would have made a match before MOL-125, with the verdict
        # of each candidate rule and its origin
        before = []
        disagree = {"proposals": 0, "status": {}, "residual": 0, "reasons": {}, "kept_as": {}}
        for m in rep["mappings"]:
            a, b = label_pair(m)
            src, dst = m["source"], m["target"]
            if not a.startswith(o1 + ":"):
                a, b, src, dst = b, a, dst, src
            d = m["evidence"]["data"]
            if "ai" in m["evidence"]["from"] and (d["only_source"] or d["only_target"]):
                # every stored proposal says 'same' (`proposals`); here the cases put things in
                # one class and not the other, so it must not become a match. The candidate
                # takes the relation the data gives (`proposed_relation`) when they share things
                disagree["proposals"] += 1
                for k, v in (("status", m["status"]), ("reasons", m["reason"] or "-"), ("kept_as", m["relation"] or "none")):
                    disagree[k][v] = disagree[k].get(v, 0) + 1
                disagree["residual"] += bool(m["residual"])
            if m["relation"] != "same":
                continue
            same.add((a, b))
            if m["status"] == "match" or m["reason"] in ("indistinguishable", "cases_not_independent"):
                before.append({"ok": (a, b) in ref_all, "origin": origin_of(m),
                               "rules": [n for n, _, f in MATCH_RULES if f(m)]})
            if m["status"] == "match":
                ok = (a, b) in ref_all
                matches.append((a, b, ok))
                if not ok:
                    data_same = d["relation"] == "same" or (d["both"] > 0 and not d["only_source"] and not d["only_target"])
                    wrong.append({"pair": pair, "source": src, "target": dst, "origin": origin_of(m),
                                  "reference_relation": rel_of.get((a, b)) or "none",
                                  "data": {"both": d["both"], "only_source": d["only_source"], "only_target": d["only_target"]},
                                  "cause": "typing" if data_same else "engine",
                                  # the same local name: ra1 may leave out a true pair
                                  "same_name": norm_name(a) == norm_name(b),
                                  "why": "the two typings put exactly the same things in both classes (in one conference, "
                                         "two different concepts can hold the same things), so the data supports 'same'; "
                                         "the error, or a gap in ra1, is in the typing, not in the check" if data_same else
                                         "the data does not support 'same': the engine made this match"})
            if m["status"] in ("match", "unconfirmed"):
                q, t = a.split(":", 1)[1], b.split(":", 1)[1]
                ref_ans = closure(o1, q) & known2
                got = closure(o2, t)
                if ref_ans or got:
                    moved.append({"question": a, "moved_to": b, "status": m["status"], "correct": ref_ans == got})
        # Part 4: AI 'same' proposals whose cases disagree (every case here is AI-typed),
        # downgraded (difference or discarded), now and with the 2047e97 engine
        def oriented(m):
            a, b = label_pair(m)
            return (a, b) if a.startswith(o1 + ":") else (b, a)

        def ai_disagree(m):
            d_ = m["evidence"]["data"]
            return "ai" in m["evidence"]["from"] and bool(d_["only_source"] or d_["only_target"])

        down = lambda m: m["status"] in ("difference", "discarded")
        old_of = {oriented(m): m for m in old["mappings"]}
        aid = {"proposals": 0, "ra1_equal": 0, "ra1_equal_downgraded": 0, "other": 0, "other_downgraded": 0,
               "ra1_equal_downgraded_before": 0, "other_downgraded_before": 0,
               "ai_only": 0, "ai_only_confirmed": 0, "ai_only_confirmed_before": 0, "status": {}, "status_before": {},
               "suggest": {}, "rows_changed_otherwise": 0}
        for m in rep["mappings"]:
            x = oriented(m)
            om = old_of.get(x)
            if ai_disagree(m):
                side = "ra1_equal" if x in ref_all else "other"
                aid["proposals"] += 1
                aid[side] += 1
                aid[side + "_downgraded"] += down(m)
                aid["status"][m["status"]] = aid["status"].get(m["status"], 0) + 1
            if m.get("ai_cases_only"):
                aid["ai_only"] += 1
                aid["ai_only_confirmed"] += down(m)
                aid["ai_only_confirmed_before"] += bool(om and down(om))
            if m.get("reason") == "ai_cases_disagree":
                sg = m.get("ai_cases_suggest") or "-"
                aid["suggest"][sg] = aid["suggest"].get(sg, 0) + 1
            elif om is None or any(om[k] != m[k] for k in ("relation", "status", "reason")):
                # every other row is as the 2047e97 engine left it (condition (a))
                aid["rows_changed_otherwise"] += 1
        for m in old["mappings"]:
            if ai_disagree(m):
                side = "ra1_equal" if oriented(m) in ref_all else "other"
                aid[side + "_downgraded_before"] += down(m)
                aid["status_before"][m["status"]] = aid["status_before"].get(m["status"], 0) + 1
        old_matches = {oriented(m) for m in old["mappings"] if m["status"] == "match"}
        aid["match_before"] = len(old_matches)
        aid["match_correct_before"] = len(old_matches & ref_all)
        aid["same_matches_as_before"] = old_matches == {(a, b) for a, b, _ in matches}
        old_same = {oriented(m) for m in old["mappings"] if m["relation"] == "same" and is_cls(oriented(m))}
        aid["kept_same_before"] = {"selected": len(old_same), "correct": len(old_same & ref)}
        sel = {x for x in same if is_cls(x)}
        tp, p, r, f = prf(sel, ref)
        st = rep["summary"]["status"]
        reasons = {}
        for m in rep["mappings"]:
            if m["relation"] == "same":
                reasons[m["reason"] or "-"] = reasons.get(m["reason"] or "-", 0) + 1
        log(f"realdata {pair}: {len(matches)} match ({sum(ok for *_, ok in matches)} in ra1), kept same {len(sel)}, "
            f"F1 {round(f, 3)}, power_zero {reasons.get('power_zero', 0)}")
        return {"pair": pair, "match": len(matches), "match_correct": sum(ok for *_, ok in matches),
                "kept_same": {"selected": len(sel), "correct": tp, "reference": len(ref),
                              "precision": round(p, 3), "recall": round(r, 3), "f1": round(f, 3)},
                "power_zero": reasons.get("power_zero", 0), "no_cases": reasons.get("no_cases", 0),
                "status": st, "data_disagrees": disagree,
                "questions_moved": len(moved), "questions_correct": sum(x["correct"] for x in moved),
                "match_questions_moved": sum(x["status"] == "match" for x in moved),
                "match_questions_correct": sum(x["status"] == "match" and x["correct"] for x in moved),
                "indistinguishable": reasons.get("indistinguishable", 0),
                "cases_not_independent": reasons.get("cases_not_independent", 0),
                "independence_failed": {k: sum(1 for m in rep["mappings"] if (m.get("independence") or {}).get("failed") == k)
                                        for k in ("no_other_ground", "rival", "no_neighbour_refuted")},
                "ai_disagree": aid,
                "wrong_answers": [x for x in moved if not x["correct"]][:5]}, (wrong, before)

    res = _map_ordered(one, PAIRS, priority_fn=_pair_priority)
    rows = [r for r, _ in res]
    wrong = [w for _, (ws, _) in res for w in ws]
    before = [b for _, (_, bs) in res for b in bs]

    def score(rows_):
        n, ok = len(rows_), sum(b["ok"] for b in rows_)
        return {"match": n, "correct": ok, "wrong": n - ok, "precision": round(ok / n, 3) if n else None}

    base_ok = sum(b["ok"] for b in before)
    # Part 2 counts the correct matches each rule loses against the MOL-129 rule too
    mol129_ok = sum(b["ok"] for b in before if "identifiable_definitions" in b["rules"])
    rules_tried = []
    for name, text, _ in MATCH_RULES:
        kept = [b for b in before if name in b["rules"]]
        sc = score(kept)
        rules_tried.append(dict(sc, rule=name, text=text, chosen=name == CHOSEN_RULE,
                                part=1 if any(name == n for n, _, _ in MATCH_RULES_PART1) else 2,
                                correct_lost=base_ok - sc["correct"],
                                correct_lost_vs_identifiable_definitions=mol129_ok - sc["correct"]))
    by_origin = {}
    for o in sorted({b["origin"] for b in before}):
        rows_o = [b for b in before if b["origin"] == o]
        by_origin[o] = {r: score([b for b in rows_o if r in b["rules"]])
                        for r in ("current", "identifiable_definitions", CHOSEN_RULE)}
    n_match = sum(r["match"] for r in rows)
    n_ok = sum(r["match_correct"] for r in rows)
    ks = [r["kept_same"] for r in rows]
    tp, sel, ref = sum(k["correct"] for k in ks), sum(k["selected"] for k in ks), sum(k["reference"] for k in ks)
    p, rc = (tp / sel if sel else 0.0), (tp / ref if ref else 0.0)
    dis = {"proposals": 0, "status": {}, "residual": 0, "reasons": {}, "kept_as": {}}
    for r in rows:
        d = r["data_disagrees"]
        dis["proposals"] += d["proposals"]; dis["residual"] += d["residual"]
        for k in ("status", "reasons", "kept_as"):
            for x, n in d[k].items():
                dis[k][x] = dis[k].get(x, 0) + n
    def _sum(key):
        return sum(r["ai_disagree"][key] for r in rows)

    def _merge(key):
        out_ = {}
        for r in rows:
            for k_, v_ in r["ai_disagree"][key].items():
                out_[k_] = out_.get(k_, 0) + v_
        return dict(sorted(out_.items()))

    kb_sel, kb_ok = sum(r["ai_disagree"]["kept_same_before"]["selected"] for r in rows), \
        sum(r["ai_disagree"]["kept_same_before"]["correct"] for r in rows)
    ai_dis = {"rule": DATA_RULE,
              "preregistered_commit": DATA_RULE_PREREGISTERED_COMMIT,
              "preregistered_rules": "bench/realdata/match-rules.md, Part 4",
              "before_engine": BEFORE_ENGINE_COMMIT,
              "proposals": _sum("proposals"), "ra1_equal": _sum("ra1_equal"), "other": _sum("other"),
              "ai_only": _sum("ai_only"),
              "ai_only_confirmed_before": _sum("ai_only_confirmed_before"),
              "ai_only_confirmed": _sum("ai_only_confirmed"),
              "ra1_equal_downgraded_before": _sum("ra1_equal_downgraded_before"),
              "ra1_equal_downgraded": _sum("ra1_equal_downgraded"),
              "other_downgraded_before": _sum("other_downgraded_before"),
              "other_downgraded": _sum("other_downgraded"),
              "status_before": _merge("status_before"), "status": _merge("status"),
              "ai_cases_suggest": _merge("suggest"),
              "match_before": _sum("match_before"), "match_correct_before": _sum("match_correct_before"),
              "same_matches_as_before": all(r["ai_disagree"]["same_matches_as_before"] for r in rows),
              "rows_changed_otherwise": _sum("rows_changed_otherwise"),
              "kept_same_before": {"selected": kb_sel, "correct": kb_ok, "reference": ref,
                                   "precision": round(kb_ok / kb_sel, 3) if kb_sel else None,
                                   "recall": round(kb_ok / ref, 3) if ref else None},
              "kept_same": {"precision": round(p, 3), "recall": round(rc, 3)},
              "adopted": {"a_same_matches": all(r["ai_disagree"]["same_matches_as_before"] for r in rows),
                          "b_ai_only_confirmed_zero": _sum("ai_only_confirmed") == 0},
              "note": "AI 'same' proposals whose two classes hold different things in the cases (every case of "
                      "bench/realdata is AI-typed); downgraded: status difference or discarded. ai_only: the "
                      "report's ai_cases_only (no refutation without AI-typed cases); before: the 2047e97 engine "
                      "built from git and run on the same workspaces. Precision and recall of 'same' kept are "
                      "reported, not used to adopt (match-rules.md, Part 4)"}
    if not (ai_dis["adopted"]["a_same_matches"] and ai_dis["adopted"]["b_ai_only_confirmed_zero"]):
        log(f"realdata: rule S broke an adoption condition: {ai_dis['adopted']}")
    qm, qc = sum(r["questions_moved"] for r in rows), sum(r["questions_correct"] for r in rows)
    mqm, mqc = sum(r["match_questions_moved"] for r in rows), sum(r["match_questions_correct"] for r in rows)
    out = {"independent_of_reference": True,
           "data": {"things": len(ents),
                    "sources": "ESWC 2023 (Hersonissos, 28 May - 1 June 2023): papers, authors, editors and volumes from "
                               "DBLP (CC0 1.0); organising committee, tracks, sessions, chairs, keynotes, workshops, "
                               "tutorials, social events and awards from the conference pages "
                               "(facts only; bench/realdata/SOURCES)",
                    "typed_by": f"{meta['model']} ({meta['date']}), one ontology at a time: {meta['seen_by_the_model']}",
                    "not_used": "OAEI OA4QA ABoxes: each DBLP role is typed with one class per ontology in equal numbers "
                                "across the 7 ontologies by the track's organisers, and no license is stated (SOURCES)",
                    "per_ontology": {r["ontology"]: {"things_typed": r["things_typed"], "cases": r["cases"]}
                                     for r in meta["ontologies"]}},
           "proposals": "bench/oaei/proposals/*.json, the same stored AI proposals as oaei.json",
           "pairs": len(PAIRS), "pairs_with_match": sum(1 for r in rows if r["match"]),
           "match": n_match, "match_correct": n_ok,
           "match_precision": round(n_ok / n_match, 3) if n_match else None,
           "match_scored_against": "OAEI Conference ra1 '=' correspondences (classes and properties)",
           "wrong_matches": wrong,
           "wrong_matches_same_name": sum(w["same_name"] for w in wrong),
           "match_rule": CHOSEN_RULE,
           "preregistered_commit": PREREGISTERED_COMMIT,
           "preregistered_commits": PREREGISTERED_COMMITS,
           "cases_by": f"ai:{meta['model']}",
           "preregistered_rules": "bench/realdata/match-rules.md",
           "rules_tried": rules_tried,
           "by_origin": by_origin,
           "indistinguishable": sum(r["indistinguishable"] for r in rows),
           "cases_not_independent": sum(r["cases_not_independent"] for r in rows),
           "independence_failed": {k: sum(r["independence_failed"][k] for r in rows)
                                   for k in ("no_other_ground", "rival", "no_neighbour_refuted")},
           "kept_same": {"selected": sel, "correct": tp, "reference": ref, "precision": round(p, 3),
                         "recall": round(rc, 3), "f1": round(2 * p * rc / (p + rc), 3) if p + rc else 0.0,
                         "scored_against": "ra1 '=' correspondences between classes, as in oaei.json"},
           "power_zero": sum(r["power_zero"] for r in rows), "no_cases": sum(r["no_cases"] for r in rows),
           "status": {k: sum(r["status"].get(k, 0) for r in rows) for k in sorted({k for r in rows for k in r["status"]})},
           "data_disagrees": dict(dis, match=dis["status"].get("match", 0),
                                  note="AI 'same' proposals whose two classes hold different things in the two typings: "
                                       "none may be a match. Classes that share things keep the relation the data "
                                       "gives (narrower, broader, overlaps); classes that share none are refuted, and "
                                       "a confident proposal with no rival stays as residual "
                                       "(data_and_definition_disagree). A downgrade that rests on AI-typed cases "
                                       "alone is reported as an unconfirmed 'same' (ai_cases_disagree, rule S, "
                                       "ai_disagree)"),
           "ai_disagree": ai_dis,
           "cross_questions": {"moved": qm, "correct": qc, "match_moved": mqm, "match_correct": mqc,
                               "all_match_answers_correct": mqm == mqc,
                               "wrong": [dict(x, pair=r["pair"]) for r in rows for x in r["wrong_answers"]],
                               "answer_key": "the cases of a class and of every class HermiT places below it, in each "
                                             "ontology alone (as in crossq.json)"},
           "seconds": round(time.time() - t0, 1),
           "rows": rows}
    write("realdata.json", out)
    log(f"realdata: {n_match} match, {n_ok} in ra1, {out['pairs_with_match']} pairs with a match, {out['seconds']} s")
    return out


# ---------------------------------------------------------------- public ontologies never used before (criterion 26)
# (name, file): files in bench/wild/ are committed; the others are downloaded by
# bench/fetch.sh into bench/data/wild/ (no redistribution license stated)
WILD = [("bfo", "bfo.owl"), ("bibo", "bibo.owl"), ("dcat", "dcat.ttl"), ("doap", "doap.rdf"), ("food", "food.rdf"),
        ("geo", "geo.rdf"), ("goodrelations", "goodrelations.owl"), ("iao", "iao.owl"), ("org", "org.ttl"),
        ("pato", "pato.owl"), ("pizza", "pizza.owl"), ("prov", "prov.ttl"), ("ro", "ro.owl"), ("shacl", "shacl.ttl"),
        ("sioc", "sioc.rdf"), ("skos", "skos.rdf"), ("sosa", "sosa.ttl"), ("ssn", "ssn.ttl"), ("time", "time.ttl"),
        ("vcard", "vcard.ttl"), ("wine", "wine.rdf")]
OWL_NOTHING, OWL_THING = "http://www.w3.org/2002/07/owl#Nothing", "http://www.w3.org/2002/07/owl#Thing"
XSD = "http://www.w3.org/2001/XMLSchema#"
# the datatypes of the OWL 2 datatype map; HermiT rejects the other xsd types
OWL2_XSD = {"decimal", "integer", "nonNegativeInteger", "nonPositiveInteger", "positiveInteger", "negativeInteger",
            "long", "int", "short", "byte", "unsignedLong", "unsignedInt", "unsignedShort", "unsignedByte",
            "double", "float", "string", "normalizedString", "token", "language", "Name", "NCName", "NMTOKEN",
            "boolean", "hexBinary", "base64Binary", "anyURI", "dateTime", "dateTimeStamp",
            # the constraining facets of OWL 2 datatype restrictions
            "minInclusive", "maxInclusive", "minExclusive", "maxExclusive", "length", "minLength", "maxLength",
            "pattern"}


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
    datatypes outside the OWL 2 datatype map read as rdfs:Literal (facet names
    stay, so a datatype restriction keeps its facets)."""
    def fix(m):
        return m.group(0) if m.group(1) in OWL2_XSD else "<http://www.w3.org/2000/01/rdf-schema#Literal>"
    with open(dst, "w") as out:
        for line in open(nt):
            if "<http://www.w3.org/2002/07/owl#imports>" in line:
                continue
            out.write(re.sub(r"<http://www\.w3\.org/2001/XMLSchema#([A-Za-z]+)>", fix, line))


def hermit_hierarchy(nt):
    """HermiT's classification via the persistent JVM batch pool: subclass pairs
    and equivalence groups (with owl:Nothing for unsatisfiable classes)."""
    d = HERMIT_POOL.classify(nt)
    return {tuple(p) for p in d["sub"]}, d["eq"]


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


def sha256_file(path):
    import hashlib
    h = hashlib.sha256()
    with open(path, "rb") as fh:
        for block in iter(lambda: fh.read(1 << 20), b""):
            h.update(block)
    return h.hexdigest()


# bump when reasoner_input() changes what HermiT reads, so cached results are redone
HERMIT_INPUT_VERSION = 2


def hermit_cached(key_file, make_input, timeout=None):
    """HermiT's classification (sub pairs, equivalence groups, seconds), cached in
    bench/data/hermit-cache/ under the SHA-256 of `key_file` and of
    bench/HermitBatch.java, so a rerun on the same file does not classify again.
    `make_input()` returns the N-Triples HermiT reads; it runs only on a miss.
    With `timeout`, HermiT runs in its own JVM and is stopped after that many
    seconds; the cache then records `timeout: true`."""
    key = (sha256_file(key_file)[:24] + "-" + sha256_file(os.path.join(ROOT, "bench/HermitBatch.java"))[:8] +
           f"-v{HERMIT_INPUT_VERSION}")
    path = os.path.join(DATA, "hermit-cache", key + ".json")
    if os.path.exists(path):
        return json.load(open(path))
    hin = make_input()
    if timeout is None:
        d, secs = HERMIT_POOL.classify_timed(hin)
        out = {"sub": d["sub"], "eq": d["eq"], "seconds": round(secs, 1), "timeout": False}
    else:
        w = _HermitWorker(HERMIT_POOL._ensure_compiled())
        box = {}

        def go():
            try:
                box["d"] = w.request(f"CLASSIFY\t{hin}")
            except Exception as e:
                box["error"] = str(e)
        t = time.perf_counter()
        th = threading.Thread(target=go, daemon=True)
        th.start()
        th.join(timeout)
        secs = time.perf_counter() - t
        if th.is_alive() or "d" not in box:
            w.proc.kill()
            out = {"sub": [], "eq": [], "seconds": round(secs, 1), "timeout": True, "error": box.get("error", "")}
        else:
            w.close()
            d = box["d"]
            out = {"sub": d["sub"], "eq": d["eq"], "seconds": round(secs, 1), "timeout": False}
    os.makedirs(os.path.dirname(path), exist_ok=True)
    tmp = f"{path}.{os.getpid()}.tmp"
    json.dump(out, open(tmp, "w"))
    os.replace(tmp, path)
    return out


def compare_hierarchy(facts, sub, eq):
    """Our subclass pairs (`bench-tool classes` of one ontology) against HermiT's
    closure, between named classes of that ontology."""
    classes = {c for c in facts["classes"] if c.startswith("http")}
    ours_unsat = set(facts["unsat"])
    ours = {(a, b) for a, b in facts["sub"] if a in classes and b in classes and a not in ours_unsat}
    h_unsat = set()
    for g in eq:
        if OWL_NOTHING in g:
            h_unsat |= {x for x in g if x != OWL_NOTHING}
    hs = {(a, b) for a, b in closure(sub, eq, classes)
          if a in classes and b in classes and b not in (OWL_THING, OWL_NOTHING) and a not in h_unsat}
    ours_cmp = {(a, b) for a, b in ours if a not in h_unsat}
    return {"classes": classes, "ours_unsat": ours_unsat, "h_unsat": h_unsat & classes, "ours": ours_cmp,
            "reasoner": hs, "wrong": sorted(ours_cmp - hs), "missed": sorted(hs - ours_cmp)}


# HermiT's subclass pairs this tool missed before it read value restrictions and
# intersection definitions (measured at commit 029181f, 2026-12-12)
MISSED_BEFORE = {"pizza": 155, "food": 70, "wine": 240}


def same_graph(g1, g2):
    """Whether two rdflib graphs are isomorphic. Blank nodes get colours by
    refinement over their triples (an isomorphism keeps colours); blank nodes of
    one colour are then paired in label order and the pairing is checked triple
    by triple. A checked pairing proves isomorphism; different colour counts
    disprove it; otherwise rdflib's exact (and, on large ontologies, much
    slower) test decides."""
    import hashlib
    import rdflib
    from rdflib.compare import isomorphic
    if len(g1) != len(g2):
        return False

    def ground(g):
        return {t for t in g if not isinstance(t[0], rdflib.BNode) and not isinstance(t[2], rdflib.BNode)}
    if ground(g1) != ground(g2):
        return False

    def colours(g):
        bn = {t for tr in g for t in (tr[0], tr[2]) if isinstance(t, rdflib.BNode)}
        inc = {b: [] for b in bn}
        for a, p, c in g:
            if a in inc:
                inc[a].append((0, p, c))
            if c in inc:
                inc[c].append((1, p, a))
        col = {b: "" for b in bn}
        n = 1
        while True:
            col = {b: hashlib.sha256(repr((col[b], sorted(
                       (d, str(p), "b" + col[o] if o in col else "t" + o.n3()) for d, p, o in inc[b]))).encode()
                   ).hexdigest()[:24] for b in bn}
            k = len(set(col.values()))
            if k == n:
                return col
            n = k

    c1, c2 = colours(g1), colours(g2)
    groups1, groups2 = {}, {}
    for b, k in c1.items():
        groups1.setdefault(k, []).append(b)
    for b, k in c2.items():
        groups2.setdefault(k, []).append(b)
    if {k: len(v) for k, v in groups1.items()} != {k: len(v) for k, v in groups2.items()}:
        return False
    m = {}
    for k, v in groups1.items():
        for x, y in zip(sorted(v), sorted(groups2[k])):
            m[x] = y
    mapped = {(m.get(a, a), p, m.get(c, c)) for a, p, c in g1}
    if mapped == set(g2):
        return True
    return isomorphic(g1, g2)


def wild():
    import rdflib
    d = os.path.join(WORK, "wild")
    if os.path.exists(d):
        shutil.rmtree(d)
    os.makedirs(d)

    def one(item):
        name, f = item
        src = wild_source(f)
        conv = os.path.join(d, name + ".nt")
        to_ntriples(src, conv)
        direct_ws = os.path.join(d, f"direct-{name}")
        conv_ws = os.path.join(d, f"converted-{name}")
        for ws, path in ((direct_ws, src), (conv_ws, conv)):
            os.makedirs(os.path.join(ws, "ontologies", name))
            shutil.copy(path, os.path.join(ws, "ontologies", name, os.path.basename(path)))
        hin = os.path.join(d, name + ".hermit.nt")
        reasoner_input(conv, hin)

        def run_check_timed(ws):
            return check_timed(ws)

        def run_hermit_timed():
            d = hermit_cached(hin, lambda: hin)
            return {tuple(p) for p in d["sub"]}, d["eq"], d["seconds"]

        with ThreadPoolExecutor(max_workers=5) as sub_ex:
            f_direct = sub_ex.submit(run_check_timed, direct_ws)
            f_conv = sub_ex.submit(run_check_timed, conv_ws)
            f_triples = sub_ex.submit(run_bt, "triples", src)
            f_classes = sub_ex.submit(run_bt, "classes", direct_ws)
            f_hermit = sub_ex.submit(run_hermit_timed)
            rep_direct, direct_secs = f_direct.result()
            rep_conv, _ = f_conv.result()
            mine = f_triples.result()
            facts = json.loads(f_classes.result())[0]
            sub, eq, hsecs = f_hermit.result()

        counts = {}
        for kind, rep in (("direct", rep_direct), ("converted", rep_conv)):
            o = rep["ontologies"][0]
            counts[kind] = {k: o[k] for k in ("terms", "external_terms", "rules", "unread_count", "declarations")}
            counts[kind]["unread_files"] = len(o["unread_files"])
        # the triples meta-ontology reads from the original, against rdflib's
        g1 = rdflib.Graph().parse(data=mine, format="nt")
        g2 = rdflib.Graph().parse(conv, format="nt")
        iso = same_graph(g1, g2)
        # HermiT on rdflib's conversion; ours from the original as read by check
        cmp = compare_hierarchy(facts, sub, eq)
        classes, ours_unsat, h_unsat, ours_cmp, hs = (cmp[k] for k in ("classes", "ours_unsat", "h_unsat", "ours", "reasoner"))
        wrong, missed = cmp["wrong"], cmp["missed"]
        same = counts["direct"] == counts["converted"] and counts["direct"]["unread_files"] == 0
        row = {"ontology": name, "file": f, "committed": os.path.dirname(src).endswith("bench/wild"),
               "triples": len(g2), "direct": counts["direct"], "converted": counts["converted"],
               "direct_equals_converted": same, "triples_isomorphic": iso,
               "check_seconds": round(direct_secs, 2), "reasoner_seconds": round(hsecs, 1),
               "classes": len(classes), "ours_sub": len(ours_cmp), "reasoner_sub": len(hs),
               "ours_not_reasoner": len(wrong), "reasoner_not_ours": len(missed),
               "ours_unsat": sorted(ours_unsat), "reasoner_unsat": sorted(h_unsat),
               "wrong_examples": wrong[:5], "missed_examples": missed[:5]}
        log(f"wild {name}: same {same}, isomorphic {iso}, sub ours {len(ours_cmp)} / HermiT {len(hs)}, "
            f"ours not HermiT {len(wrong)}, HermiT not ours {len(missed)}")
        return row

    # Schedule largest wild ontologies (pizza, wine, food) first to minimize tail time.
    def wild_priority(item):
        name = item[0]
        return (0 if name in ("pato", "iao", "ro", "pizza", "wine", "food") else 1, name)

    rows = _map_ordered(one, WILD, priority_fn=wild_priority)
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
           "check_seconds_note": "seconds `meta-ontology check` ran on the published file, timed once a worker slot was free (time spent waiting for a slot is not counted)",
           "external_terms_by_ontology": {r["ontology"]: r["direct"]["external_terms"] for r in rows},
           "compared_with": "HermiT (owlready2 0.47) on rdflib 7.6.0's N-Triples of each file, without owl:imports and with xsd datatypes outside the OWL 2 datatype map read as rdfs:Literal; subclass pairs between named classes of one ontology, that ontology alone",
           "direct_note": "direct: meta-ontology check on the published Turtle or RDF/XML file; converted: on rdflib's N-Triples of it; compared: terms, external terms, rules, unread rules, declarations",
           "rows": rows}
    write("wild.json", out)
    return out


# ---------------------------------------------------------------- one large ontology alone (MOL-85)
SCALE = [("cl", "cl-base.owl")]
SCALE_REASONER_TIMEOUT = 600


def check_rss(ws, keep=("[meta-ontology] synonym candidates: ",)):
    """`meta-ontology check --no-kernel` on a workspace: the report, the seconds
    it ran and its peak resident memory in MB."""
    out = ws + "-out"
    if os.path.exists(out):
        shutil.rmtree(out)
    args = [MO, "check", ws, "--out", out, "--lang", "en", "--no-kernel"]
    # stderr goes to a file, not a pipe: wait4 does not read, so a log longer than
    # the pipe buffer (16 KB on a Mac under memory pressure) would block the check
    with PROC_SEM, tempfile.TemporaryFile() as ef:
        t = time.perf_counter()
        p = subprocess.Popen(args, stdout=subprocess.DEVNULL, stderr=ef)
        _, status, ru = os.wait4(p.pid, 0)
        secs = time.perf_counter() - t
        ef.seek(0)
        err = ef.read().decode(errors="replace")
    code = os.waitstatus_to_exitcode(status)
    if code not in (0, 1):
        raise RuntimeError(err[-2000:])
    rss = ru.ru_maxrss / (1 << 20) if sys.platform == "darwin" else ru.ru_maxrss / 1024
    steps = [l for l in err.splitlines() if l.startswith("[meta-ontology] time: ")]
    notes = [l for l in err.splitlines() if l.startswith(keep)]
    return json.load(open(os.path.join(out, "report.json"))), secs, rss, steps, notes


def scale():
    """CL (5,701 terms) checked alone: time, peak memory and its hierarchy against
    HermiT; and `bench-tool classes` on CL and the wild ontologies against the
    output recorded before the speed work (bench/scale-baseline.json)."""
    d = os.path.join(WORK, "scale")
    if os.path.exists(d):
        shutil.rmtree(d)
    os.makedirs(d)
    base = json.load(open(os.path.join(ROOT, "bench/scale-baseline.json")))
    sources = {name: os.path.join(DATA, "scale", f) for name, f in SCALE}
    sources.update({name: wild_source(f) for name, f in WILD})

    def ws_of(name):
        ws = os.path.join(d, name)
        os.makedirs(os.path.join(ws, "ontologies", name))
        shutil.copy(sources[name], os.path.join(ws, "ontologies", name, os.path.basename(sources[name])))
        return ws

    wss = {name: ws_of(name) for name in sources}

    def classes_of_ws(name):
        raw = run_bt("classes", wss[name])
        import hashlib
        return name, raw, hashlib.sha256(raw.encode()).hexdigest()

    def reasoner_of(name, src):
        def make():
            nt = os.path.join(d, name + ".nt")
            to_ntriples(src, nt)
            hin = os.path.join(d, name + ".hermit.nt")
            reasoner_input(nt, hin)
            return hin
        return hermit_cached(src, make, timeout=SCALE_REASONER_TIMEOUT)

    rows, compared = [], []
    with ThreadPoolExecutor(max_workers=4) as ex:
        f_check = {name: ex.submit(check_rss, wss[name]) for name, _ in SCALE}
        f_hermit = {name: ex.submit(reasoner_of, name, sources[name]) for name, _ in SCALE}
        outs = {}
        for name in sorted(sources, key=lambda n: (n not in dict(SCALE), n)):
            n, raw, digest = classes_of_ws(name)
            outs[n] = raw
            b = base["ontologies"].get(n)
            compared.append({"ontology": n, "identical": b is not None and b["sha256"] == digest,
                             "sha256": digest, "baseline_sha256": (b or {}).get("sha256")})
        for name, f in SCALE:
            rep, secs, rss, steps, _ = f_check[name].result()
            h = f_hermit[name].result()
            o = rep["ontologies"][0]
            facts = json.loads(outs[name])[0]
            row = {"ontology": name, "file": f, "terms": o["terms"], "rules": o["rules"],
                   "unread": o["unread_count"], "check_seconds": round(secs, 1), "peak_rss_mb": round(rss, 1),
                   "step_times": steps, "reasoner_timeout": h["timeout"], "reasoner_seconds": h["seconds"]}
            if h["timeout"]:
                row.update({"classes": len({c for c in facts["classes"] if c.startswith("http")}),
                            "ours_sub": None, "reasoner_sub": None, "ours_not_reasoner": None,
                            "reasoner_not_ours": None})
            else:
                c = compare_hierarchy(facts, {tuple(p) for p in h["sub"]}, h["eq"])
                row.update({"classes": len(c["classes"]), "ours_sub": len(c["ours"]), "reasoner_sub": len(c["reasoner"]),
                            "ours_not_reasoner": len(c["wrong"]), "reasoner_not_ours": len(c["missed"]),
                            "ours_unsat": sorted(c["ours_unsat"]), "reasoner_unsat": sorted(c["h_unsat"]),
                            "wrong_examples": c["wrong"][:5], "missed_examples": c["missed"][:5]})
            log(f"scale {name}: {row['check_seconds']} s, {row['peak_rss_mb']} MB, sub ours {row['ours_sub']} / "
                f"HermiT {row['reasoner_sub']}, timeout {row['reasoner_timeout']}")
            rows.append(row)
    identical = all(c["identical"] for c in compared) and len(compared) == len(base["ontologies"])
    out = {"rows": rows, "results_identical_before_after": identical,
           # the same fact under the name MOL-120 checks (new readers left the engine's output unchanged)
           "engine_output_identical": identical, "compared_ontologies": len(compared),
           "baseline_commit": base["commit"],
           "compared": sorted(compared, key=lambda c: c["ontology"]),
           "check_note": "`meta-ontology check --no-kernel` on the ontology alone, no mappings; peak_rss_mb is the process's maximum resident set size",
           "compared_note": "SHA-256 of `bench-tool classes` (classes, empty classes, subclass pairs) on each ontology alone, now and on the engine before the MOL-85 speed work (bench/scale-baseline.json)",
           "reasoner_note": f"HermiT (owlready2 0.47) on rdflib's N-Triples of the file, stopped after {SCALE_REASONER_TIMEOUT} s; cached in bench/data/hermit-cache by file hash"}
    write("scale.json", out)
    return out


# ---------------------------------------------------------------- OAEI Anatomy: numbered IRIs joined by labels (MOL-89)
ANATOMY = {"mouse": "http://mouse.owl#", "human": "http://human.owl#"}
# same-name candidates the engine made on mouse and human at commit 1209504,
# before it read labels: their class IRIs are numbers (MA_..., NCI_...)
ANATOMY_NAME_CANDIDATES_BEFORE = 0
ANATOMY_BEFORE_COMMIT = "1209504"
RDFS_LABEL = "http://www.w3.org/2000/01/rdf-schema#label"
# related synonyms: a literal, or a node whose rdfs:label is the text
ANATOMY_SYNONYMS = ["http://www.geneontology.org/formats/oboInOwl#hasRelatedSynonym",
                    "http://www.w3.org/2004/02/skos/core#altLabel"]


def label_key(text):
    return " ".join(str(text).replace("_", " ").lower().split())


def anatomy_bound(ws, good):
    """Strict safety bound for Anatomy: `bench-tool conflicts` on the correct
    candidates, its pairs shared among processes (threads would share the
    workspace's objects and slow every check). Returns (largest conflict-free
    set, candidates rejected alone)."""
    os.makedirs(os.path.join(ws, "mappings"), exist_ok=True)
    json.dump({"mappings": [{"from": f"mouse:{a}", "to": f"human:{b}", "relation": "same", "confidence": 1.0, "by": "ai"}
                            for a, b in good]}, open(os.path.join(ws, "mappings/m.json"), "w"))
    parts = max(1, min(16, os.cpu_count() or 1))
    procs = [subprocess.Popen([BT, "conflicts", ws, str(k), str(parts)], stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
                              text=True) for k in range(parts)]
    pairs, single, n = set(), set(), 0
    for p in procs:
        out, _ = p.communicate()
        if p.returncode != 0:
            raise RuntimeError(f"bench-tool conflicts exited {p.returncode}")
        g = json.loads(out)
        n = len(g["nodes"])
        single |= set(g["single"])
        pairs |= {tuple(e) for e in g["pairs"]}
    nodes = [i for i in range(n) if i not in single]
    return max_independent(nodes, sorted(pairs)), len(single), len(pairs)


def anatomy_reference():
    """The expert reference alignment of the Anatomy track, as (mouse, human)
    local names. Used for scoring only: no check ever reads it."""
    text = open(os.path.join(DATA, "anatomy/reference.rdf")).read()
    cells = re.findall(r"<entity1 rdf:resource=[\"']([^\"']+)[\"']\s*/>\s*<entity2 rdf:resource=[\"']([^\"']+)[\"']\s*/>.*?<relation>([^<]+)</relation>", text, re.S)
    return {(local(a).lower(), local(b).lower()) for a, b, r in cells if r.strip() == "="}


def anatomy_prf(sel, ref):
    tp, p, r, f = prf(sel, ref)
    return {"selected": len(sel), "correct": tp, "precision": round(p, 3), "recall": round(r, 3), "f1": round(f, 3)}


def anatomy():
    """OAEI Anatomy (mouse, human): classes named by numbers, joined only through
    their labels. The 'same' mappings meta-ontology keeps, against the expert
    reference; an exact label baseline computed here; time and peak memory of the
    whole check; and the merge with the kept mappings classified by HermiT."""
    import rdflib
    d = os.path.join(WORK, "anatomy")
    if os.path.exists(d):
        shutil.rmtree(d)
    os.makedirs(d)
    ref = anatomy_reference()
    ws = os.path.join(d, "ws")
    for o in ANATOMY:
        os.makedirs(os.path.join(ws, "ontologies", o))
        shutil.copy(os.path.join(DATA, "anatomy", o + ".owl"), os.path.join(ws, "ontologies", o, o + ".owl"))
    # rdflib's N-Triples of each ontology: HermiT's input and the baseline's labels
    nts, graphs = {}, {}

    def convert(o):
        nt = os.path.join(d, o + ".nt")
        g = to_ntriples(os.path.join(DATA, "anatomy", o + ".owl"), nt)
        hin = os.path.join(d, o + ".hermit.nt")
        reasoner_input(nt, hin)
        return o, hin, g

    with ThreadPoolExecutor(max_workers=3) as ex:
        f_check = ex.submit(check_rss, ws)
        for o, hin, g in ex.map(convert, list(ANATOMY)):
            nts[o], graphs[o] = hin, g
        f_alone = {o: ex.submit(hermit_cached, nts[o], lambda o=o: nts[o]) for o in ANATOMY}
        rep, secs, rss, steps, notes = f_check.result()
        alone = {o: f.result() for o, f in f_alone.items()}
    classes = {}
    labels, synonyms, disjoint = {}, {}, {}
    for o, ns in ANATOMY.items():
        g = graphs[o]
        cs = {str(s) for s in g.subjects(rdflib.RDF.type, rdflib.OWL.Class)
              if isinstance(s, rdflib.URIRef) and str(s).startswith(ns)}
        classes[o] = cs
        labels[o] = {}
        synonyms[o] = {}
        for c in cs:
            for l in g.objects(rdflib.URIRef(c), rdflib.URIRef(RDFS_LABEL)):
                labels[o].setdefault(label_key(l), set()).add(local(c).lower())
            for sp in ANATOMY_SYNONYMS:
                for v in g.objects(rdflib.URIRef(c), rdflib.URIRef(sp)):
                    texts = [v] if isinstance(v, rdflib.Literal) else list(g.objects(v, rdflib.URIRef(RDFS_LABEL)))
                    for t in texts:
                        synonyms[o].setdefault(label_key(t), set()).add(local(c).lower())
        disjoint[o] = sum(1 for _ in g.triples((None, rdflib.OWL.disjointWith, None)))
    # the meta-ontology result: 'same' kept, and 'same' weakened because it added a rule
    same, weak, kept, name_cands, syn, good = set(), set(), set(), 0, [], set()
    zero = {"power_zero": 0, "no_cases": 0, "other": 0}
    for m in rep["mappings"]:
        a, b = m["source"], m["target"]
        if not a.startswith("mouse:"):
            a, b = b, a
        a, b = a.split(":", 1)[1], b.split(":", 1)[1]
        pair = (a.lower(), b.lower())
        if pair in ref:
            good.add((a, b))
        if set(m["evidence"]["from"]) & {"name", "label"}:
            name_cands += 1
        if "synonym" in m["evidence"]["from"]:
            syn.append((pair, m["relation"]))
        if m["relation"] == "same":
            same.add(pair)
            kept.add((a, b))
            if m["status"] != "match":
                zero[m["reason"] if m["reason"] in zero else "other"] += 1
        elif m["proposed_relation"] == "same" and m["reason"] == "weakened_new_rule":
            weak.add(pair)
    trusted = sum(1 for m in rep["mappings"] if m["trusted"])
    syn_log = {}
    for line in notes:
        nums = [int(x) for x in re.findall(r"\d+", line)]
        if len(nums) == 4:
            syn_log = {"keys_shared_within_one_ontology": nums[1], "pairs_left_to_a_name": nums[2],
                       "pairs_not_one_to_one": nums[3]}
    # strict safety bound: the correct candidates that can stay 'same' together
    for o in ANATOMY:
        os.makedirs(os.path.join(d, "bound-ws", "ontologies", o))
        shutil.copy(os.path.join(DATA, "anatomy", o + ".owl"), os.path.join(d, "bound-ws", "ontologies", o, o + ".owl"))
    bound, bound_single, bound_pairs = anatomy_bound(os.path.join(d, "bound-ws"), sorted(good)) if good else (0, 0, 0)
    # baseline: every mouse/human class pair with the same rdfs:label (case,
    # underscores and spaces aside), as OAEI's StringEquiv baseline does
    base = set()
    for key, ms in labels["mouse"].items():
        for h in labels["human"].get(key, ()):
            for m_ in ms:
                base.add((m_, h))
    # the same with related synonyms, labels first: a key (label or synonym) one
    # ontology gives two classes joins nobody; a synonym pair is left out when
    # either class is already in a label pair
    in_label = {("mouse", m_) for m_, _ in base} | {("human", h) for _, h in base}
    keys = {o: {} for o in ANATOMY}
    for o in ANATOMY:
        for src in (labels[o], synonyms[o]):
            for key, cs in src.items():
                keys[o].setdefault(key, set()).update(cs)
    base_syn = set(base)
    for key, ms in keys["mouse"].items():
        hs = keys["human"].get(key, set())
        if len(ms) != 1 or len(hs) != 1:
            continue
        m_, h = next(iter(ms)), next(iter(hs))
        if ("mouse", m_) not in in_label and ("human", h) not in in_label:
            base_syn.add((m_, h))
    s = rep["summary"]["residual"]
    # HermiT on mouse + human + the kept 'same' mappings
    merged = os.path.join(d, "merged.hermit.nt")
    with open(merged, "w") as out:
        # each file numbers its blank nodes from b0: keep the two sets apart
        for o in ANATOMY:
            out.write(re.sub(r"_:b(\w+)", lambda m, o=o: f"_:{o}{m.group(1)}", open(nts[o]).read()))
        for a, b in sorted(kept):
            out.write(f"<{ANATOMY['mouse']}{a}> <http://www.w3.org/2002/07/owl#equivalentClass> <{ANATOMY['human']}{b}> .\n")
    h = hermit_cached(merged, lambda: merged)
    # our merge with the same mappings: classes found empty and new subclass rules
    mws = os.path.join(d, "merge-ws")
    for o in ANATOMY:
        os.makedirs(os.path.join(mws, "ontologies", o))
        shutil.copy(os.path.join(DATA, "anatomy", o + ".owl"), os.path.join(mws, "ontologies", o, o + ".owl"))
    os.makedirs(os.path.join(mws, "decisions"))
    json.dump({"mappings": [{"from": f"mouse:{a}", "to": f"human:{b}", "relation": "same"} for a, b in sorted(kept)]},
              open(os.path.join(mws, "decisions/kept.json"), "w"))
    facts = json.loads(run_bt("merge", mws))
    ours_unsat = {u.lower() for u in facts["unsat_merged"]} - {u.lower() for u in facts["unsat_alone"]}

    def unsat_of(res):
        out = set()
        for g in res["eq"]:
            if OWL_NOTHING in g:
                out |= {x for x in g if x != OWL_NOTHING}
        return out
    h_unsat_all = unsat_of(h)
    alone_unsat = set().union(*(unsat_of(alone[o]) for o in ANATOMY))
    h_unsat = set()
    for o, ns in ANATOMY.items():
        h_unsat |= {f"{o}:{local(u)}".lower() for u in h_unsat_all - alone_unsat if u.startswith(ns)}
    # new subclass rules among one ontology's classes that HermiT derives from the merge
    new_sub = set()
    for o, ns in ANATOMY.items():
        cs = classes[o]
        before = {(a, b) for a, b in closure({tuple(p) for p in alone[o]["sub"]}, alone[o]["eq"], cs) if b in cs}
        after = {(a, b) for a, b in closure({tuple(p) for p in h["sub"]}, h["eq"], cs) if b in cs}
        new_sub |= {(a, b) for a, b in after - before if a not in h_unsat_all and a != b}
    ours_new = {(a.lower(), b.lower()) for a, b in facts["new_sub"]}
    base_dg = speed_baseline()
    digest = verdict_digest(rep)
    out = {"classes": {o: len(classes[o]) for o in ANATOMY},
           "reference": len(ref),
           "reference_note": "OAEI Anatomy reference alignment (mouse-human, '=' cells), read for scoring only: "
                             "no check reads it and nothing in the workspace was made from it",
           "name_candidates_before": ANATOMY_NAME_CANDIDATES_BEFORE,
           "name_candidates_before_commit": ANATOMY_BEFORE_COMMIT,
           "name_candidates": name_cands,
           "kept_same": anatomy_prf(same, ref),
           "same_or_weakened": anatomy_prf(same | weak, ref),
           "baseline_string_equiv": anatomy_prf(base, ref),
           "baseline_note": "every mouse/human class pair whose rdfs:label is the same, ignoring case, underscores "
                            "and runs of spaces, computed here from rdflib's reading of the files",
           "baseline_string_equiv_synonyms": anatomy_prf(base_syn, ref),
           "baseline_synonyms_note": "the label baseline plus pairs whose label or related synonym (oboInOwl:hasRelatedSynonym, "
                                     "skos:altLabel) keys are equal, labels first: a key one ontology gives two classes "
                                     "joins nobody, and a class already in a label pair gets no synonym pair",
           "synonym_candidates": {"count": len(syn), "correct": sum(1 for p, _ in syn if p in ref),
                                  "kept_same": sum(1 for _, r in syn if r == "same"),
                                  "kept_same_correct": sum(1 for p, r in syn if r == "same" and p in ref), **syn_log,
                                  "note": "candidates `from` synonym: a related synonym of one class equals a name, label "
                                          "or synonym of the other, neither class has a name or label candidate, the key "
                                          "is not shared inside one ontology and the pair is one to one; confidence 0.5, "
                                          "below the 0.6 of labels. Related synonyms are never names"},
           "strict_safety_bound": {"correct_candidates": len(good), "rejected_alone": bound_single,
                                   "conflicting_pairs": bound_pairs, "correct_can_stay_same": bound,
                                   "reference": len(ref), "recall_max": round(bound / len(ref), 3),
                                   "f1_max": round(2 * bound / (len(ref) + bound), 3) if bound else 0.0,
                                   "method": "bench-tool conflicts on the candidates the check made that the reference "
                                             "holds: each alone and every two together under strict safety (no new "
                                             "subclass or disjointness rule in one ontology, no emptied class); the "
                                             "largest conflict-free set, at precision 1. Conflicts of three or more are "
                                             "not counted, so this bounds every choice among these candidates from above"},
           "match_zero_cause": {"kept_same_not_matched": zero, "trusted_mappings": trusted,
                                "disjoint_with": disjoint,
                                "note": "a kept 'same' is a match only when its checks catch a wrong substitute. Without "
                                        "trusted mappings they are tried against the ontologies' own rules alone, and "
                                        "with few disjointness axioms (owl:disjointWith counted by rdflib) almost no "
                                        "substitute is caught: power_zero. The rule stays (PRD: no match in a test "
                                        "folder without trusted mappings)"},
           "residual": s["count"], "candidates": s["of"],
           "residual_rate": round(s["count"] / s["of"], 3) if s["of"] else 0.0,
           "status": rep["summary"]["status"],
           "new_rules_after_selection": rep["summary"]["new_rules_after_selection"],
           "check_seconds": round(secs, 1), "peak_rss_mb": round(rss, 1), "step_times": steps,
           "check_note": "`meta-ontology check --no-kernel` on mouse.owl and human.owl as published, no mappings given; "
                         "seconds timed once a worker slot was free; peak_rss_mb is the process's maximum resident set size",
           "same_verdicts_as_speed_baseline": digest == base_dg["anatomy"],
           "speed_baseline_note": "verdicts equal the Anatomy digest in bench/speed-baseline.json, renewed on purpose in "
                                  "MOL-99 when related synonyms began to add candidates",
           "hermit": {"ours_unsat_not_reasoner": len(ours_unsat - h_unsat),
                      "reasoner_unsat_not_ours": len(h_unsat - ours_unsat),
                      "ours_unsat": len(ours_unsat), "reasoner_unsat": len(h_unsat),
                      "new_subclass_rules_from_kept": len(new_sub),
                      "ours_new_subclass_rules_from_kept": len(ours_new),
                      "examples": sorted(f"{local(a)} < {local(b)}" for a, b in new_sub)[:5],
                      "reasoner_seconds": h["seconds"],
                      "note": "HermiT (owlready2 0.47) on rdflib's N-Triples of mouse and human plus one owl:equivalentClass "
                              "per kept 'same' mapping; classes empty in the merge but not alone, and subclass pairs "
                              "between named classes of one ontology that hold in the merge but not in that ontology "
                              "alone (strict safety: 0). Cached in bench/data/hermit-cache by file hash"}}
    log(f"anatomy: {len(same)} kept same, precision {out['kept_same']['precision']}, recall {out['kept_same']['recall']}; "
        f"with weakened recall {out['same_or_weakened']['recall']}; {out['check_seconds']} s, {out['peak_rss_mb']} MB; "
        f"HermiT new subclass rules {len(new_sub)}")
    write("anatomy.json", out)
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
    ("property_chain", ["propertyChainAxiom", "propertyDisjointWith", "someValuesFrom", "someValRev"],
     OWL2DL_PREFIX + """
:Person a owl:Class .
:Grandparent a owl:Class ; rdfs:subClassOf :Person .
:hasChild a owl:ObjectProperty .
:hasParent a owl:ObjectProperty ; owl:propertyDisjointWith :hasChild .
:hasGrandchild a owl:ObjectProperty ; rdfs:domain :Grandparent ;
  owl:propertyChainAxiom ( :hasChild :hasChild ) .
:hasGreatGrandchild a owl:ObjectProperty ;
  owl:propertyChainAxiom ( :hasChild :hasChild :hasChild ) .
:Parent a owl:Class ;
  owl:equivalentClass [ a owl:Restriction ; owl:onProperty :hasChild ; owl:someValuesFrom :Person ] .
:GrandparentByDef a owl:Class ;
  owl:equivalentClass [ a owl:Restriction ; owl:onProperty :hasGrandchild ; owl:someValuesFrom owl:Thing ] .
:GreatGrandparent a owl:Class ;
  owl:equivalentClass [ a owl:Restriction ; owl:onProperty :hasGreatGrandchild ; owl:someValuesFrom owl:Thing ] .
:ParentOfParent a owl:Class ; rdfs:subClassOf :Person ,
  [ a owl:Restriction ; owl:onProperty :hasChild ; owl:someValuesFrom :Parent ] .
:ThreeGenerations a owl:Class ; rdfs:subClassOf
  [ a owl:Restriction ; owl:onProperty :hasChild ; owl:someValuesFrom :ParentOfParent ] .
:hasSonAndParent a owl:ObjectProperty ; rdfs:subPropertyOf :hasChild , :hasParent .
:SelfRelated a owl:Class ; rdfs:subClassOf
  [ a owl:Restriction ; owl:onProperty :hasSonAndParent ; owl:someValuesFrom :Person ] .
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

    def one(item):
        name, constructs, ttl = item
        ws = os.path.join(d, name)
        od = os.path.join(ws, "ontologies", name)
        os.makedirs(od)
        src = os.path.join(od, f"{name}.ttl")
        open(src, "w").write(ttl.strip() + "\n")
        conv = os.path.join(d, f"{name}.nt")
        to_ntriples(src, conv)
        facts = json.loads(run_bt("classes", ws))[0]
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
        # Run meta-ontology check (with kernel proof on combined_owl2dl and cases with unsatisfiable classes)
        run_kernel = bool(ours_unsat) or name == "combined_owl2dl"
        rep, secs = check_timed(ws, kernel=run_kernel)
        secs = round(secs, 2)
        k_items = sum(1 for it in rep["items"] if it.get("level") == "kernel proof")
        proof_file = os.path.join(ws + "-out", "proofs", "Proofs.lean")
        k_ok = (not run_kernel) or (k_items > 0 and os.path.exists(proof_file) and os.path.getsize(proof_file) > 0)
        row = {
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
        }
        log(f"owl2dl {name}: sub {len(ours_cmp)}/{len(hs)} (fp={len(wrong)}, unsat_agree={ours_unsat == h_unsat}, kernel={k_items})")
        return row, len(ours_cmp), len(hs), len(wrong), len(missed), (1 if (run_kernel and k_ok) else 0), (k_items if (run_kernel and k_ok) else 0)

    results = _map_ordered(one, OWL2DL_CASES)
    rows = [r[0] for r in results]
    tot_ours = sum(r[1] for r in results)
    tot_hermit = sum(r[2] for r in results)
    tot_fp = sum(r[3] for r in results)
    tot_fn = sum(r[4] for r in results)
    kernel_verified_cases = sum(r[5] for r in results)
    kernel_proved_items = sum(r[6] for r in results)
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
    Turtle, RDF/XML, OWL/XML, OWL 2 Functional, Manchester, SQL DDL, JSON Schema,
    SHACL shapes, LinkML and Neo4j OGS."""
    d = os.path.join(WORK, "formats")
    if os.path.exists(d):
        shutil.rmtree(d)
    os.makedirs(d)

    # Part 1: All 10 formats representing the same Customer/Order schema, checked against a target ontology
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
        ("shacl", "shapes.ttl", """
@prefix sh: <http://www.w3.org/ns/shacl#> .
@prefix xsd: <http://www.w3.org/2001/XMLSchema#> .
@prefix : <http://ex.test/src#> .
:CustomerShape a sh:NodeShape ;
  sh:targetClass :Customer ;
  sh:property [ sh:path :email ; sh:datatype xsd:string ; sh:minCount 1 ] .
:OrderShape a sh:NodeShape ;
  sh:targetClass :Order ;
  sh:property [ sh:path :customer ; sh:class :Customer ; sh:minCount 1 ] ;
  sh:property [ sh:path :status ; sh:in ( "open" "paid" "cancelled" ) ; sh:minCount 1 ] .
"""),
        ("linkml", "schema.linkml.yaml", """
id: http://ex.test/src
name: src
prefixes:
  src: http://ex.test/src#
  linkml: https://w3id.org/linkml/
default_prefix: src
imports:
  - linkml:types
classes:
  Customer:
    attributes:
      email:
        range: string
        required: true
  Order:
    attributes:
      customer:
        range: Customer
        required: true
      status:
        range: OrderStatus
        required: true
enums:
  OrderStatus:
    permissible_values:
      open:
      paid:
      cancelled:
"""),
        ("neo4j_ogs", "schema.ogs.yaml", """
schema: https://neo4j.com/docs/ontology-graph-spec/1.1.0/schema.json
id: src
nodes:
  customer:
    label: Customer
    properties:
      email:
        type: STRING
        must_exist: true
  order:
    label: Order
    properties:
      status:
        type: STRING
        must_exist: true
        one_of: [open, paid, cancelled]
relationships:
  customer:
    type: CUSTOMER
    from:
      node: order
    to:
      node: customer
"""),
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
        rep, secs = check_timed(ws)
        secs = round(secs, 3)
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
        log(f"formats common {fmt}: rules={onto['rules']}, verdicts_match={verdicts == ref_verdicts}, {secs}s")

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
        rep, secs = check_timed(ws)
        secs = round(secs, 3)
        facts = json.loads(run_bt("classes", ws))[0]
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


# ---------------------------------------------------------------- W3C SHACL Core tests (MOL-93)
SH = "http://www.w3.org/ns/shacl#"
SHT = "http://www.w3.org/ns/shacl-test#"
MF = "http://www.w3.org/2001/sw/DataAccess/tests/test-manifest#"
XSD_STRING = "http://www.w3.org/2001/XMLSchema#string"


def shacl_term(t):
    """A focus node as the report writes it (blank nodes by kind only)."""
    import rdflib
    if isinstance(t, rdflib.BNode):
        return "_:"
    if isinstance(t, rdflib.Literal):
        if t.language:
            return f'"{t}"@{t.language}'
        if t.datatype is None or str(t.datatype) == XSD_STRING:
            return f'"{t}"'
        return f'"{t}"^^<{t.datatype}>'
    return str(t)


def shacl_tests():
    """Every sht:Validate entry of the core test files: its files and expected result."""
    import logging
    import rdflib
    # the suite holds ill-formed literals on purpose ("c"^^xsd:byte); rdflib logs each one
    logging.getLogger("rdflib.term").setLevel(logging.CRITICAL)
    core = os.path.join(DATA, "shacl/core")
    tests = []
    for sub in sorted(os.listdir(core)):
        sd = os.path.join(core, sub)
        if not os.path.isdir(sd):
            continue
        for fn in sorted(os.listdir(sd)):
            if fn == "manifest.ttl" or not fn.endswith(".ttl"):
                continue
            path = os.path.join(sd, fn)
            g = rdflib.Graph().parse(path, format="turtle", publicID="file://" + path)
            for t in g.subjects(rdflib.RDF.type, rdflib.URIRef(SHT + "Validate")):
                action = g.value(t, rdflib.URIRef(MF + "action"))
                result = g.value(t, rdflib.URIRef(MF + "result"))
                files = []
                for p in ("dataGraph", "shapesGraph"):
                    ref = str(g.value(action, rdflib.URIRef(SHT + p)))
                    f = ref[len("file://"):] if ref.startswith("file://") else ref
                    if f not in files:
                        files.append(f)
                conforms = str(g.value(result, rdflib.URIRef(SH + "conforms"))).lower() == "true"
                focus = sorted({shacl_term(g.value(r, rdflib.URIRef(SH + "focusNode")))
                                for r in g.objects(result, rdflib.URIRef(SH + "result"))})
                tests.append({"test": f"{sub}/{fn[:-4]}", "files": files,
                              "conforms": conforms, "focus": focus})
    return tests


def shacl():
    """The W3C SHACL Core tests (data-shapes-test-suite/tests/core, fetched by
    bench/fetch.sh): `meta-ontology check` on each test's data and shapes, its
    constraint_violations against the expected sh:conforms and focus nodes.
    A test that uses a SHACL part the reader leaves unread is 'unsupported';
    the check must never call such a test conforming."""
    from collections import Counter
    t0 = time.perf_counter()
    d = os.path.join(WORK, "shacl")
    if os.path.exists(d):
        shutil.rmtree(d)
    os.makedirs(d)
    tests = shacl_tests()

    def one(i_t):
        i, t = i_t
        ws = os.path.join(d, f"t{i:03d}")
        od = os.path.join(ws, "ontologies", "t")
        os.makedirs(od)
        for k, f in enumerate(t["files"]):
            shutil.copy(f, os.path.join(od, f"{k}-{os.path.basename(f)}"))
        rep, secs = check_timed(ws)
        onto = next(o for o in rep["ontologies"] if o["name"] == "t")
        unread = [u for u in onto["unread"] if u.startswith("shacl: ")]
        parts = sorted({re.sub(r" \(\d+\): not checked$", "", u[len("shacl: "):]) for u in unread})
        vs = [v for v in rep["constraint_violations"] if v["ontology"] == "t"]
        focus = sorted({("_:" if v["focus"].startswith("_:") else v["focus"]) for v in vs})
        if vs:
            ours = False
        elif unread:
            ours = None
        else:
            ours = True
        supported = not unread
        agree = supported and ours == t["conforms"] and focus == t["focus"]
        return {"test": t["test"], "supported": supported, "unread": parts,
                "expected_conforms": t["conforms"], "conforms": ours,
                "expected_focus": t["focus"], "focus": focus, "violations": len(vs),
                "agree": agree, "check_seconds": round(secs, 3)}

    with ThreadPoolExecutor(max_workers=WORKERS) as ex:
        rows = list(ex.map(one, enumerate(tests)))
    by_part = Counter(p for r in rows for p in r["unread"])
    sup = [r for r in rows if r["supported"]]
    out = {
        "source": "W3C data-shapes test suite, data-shapes-test-suite/tests/core at commit 82630479 "
                  "(W3C Software and Document License), fetched by bench/fetch.sh, not redistributed",
        "tests": len(rows),
        "supported": len(sup),
        "agree": sum(r["agree"] for r in sup),
        "silent_conforms": sum(1 for r in rows if not r["supported"] and r["conforms"] is True),
        "unsupported": len(rows) - len(sup),
        "unsupported_tests_by_part": dict(sorted(by_part.items())),
        "compared": "sh:conforms and the set of sh:focusNode of the expected report against "
                    "constraint_violations of `meta-ontology check` (blank focus nodes compared by kind)",
        "seconds": round(time.perf_counter() - t0, 2),
        "seconds_limit": 15,
        "rows": rows,
    }
    log(f"shacl: {out['tests']} tests, {out['supported']} supported, {out['agree']} agree, "
        f"silent conforms {out['silent_conforms']}, {out['seconds']} s")
    write("shacl.json", out)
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


# ---------------------------------------------------------------- ohi conversions (MOL-120)
OHI_DIR = os.path.join(ROOT, "bench/ohi")
OHI_CLAIM_NS = "http://meta-ontology.bench/ohi-claim#"
RDF_NS, RDFS_NS, OWL_NS = ("http://www.w3.org/1999/02/22-rdf-syntax-ns#", "http://www.w3.org/2000/01/rdf-schema#",
                           "http://www.w3.org/2002/07/owl#")


def conversion_run(orig, conv, warnings, out_json, proofs_dir, kernel=True):
    """`meta-ontology conversion`: the result with file paths cut to their names."""
    args = [MO, "conversion", orig, conv, "--warnings", warnings, "-o", out_json, "--out", proofs_dir]
    if not kernel:
        args.append("--no-kernel")
    with PROC_SEM:
        t = time.perf_counter()
        p = subprocess.run(args, capture_output=True, text=True)
        secs = time.perf_counter() - t
    open(out_json[:-5] + ".log", "w").write(p.stderr)
    if p.returncode not in (0, 1):
        raise RuntimeError(p.stderr[-2000:])
    d = json.load(open(out_json))
    for side in ("original", "converted"):
        d[side]["file"] = os.path.basename(d[side]["file"])
    return d, secs


def claim_axioms(key, t, kind):
    """N-Triples that define fresh classes so a classifier answers the rule as
    a subclass question: (lines, (x, y) for 'x is under y' or (x, None) for 'x is
    empty'), or None when the rule is not one HermiT can be asked this way."""
    n = lambda local: f"<{OHI_CLAIM_NS}{key}-{local}>"
    iri = lambda x: f"<{x}>"
    typ = f"<{RDF_NS}type>"
    lines = []
    bn = [0]

    def blank():
        bn[0] += 1
        return f"_:ohi{key.replace('-', '')}b{bn[0]}"

    def lst(items):
        head = f"<{RDF_NS}nil>"
        for it in reversed(items):
            b = blank()
            lines.append(f"{b} <{RDF_NS}first> {it} .")
            lines.append(f"{b} <{RDF_NS}rest> {head} .")
            head = b
        return head

    def defclass(name, expr):
        lines.append(f"{name} {typ} <{OWL_NS}Class> .")
        lines.append(f"{name} <{OWL_NS}equivalentClass> {expr} .")
        return name

    def restr(p, pred, obj, inverse=False):
        r = blank()
        lines.append(f"{r} {typ} <{OWL_NS}Restriction> .")
        if inverse:
            q = blank()
            lines.append(f"{q} <{OWL_NS}inverseOf> {iri(p)} .")
            lines.append(f"{r} <{OWL_NS}onProperty> {q} .")
        else:
            lines.append(f"{r} <{OWL_NS}onProperty> {iri(p)} .")
        lines.append(f"{r} <{OWL_NS}{pred}> {obj} .")
        return r

    def union(bs):
        u = blank()
        lines.append(f"{u} {typ} <{OWL_NS}Class> .")
        lines.append(f"{u} <{OWL_NS}unionOf> {lst([iri(b) for b in bs])} .")
        return defclass(n("u"), u)

    data = t.get("data", False)
    top = f"<{RDFS_NS}Literal>" if data else f"<{OWL_NS}Thing>"
    card = lambda k: f'"{t["n"]}"^^<http://www.w3.org/2001/XMLSchema#nonNegativeInteger>'
    if kind == "sub":
        return lines, (t["a"], t["b"])
    if kind == "disj":
        i = blank()
        lines.append(f"{i} {typ} <{OWL_NS}Class> .")
        lines.append(f"{i} <{OWL_NS}intersectionOf> {lst([iri(t['a']), iri(t['b'])])} .")
        x = defclass(n("x"), i)
        return lines, (x[1:-1], None)
    if kind in ("dom", "domAny", "rng", "rngAny"):
        rev = kind.startswith("rng")
        if rev and data:
            return None
        x = defclass(n("x"), restr(t["p"], "someValuesFrom", top, inverse=rev))
        y = iri(t["b"]) if "b" in t else union(t["bs"])
        return lines, (x[1:-1], y[1:-1])
    if kind in ("someVal", "allVal"):
        if data:
            return None
        z = defclass(n("z"), restr(t["p"], "someValuesFrom" if kind == "someVal" else "allValuesFrom", iri(t["b"])))
        return lines, (t["a"], z[1:-1])
    if kind in ("minCard", "maxCard"):
        z = defclass(n("z"), restr(t["p"], "minCardinality" if kind == "minCard" else "maxCardinality", card(kind)))
        return lines, (t["a"], z[1:-1])
    if kind == "union":
        return lines, (t["a"], union(t["bs"])[1:-1])
    return None


def ohi_sample():
    """The pinned sample; BENCH_OHI_ONLY=a,b narrows it for a debugging run."""
    sample = json.load(open(os.path.join(OHI_DIR, "sample.json")))["ontologies"]
    only = [x for x in os.environ.get("BENCH_OHI_ONLY", "").split(",") if x]
    return [o for o in sample if not only or o["name"] in only]


def ohi_one(o, data_dir, work, kernel=True):
    """One ontology of the sample: the conversion check against ohi's OGS and
    LinkML files, and HermiT on the original as the independent judge of what
    the check says about the original."""
    name = o["name"]
    files = {f["format"]: f["file"] for f in o["files"]}
    orig = next(f["file"] for f in o["files"] if f["origin"] == "UPSTREAM" and f["format"] != "license")
    src = os.path.join(data_dir, orig)
    warnings = os.path.join(OHI_DIR, "warnings", f"{name}.md")
    d = os.path.join(work, name)
    os.makedirs(d, exist_ok=True)
    convs = {}
    for fmt, key in (("neo4j_ogs", "neo4j-yaml"), ("linkml", "linkml-yaml")):
        r, secs = conversion_run(src, os.path.join(data_dir, files[key]), warnings,
                                 os.path.join(d, f"{fmt}.json"), os.path.join(d, f"{fmt}-proofs"), kernel)
        convs[fmt] = (r, secs)
    # HermiT on the original, with one fresh definition per question
    nt = os.path.join(d, "original.nt")
    to_ntriples(src, nt)
    hin = os.path.join(d, "original.hermit.nt")
    reasoner_input(nt, hin)
    # rdfs:Resource is owl:Thing, as meta-ontology reads it; HermiT takes it for a datatype
    text = open(hin).read().replace(f"<{RDFS_NS}Resource>", f"<{OWL_NS}Thing>")
    # a blank class expression written without `a owl:Class` (several W3C files
    # do): the OWL 2 RDF mapping needs the type triple, meta-ontology reads it
    # without; the copy gets it so both read the same axiom
    typed = set(re.findall(r"^(_:\S+) <http://www\.w3\.org/1999/02/22-rdf-syntax-ns#type> ", text, re.M))
    blanks = set(re.findall(r"^(_:\S+) <http://www\.w3\.org/2002/07/owl#(?:unionOf|intersectionOf|complementOf|oneOf)> ", text, re.M))
    text += "".join(f"{b} <{RDF_NS}type> <{OWL_NS}Class> .\n" for b in sorted(blanks - typed))
    open(hin, "w").write(text)
    declared = set()
    kind_of = {}
    for line in open(hin):
        m = re.match(r"<([^>]+)> <http://www\.w3\.org/1999/02/22-rdf-syntax-ns#type> <http://www\.w3\.org/2002/07/owl#(Class|ObjectProperty|DatatypeProperty|AnnotationProperty)>", line)
        if m:
            declared.add(m.group(1))
            kind_of[m.group(1)] = m.group(2)
    questions = []
    extra = []
    for fmt, (r, _) in convs.items():
        for i, row in enumerate(r["rows"]):
            if row["status"] not in ("lost", "added") or not row.get("terms"):
                continue
            t0 = dict(row["terms"])
            # the original's own declaration says data or object property (the
            # converted file's reading of the same IRI may differ)
            if t0.get("p") in kind_of and kind_of[t0["p"]] in ("ObjectProperty", "DatatypeProperty"):
                t0["data"] = kind_of[t0["p"]] == "DatatypeProperty"
            row = dict(row, terms=t0)
            q = claim_axioms(f"{fmt[:3]}{i}", t0, row["kind"])
            if q is None:
                continue
            lines, pair = q
            t = row["terms"]
            for c in [t.get("a"), t.get("b")] + list(t.get("bs", [])):
                if c and c not in declared:
                    extra.append(f"<{c}> <{RDF_NS}type> <{OWL_NS}Class> .")
                    declared.add(c)
            if t.get("p") and t["p"] not in declared:
                extra.append(f"<{t['p']}> <{RDF_NS}type> <{OWL_NS}{'DatatypeProperty' if t.get('data') else 'ObjectProperty'}> .")
                declared.add(t["p"])
            extra += lines
            questions.append((fmt, i, row, pair))
    with open(hin, "a") as fh:
        fh.write("\n".join(extra) + ("\n" if extra else ""))
    h = hermit_cached(hin, lambda: hin)
    sub, eq = {tuple(p) for p in h["sub"]}, h["eq"]
    unsat = set()
    for g in eq:
        if OWL_NOTHING in g:
            unsat |= set(g)
    need = {x for _, _, _, (x, _) in questions}
    up = closure(sub, eq, need)

    def entailed(x, y):
        if x in unsat:
            return True
        if y is None:
            return False
        return x == y or y == OWL_THING or (x, y) in up

    checked = {"lost": 0, "added": 0}
    wrong = []
    for fmt, i, row, (x, y) in questions:
        ok = entailed(x, y)
        checked[row["status"]] += 1
        # a lost rule must hold in the original; an added one must not
        if (row["status"] == "lost") != ok:
            wrong.append({"format": fmt, "status": row["status"], "text": row["text"]})
    # the subclass pairs read from the original, against HermiT (the wild claim)
    ws = os.path.join(d, "ws")
    os.makedirs(os.path.join(ws, "ontologies", name), exist_ok=True)
    shutil.copy(src, os.path.join(ws, "ontologies", name, orig))
    facts = json.loads(run_bt("classes", ws))[0]
    cmp_ = compare_hierarchy(facts, sub, eq)
    row = {"ontology": name, "version": o["version"], "license": o["license"], "original": orig,
           "hermit_seconds": h["seconds"], "hermit_checked_lost": checked["lost"],
           "hermit_checked_added": checked["added"], "hermit_disagrees": wrong,
           "ours_sub": len(cmp_["ours"]), "reasoner_sub": len(cmp_["reasoner"]),
           "ours_not_reasoner": len(cmp_["wrong"]), "conversions": {}}
    for fmt, (r, secs) in convs.items():
        row["conversions"][fmt] = {k: r[k] for k in (
            "original_rules", "preserved", "lost", "original_undecided", "converted_rules", "added", "follows",
            "converted_undecided", "lost_by_kind", "added_by_kind", "lost_warned", "lost_not_warned",
            "lost_not_warned_by_kind", "kernel")}
        row["conversions"][fmt]["converted_unread"] = r["converted"]["unread_count"]
        row["conversions"][fmt]["original_unread"] = r["original"]["unread_count"]
        row["conversions"][fmt]["seconds"] = round(secs, 2)
    log(f"ohi {name}: OGS lost {row['conversions']['neo4j_ogs']['lost']}, LinkML lost {row['conversions']['linkml']['lost']}, "
        f"HermiT checked {checked['lost']} lost + {checked['added']} added, disagrees {len(wrong)}, sub not HermiT {row['ours_not_reasoner']}")
    return row, convs


def sha256_pinned(data_root, sample):
    """Every file of the sample has a data/ohi/ line in bench/SHA256SUMS and matches it."""
    pins = {}
    for line in open(os.path.join(ROOT, "bench/SHA256SUMS")):
        parts = line.split()
        if len(parts) == 2 and parts[1].startswith("data/ohi/"):
            pins[parts[1]] = parts[0]
    for o in sample:
        for f in o["files"]:
            rel = f"data/ohi/{o['name']}/{f['file']}"
            if pins.get(rel) != f["sha256"] or sha256_file(os.path.join(data_root, "ohi", o["name"], f["file"])) != f["sha256"]:
                return False
    return True


def ohi():
    """ohi converts, Lean checks the conversion: PROV-O in detail (committed
    fixture, ohi.json) and the pinned ohi.dev sample (ohi-wild.json)."""
    work = os.path.join(WORK, "ohi")
    if os.path.exists(work):
        shutil.rmtree(work)
    os.makedirs(work)
    sample = ohi_sample()
    rows = _map_ordered(lambda o: ohi_one(o, os.path.join(DATA, "ohi", o["name"]), work)[0], sample,
                        priority_fn=lambda o: (0 if o["name"] in ("activitystreams", "fresnel", "prov-o", "cal", "dcat") else 1, o["name"]))
    tot = lambda fmt, k: sum(r["conversions"][fmt][k] for r in rows)
    fp = sum(len(r["hermit_disagrees"]) for r in rows) + sum(r["ours_not_reasoner"] for r in rows)
    by_fmt = {}
    for fmt in ("neo4j_ogs", "linkml"):
        by_fmt[fmt] = {k: tot(fmt, k) for k in ("original_rules", "preserved", "lost", "original_undecided",
                                                 "converted_rules", "added", "lost_warned", "lost_not_warned")}
        by_fmt[fmt]["kernel_proofs"] = sum(r["conversions"][fmt]["kernel"]["proofs"] for r in rows)
        by_fmt[fmt]["kernel_countermodels"] = sum(r["conversions"][fmt]["kernel"]["countermodels"] for r in rows)
        by_fmt[fmt]["axiom_audit_refused"] = sum(r["conversions"][fmt]["kernel"]["axiom_audit_refused"] for r in rows)
        kinds = {}
        for r in rows:
            for k, v in r["conversions"][fmt]["lost_not_warned_by_kind"].items():
                kinds[k] = kinds.get(k, 0) + v
        by_fmt[fmt]["lost_not_warned_by_kind"] = dict(sorted(kinds.items()))
    out = {"ontologies": len(rows), "conversions": 2 * len(rows),
           "false_positives": fp,
           "false_positives_note": "a lost rule HermiT finds not entailed by the original, an added rule HermiT finds entailed by it, or a subclass pair read from the original that HermiT does not derive",
           "hermit_checked_lost": sum(r["hermit_checked_lost"] for r in rows),
           "hermit_checked_added": sum(r["hermit_checked_added"] for r in rows),
           "ours_not_reasoner": sum(r["ours_not_reasoner"] for r in rows),
           "all_sha256_pinned": sha256_pinned(DATA, sample),
           "by_format": by_fmt,
           "max_conversion_seconds": max(c["seconds"] for r in rows for c in r["conversions"].values()),
           "source": "ohi.dev packages pinned in bench/ohi/sample.json, fetched by bench/fetch-ohi.sh; licenses in bench/ohi/NOTICE.md",
           "compared_with": "HermiT (owlready2 0.47) on rdflib 7.6.0's N-Triples of each original, with one fresh class per question; ohi's own warnings from each package page (bench/ohi/warnings/)",
           "rows": rows}
    write("ohi-wild.json", out)
    # PROV-O from the committed fixture, every rule listed
    fx = os.path.join(OHI_DIR, "fixtures", "prov-o")
    detail = {}
    for fmt, f in (("neo4j_ogs", "prov-o.neo4j.yaml"), ("linkml", "prov-o.linkml.yaml")):
        r, secs = conversion_run(os.path.join(fx, "prov-o.ttl"), os.path.join(fx, f),
                                 os.path.join(OHI_DIR, "warnings", "prov-o.md"),
                                 os.path.join(work, f"fixture-{fmt}.json"), os.path.join(work, f"fixture-{fmt}-proofs"))
        r["seconds"] = round(secs, 2)
        detail[fmt] = r
    prov = next(r for r in rows if r["ontology"] == "prov-o")
    write("ohi.json", {
        "positioning": "ohi converts, Lean checks the conversion",
        "ontology": "PROV-O (W3C), ohi.dev package w3c/prov-o@2013-revision-2026-12-10",
        "command": "meta-ontology conversion bench/ohi/fixtures/prov-o/prov-o.ttl bench/ohi/fixtures/prov-o/prov-o.<neo4j|linkml>.yaml --warnings bench/ohi/warnings/prov-o.md",
        "hermit_disagrees": prov["hermit_disagrees"],
        "summary": {fmt: {k: r[k] for k in ("original_rules", "preserved", "lost", "original_undecided", "converted_rules",
                                             "added", "lost_warned", "lost_not_warned", "lost_by_kind",
                                             "lost_not_warned_by_kind", "kernel")} for fmt, r in detail.items()},
        "conversions": detail})
    return out


# ---------------------------------------------------------------- minimal rule sets (MOL-134)
MINIMALITY_LIMIT_SECONDS = 60


def minimality():
    """Every report item of the demo, of the 21 Conference pairs with the stored AI
    proposals (as `oaei` checks them) and of the 21 pairs merged with the ra1 '='
    correspondences (as `ra1` checks them): is every rule of its set shown needed by
    a countermodel of the others (MetaOntology.minimal_of_witnesses)?"""
    t0 = time.perf_counter()
    jobs = [("demo", "demo", os.path.join(ROOT, "demo"))]
    for pair in PAIRS:
        o1, o2 = [onto_key(x) for x in pair.split("-")]
        jobs.append(("oaei", pair, make_ws(f"min-oaei-{pair}", pair, mappings=proposals(pair))))
        decs = [{"from": f"{o1}:{a}", "to": f"{o2}:{b}", "relation": "same"} for a, b, r in read_ra1(pair) if r == "="]
        jobs.append(("ra1", pair, make_ws(f"min-ra1-{pair}", pair, decisions=decs)))

    def one(job):
        target, name, ws = job
        return target, name, json.loads(run_bt("minimality", ws))

    # the large pairs first, so the slowest check does not start last
    results = _map_ordered(one, jobs, priority_fn=lambda j: (0, _pair_priority(j[1])) if j[0] != "demo" else (1, 0))
    secs = time.perf_counter() - t0
    # the regression folder, apart from the three targets: the old step named 8 rules
    # for one of its items, 2 of which the claim does not need
    reg = json.loads(run_bt("minimality", os.path.join(ROOT, "Tests/data/minimality")))
    rows = [(t, n, it) for t, n, items in results for it in items]
    by = {}
    for t, _, it in rows:
        b = by.setdefault(t, {"items": 0, "proved": 0, "unchecked": 0, "core_items": 0, "core_proved": 0, "shrunk_items": 0})
        b["items"] += 1
        b["proved" if it["minimality"] == "proved" else "unchecked"] += 1
        if it["core"]:
            b["core_items"] += 1
            b["core_proved"] += it["minimality"] == "proved"
        b["shrunk_items"] += bool(it["dropped"])
    unchecked = [(t, n, it) for t, n, it in rows if it["minimality"] != "proved"]
    shrunk = [(t, n, it) for t, n, it in rows if it["dropped"]]
    out = {"items": len(rows),
           "proved": sum(it["minimality"] == "proved" for _, _, it in rows),
           "unchecked": len(unchecked),
           "unchecked_claim_not_proved": sum(it["not_proved"] for _, _, it in unchecked),
           "unchecked_examples": [{"target": t, "workspace": n, "item": it["id"], "kind": it["kind"],
                                   "why": "the claim is not proved" if it["not_proved"] else it["unchecked"]}
                                  for t, n, it in unchecked[:10]],
           "core_items": sum(it["core"] for _, _, it in rows),
           "core_proved": sum(it["core"] and it["minimality"] == "proved" for _, _, it in rows),
           "shrunk_items": len(shrunk),
           "shrunk_examples": [{"target": t, "workspace": n, "item": it["id"], "kind": it["kind"],
                                "dropped": it["dropped"], "kept": it["kept"]} for t, n, it in shrunk[:10]],
           "not_minimal_after": sum(it["not_minimal_after"] for _, _, it in rows),
           "witnesses_rejected": sum(it["minimality"] == "proved" and not it["witnesses_check"] for _, _, it in rows),
           "by_target": by,
           "regression": {"workspace": "Tests/data/minimality", "items": len(reg),
                          "proved": sum(it["minimality"] == "proved" for it in reg),
                          "shrunk_items": sum(bool(it["dropped"]) for it in reg),
                          "not_minimal_after": sum(it["not_minimal_after"] for it in reg),
                          "shrunk_examples": [{"item": it["id"], "kind": it["kind"], "dropped": it["dropped"], "kept": it["kept"]}
                                              for it in reg if it["dropped"]]},
           "seconds": round(secs, 1), "seconds_limit": MINIMALITY_LIMIT_SECONDS,
           "before": {"minimality_witnesses": 0, "audited_theorems": 30,
                      "note": "before MOL-134 an item's set was 'minimal' when the depth-bounded judge (judgeWith d, d <= 8, "
                              "within judgeBudget) no longer proved the claim with one rule removed; no countermodel and no "
                              "theorem stood behind it"},
           "theorem": "MetaOntology.minimal_of_witnesses",
           "measured": "bench-tool minimality on each workspace: the items of check (and of its schema review); proved: "
                       "every rule has a model of the other rules that breaks the claim, rechecked by minimalCheck; "
                       "core_items: items whose rules are all subclass, disjointness, subproperty, domain or range rules; "
                       "shrunk_items: items whose set, as the depth-bounded minimization of the engine before MOL-134 "
                       "reported it, lost a rule here (a rule without a countermodel whose removal Lean still proves); "
                       "not_minimal_after: items whose reported set, with one rule removed, the judge still proves at "
                       "some depth within judgeBudget",
           "note": "shrunk_items compares with the set the engine before MOL-134 reported: that step (confirmClaim) is "
                   "unchanged and sharpen starts from its result, so a dropped rule is one the old report named as a "
                   "cause. Item rule lists change only where a rule is dropped; verdicts do not (oaei.json, joint.json "
                   "digests). On these targets the old sets were already minimal. A random search over extension rules "
                   "found sets the old step reported with rules Lean can do without: on about 243,000 random rule sets "
                   "(39,000 proved claims) 18, and on rule sets a Turtle file can give (restrictions read through "
                   "named helper classes; 6 searches of 20 minutes) 1; that one is Tests/data/minimality (regression above: the old check named 8 "
                   "rules for 'Three is empty', and the judge at its default depth proves the claim without 2 of them), "
                   "two others are kept as rules in Tests/data/minimality-rules. lake test minimality_regression fails "
                   "on the old step and passes now."}
    log(f"minimality: {out['items']} items, {out['proved']} proved, {out['unchecked']} unchecked, "
        f"{out['shrunk_items']} shrunk, {out['not_minimal_after']} not minimal after, {out['seconds']} s")
    write("minimality.json", out)
    return out


# ---------------------------------------------------------------- new rules about properties (MOL-138)
PROPNEW_BASELINE = os.path.join(ROOT, "bench/propnew-baseline.json")
PROPNEW_LIMIT_SECONDS = 60
PROP_KINDS = ("dom", "rng", "subProp", "func")
_RDF = "http://www.w3.org/1999/02/22-rdf-syntax-ns#"
_RDFS = "http://www.w3.org/2000/01/rdf-schema#"
_OWL = "http://www.w3.org/2002/07/owl#"
_AUX = "urn:bench-aux:"
_NT_LINE = re.compile(r"(<[^>]*>|_:\S+) <([^>]*)> (.*) \.$")


def ra1_equal(pair):
    """The ra1 '=' correspondences of a pair, classes and properties, as mapping rows."""
    o1, o2 = [onto_key(x) for x in pair.split("-")]
    return [{"from": f"{o1}:{a}", "to": f"{o2}:{b}", "relation": "same"} for a, b, r in read_ra1(pair) if r == "="]


def onto_terms(k):
    """IRIs of the named classes, object properties and datatype properties of one
    Conference ontology."""
    cls, obj, dat = set(), set(), set()
    kinds = {_OWL + "Class": cls, _OWL + "ObjectProperty": obj, _OWL + "DatatypeProperty": dat,
             _OWL + "TransitiveProperty": obj}
    for line in open(reasoner_copy(k)):
        m = _NT_LINE.match(line)
        if not m or not m.group(1).startswith("<"):
            continue
        s, p, o = m.group(1)[1:-1], m.group(2), m.group(3)
        if p == _RDF + "type" and o[1:-1] in kinds:
            kinds[o[1:-1]].add(s)
    return {"classes": cls, "object": obj, "datatype": dat - obj}


def property_question(path, parts, eq):
    """Write the file HermiT reads for `parts` ({ontology: onto_terms}) joined by
    `eq` ([(IRI, IRI, is_class)]), with one named class per question about a property p:
    D = some p, R = some inverse p, S = some p to N, where N is a class nothing else is
    said about. Then: every subject of p is an A = D below A; every value is an A
    = R below A; p has no pair = D empty; every p pair is a q pair = S(p) below S(q)
    (a p pair (x, y) that is no q pair allows N = {y}). At most one value is HermiT's
    entailment of functionality on this same file (FunctionalObjectProperty or
    FunctionalDataProperty): the class of two p values being empty. Putting every such
    class into one ontology made HermiT spend about 39 s on edas-iasted, and the two
    questions name the same properties (checked on edas-iasted and cmt-conference).
    A property that can have no pair is functional for no reason we count, so a dead
    property (D empty) is not recorded as functional. A literal cannot be put in a
    named class, so a datatype property gets neither R nor S."""
    aux, n = {}, 0

    def restriction(fh, on, rest):
        nonlocal n
        n += 1
        b = f"_:aux{n}"
        fh.write(f"{b} <{_RDF}type> <{_OWL}Restriction> .\n{b} <{_OWL}onProperty> {on} .\n{b} {rest} .\n")
        return b

    def named(fh, kind, p):
        nonlocal n
        n += 1
        iri = f"{_AUX}{kind}{n}"
        aux[iri] = (kind, p)
        fh.write(f"<{iri}> <{_RDF}type> <{_OWL}Class> .\n")
        return iri

    some = f"<{_OWL}someValuesFrom>"
    body = []
    for k in parts:
        for line in open(reasoner_copy(k)):
            body.append(re.sub(r"_:([A-Za-z0-9]+)", lambda m: f"_:{k}_{m.group(1)}", line))
    for a, b, is_class in eq:
        body.append(f"<{a}> <{_OWL}{'equivalentClass' if is_class else 'equivalentProperty'}> <{b}> .\n")
    body.append(f"<{_AUX}N> <{_RDF}type> <{_OWL}Class> .\n")
    props = [(p, o) for t in parts.values() for p, o in
             [(p, True) for p in sorted(t["object"])] + [(p, False) for p in sorted(t["datatype"])]]
    with open(path, "w") as fh:
        fh.writelines(body)
        for p, is_object in props:
            kinds = [("D", f"<{p}>", "Thing"), ("S", f"<{p}>", "N"), ("R", None, "Thing")] if is_object else [("D", f"<{p}>", None)]
            for kind, on, filler in kinds:
                iri = named(fh, kind, p)
                if on is None:
                    on = f"_:aux{n}i"
                    fh.write(f"{on} <{_OWL}inverseOf> <{p}> .\n")
                to = f"<{_RDFS}Literal>" if filler is None else f"<{_AUX}N>" if filler == "N" else f"<{_OWL}Thing>"
                b = restriction(fh, on, f"{some} {to}")
                fh.write(f"<{iri}> <{_OWL}equivalentClass> {b} .\n")
    return aux


def property_facts(path, parts, eq):
    """What HermiT says about each property of each ontology of `parts`: the rules of
    PROP_KINDS that hold, and the properties that can have no pair."""
    aux = property_question(path, parts, eq)
    d = HERMIT_POOL.facts(path)
    if not d["consistent"]:
        raise RuntimeError(f"{path}: HermiT calls the ontologies inconsistent")
    unsat = set(d["unsat"])
    functional = set(d.get("functional", []))
    of = {v: k for k, v in aux.items()}
    above = {}
    for x, y in closure(d["sub"], d["eq"], {a for a, (q, _) in aux.items() if q != "T"} - unsat):
        above.setdefault(x, set()).add(y)
    facts, dead = set(), set()
    for k, t in parts.items():
        def name(iri):
            return f"{k}:{local(iri)}"
        for p in t["object"] | t["datatype"]:
            if of[("D", p)] in unsat:
                dead.add(name(p))
                continue
            for kind, q in (("dom", "D"), ("rng", "R")):
                facts |= {(kind, name(p), name(a)) for a in above.get(of.get((q, p)), ()) if a in t["classes"]}
            if ("S", p) in of:
                facts |= {("subProp", name(p), name(aux[a][1])) for a in above.get(of[("S", p)], ())
                          if aux.get(a, ("",))[0] == "S" and aux[a][1] in t["object"] and aux[a][1] != p}
            if p in functional:
                facts.add(("func", name(p), ""))
    return facts, dead


def propnew():
    """The new rules about properties that merging a pair with every ra1 '='
    correspondence makes (the engine's full list, before general rules stand for the
    ones they give), against HermiT on the same merge; and the same correspondences
    as proposals: what stays after selection makes none."""
    t0 = time.perf_counter()
    base = json.load(open(PROPNEW_BASELINE))
    terms = {k: onto_terms(k) for k in NAMES}

    def alone(k):
        return k, property_facts(os.path.join(WORK, f"hermit-prop-{k}.nt"), {k: terms[k]}, [])

    def ours(pair):
        facts = json.loads(run_bt("propnew", make_ws(f"propnew-{pair}", pair, decisions=ra1_equal(pair))))
        rep = check(make_ws(f"propnew-sel-{pair}", pair,
                            mappings=[m | {"confidence": 0.9, "by": "ai"} for m in ra1_equal(pair)]))
        kept = [{"from": m["source"], "to": m["target"], "relation": m["relation"]}
                for m in rep["mappings"] if m["relation"]]
        after = json.loads(run_bt("propnew", make_ws(f"propnew-kept-{pair}", pair, decisions=kept)))
        return pair, facts, rep, after

    def reason(pair):
        o1, o2 = [onto_key(x) for x in pair.split("-")]
        iri = {k: {f"{k}:{local(t)}": (t, c) for group, c in (("object", False), ("datatype", False), ("classes", True))
                   for t in terms[k][group]} for k in (o1, o2)}
        eq = [(*iri[o1][m["from"]], iri[o2][m["to"]][0]) for m in ra1_equal(pair)]
        return property_facts(os.path.join(WORK, f"hermit-prop-{pair}.nt"), {o1: terms[o1], o2: terms[o2]},
                              [(a, b, c) for a, c, b in eq])

    with ThreadPoolExecutor(max_workers=HERMIT_POOL.size) as ex:
        merged = {p: ex.submit(reason, p) for p in PAIRS}
        single = dict(ex.map(alone, NAMES))
        results = _map_ordered(ours, PAIRS, priority_fn=_pair_priority)
        merged = {p: f.result() for p, f in merged.items()}

    rows, fps, fns, beyond, unconfirmed, weakened = [], [], [], [], [], []
    by_kind, other = dict.fromkeys(PROP_KINDS + ("unusable",), 0), {}
    sel_new = sel_dead = data_pairs = 0
    statuses = {}
    for pair, facts, rep, after in results:
        o1, o2 = [onto_key(x) for x in pair.split("-")]
        h, h_dead = merged[pair]
        h_alone = single[o1][0] | single[o2][0]
        dead_alone = single[o1][1] | single[o2][1]
        h_new = {x for x in h - h_alone if x[1] not in dead_alone} | {("unusable", p, "") for p in h_dead - dead_alone}
        all_ours = {tuple(x) for x in facts["new"]} | {("unusable", x[1], "") for x in facts["unusable"]}
        mine = {x for x in all_ours if x[0] in by_kind}
        for x in all_ours - mine:
            other[x[0]] = other.get(x[0], 0) + 1
        for x in mine:
            by_kind[x[0]] += 1
        # not asked of HermiT: a datatype property under another
        data_props = {f"{k}:{local(p)}" for k in (o1, o2) for p in terms[k]["datatype"]}
        skip = {x for x in mine if x[0] == "subProp" and x[1] in data_props}
        beyond += [[pair, *x] for x in sorted(skip)]
        fps += [[pair, *x] for x in sorted(mine - skip - h_new)]
        fns += [[pair, *x] for x in sorted(h_new - mine)]
        unconfirmed += [[pair, *x] for x in facts["unconfirmed"]]
        sel_new += len(after["new"])
        sel_dead += len(after["unusable"])
        was = {(r["from"], r["to"]): r for r in base["pairs"][pair]}
        props = [m for m in ra1_equal(pair) if (m["from"], m["to"]) in was]
        data_pairs += sum(m["from"] in data_props for m in props)
        now = {(m["source"], m["target"]): m for m in rep["mappings"]}
        n_weak = 0
        for m in props:
            key = (m["from"], m["to"])
            b, v = was[key], now.get(key) or now.get(key[::-1])
            statuses[v["status"]] = statuses.get(v["status"], 0) + 1
            if b["relation"] == "same" and v["relation"] != "same":
                n_weak += 1
                weakened.append({"pair": pair, "from": key[0], "to": key[1], "before": b["status"], "now": v["status"],
                                 "relation": v["relation"] or "none", "reason": v["reason"]})
        rows.append({"pair": pair, "mappings": facts["mappings"], "property_mappings": len(props),
                     "new_property_rules": len(mine), "hermit": len(h_new),
                     "selected_new_property_rules": len(after["new"]), "property_mappings_no_longer_same": n_weak})
    found = sum(by_kind.values())
    secs = time.perf_counter() - t0
    out = {"pairs": len(rows), "pairs_with_new": sum(r["new_property_rules"] > 0 for r in rows), "found": found,
           "by_kind": by_kind, "reasoner": "HermiT (owlready2 0.47)",
           "false_positive": len(fps), "false_negative": len(fns), "false_positives": fps, "false_negatives": fns,
           "not_confirmed_by_the_judge": unconfirmed,
           "not_comparable": {"count": len(beyond), "rules": beyond, "data_property_mappings": data_pairs,
                              "why": "a literal cannot be put in a named class, so HermiT is not asked for the range or the "
                                     "superproperties of a datatype property. The engine "
                                     "reads no rule from a datatype range (xsd:string and so on), so it lists none; the two "
                                     "sides of every datatype correspondence in ra1 state the same range"},
           "other_kinds": {"count": sum(other.values()), "by_kind": dict(sorted(other.items())),
                           "note": "new rules the engine finds beyond the four kinds compared (no pair shared with another "
                                   "property, nothing related to itself, one subject per value), each confirmed by the judge"},
           "before_found": base["property_findings"], "before_commit": base["commit"],
           "selected_new_property_rules": sel_new, "selected_unusable_properties": sel_dead,
           "property_mappings": sum(r["property_mappings"] for r in rows), "property_mapping_statuses": dict(sorted(statuses.items())),
           "weakened_or_refuted": {"count": len(weakened), "list": weakened,
                                   "note": f"ra1 '=' correspondences between properties, given as AI proposals: 'same' at "
                                           f"{base['commit']} (bench/propnew-baseline.json) and not now"},
           "measured": "per pair, both ontologies plus every ra1 '=' correspondence (classes and properties): the rules of one "
                       "ontology's property that hold in the merge and not in that ontology alone (every subject is an A, every "
                       "value is an A, every p pair is a q pair, one value at most) and the properties that can have no pair only "
                       "in the merge, before general rules stand for the ones they give. HermiT answers through named classes for "
                       "'some p', 'some inverse p' and 'some p to N' (bench/run.py property_question). 'at most one value' is "
                       "entailment of owl:FunctionalObjectProperty or owl:FunctionalDataProperty on that same file, the same "
                       "question as the named class of two p values being empty; a property that can have no pair is left out of "
                       "the functional count. selected_*: the same correspondences as AI proposals, then the merge of every mapping "
                       "check kept",
           "seconds": round(secs, 1), "seconds_limit": PROPNEW_LIMIT_SECONDS, "rows": rows}
    log(f"propnew: {found} new rules about properties ({base['property_findings']} before), {len(fps)} false positives, "
        f"{len(fns)} false negatives, {sel_new} after selection, {len(weakened)} of {out['property_mappings']} property "
        f"mappings no longer same, {out['seconds']} s")
    write("propnew.json", out)
    return out


STEP_FNS = {
    "oaei": oaei,
    "ra1": ra1_table,
    "random": random_core,
    "crossq": crossq,
    "fresh": fresh,
    "realdata": realdata,
    "wild": wild,
    "owl2dl": owl2dl,
    "formats": formats,
    "shacl": shacl,
    "autonomy": autonomy,
    "scale": scale,
    "anatomy": anatomy,
    "joint": joint,
    "ohi": ohi,
    "minimality": minimality,
    "propnew": propnew,
}

if __name__ == "__main__":
    os.makedirs(WORK, exist_ok=True)
    t0 = time.time()
    times = {}
    if len(CLI_STEPS) > 1:
        def run_step(s):
            if s != "crossq" and "crossq" in CLI_STEPS:
                time.sleep(0.3)
            ts = time.time()
            STEP_FNS[s]()
            dt = round(time.time() - ts, 1)
            log(f"{s}: {dt} s")
            return s, dt
        # Start crossq and wild first alongside other steps; PROC_SEM caps concurrent subprocesses.
        step_order = sorted(CLI_STEPS, key=lambda s: (0 if s in ("anatomy", "crossq", "wild", "oaei", "ra1", "scale") else 1, CLI_STEPS.index(s)))
        with ThreadPoolExecutor(max_workers=len(CLI_STEPS)) as ex:
            futs = [ex.submit(run_step, s) for s in step_order]
            for fut in as_completed(futs):
                s, dt = fut.result()
                times[s] = dt
        times = {s: times[s] for s in CLI_STEPS}
    else:
        for s in CLI_STEPS:
            t = time.time()
            STEP_FNS[s]()
            times[s] = round(time.time() - t, 1)
            log(f"{s}: {times[s]} s")
    HERMIT_POOL.close()
    log(f"total wall: {round(time.time() - t0, 1)} s")
    json.dump(times, open(os.path.join(WORK, "step-times.json"), "w"))
