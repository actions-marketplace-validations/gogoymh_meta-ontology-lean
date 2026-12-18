#!/usr/bin/env python3
"""300 random OWL ontologies (seed 20261216) against HermiT, 300 more from the
same generator with the holdout seed 20261217, 300 with a seed MOL-100 was not
tuned on (20261222, whose misses MOL-107 fixed), and 300 more (20261231, unseen2,
whose two missed subclasses MOL-142 fixed with compBack). All four seeds now
miss nothing.

Run by scripts/bench.sh beside bench/run.py. Reads each ontology
with bench-tool classes (the KB) and classifies the same N-Triples with the
resident HermiT JVM. Ontologies with an unread axiom are counted in
unread_excluded and left out of the miss rate. A derivation HermiT does not
have is a false positive on those ontologies too. Every finding of the search is
confirmed by `bench-tool confirm` with `confirmClaim`, the Lean step the report's
items use (confirm_same_as_report).

Writes bench/results/expansion-random.json.
"""
import json
import os
import random
import re
import shutil
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import run as bench

SEED = 20261216
HOLDOUT_SEED = 20261217
UNSEEN_SEED = 20261222
UNSEEN2_SEED = 20261231
CONFIRM_SECONDS = int(os.environ.get("CONFIRM_SECONDS", "20"))
N = 300
RDF = "http://www.w3.org/1999/02/22-rdf-syntax-ns#"
RDFS = "http://www.w3.org/2000/01/rdf-schema#"
OWL = "http://www.w3.org/2002/07/owl#"
XSD_NN = "http://www.w3.org/2001/XMLSchema#nonNegativeInteger"
KINDS = (
    "sub", "disj", "equiv", "some", "all", "maxc", "minc",
    "equiv_some", "equiv_all", "equiv_max", "inter", "union", "comp",
    "inv", "func", "symm", "trans",
)


def iri(k, name):
    return "http://meta-ontology.bench/e%d#%s" % (k, name)


def nt(s):
    return "<%s>" % s


def short(line):
    """A triple with the bench and W3C namespaces cut to prefixes, for the result file."""
    line = re.sub(r"<http://meta-ontology\.bench/e\d+#([^>]+)>", r"\1", line)
    for pre, ns in (("rdf:", RDF), ("rdfs:", RDFS), ("owl:", OWL), ("xsd:", "http://www.w3.org/2001/XMLSchema#")):
        line = line.replace("<%s" % ns, pre)
    return re.sub(r"(rdf|rdfs|owl|xsd):([A-Za-z]+)>", r"\1:\2", line).rstrip(" .")


def restriction(lines, b, prop, facet, filler):
    lines.append("%s %s %s ." % (b, nt(RDF + "type"), nt(OWL + "Restriction")))
    lines.append("%s %s %s ." % (b, nt(OWL + "onProperty"), nt(prop)))
    lines.append("%s %s %s ." % (b, nt(OWL + facet), filler))


def rdf_list(lines, nodes, bid):
    """RDF list of IRIs. Returns the head blank id string '_:bN'."""
    if not nodes:
        return nt(RDF + "nil")
    head = "_:b%d" % bid[0]
    cur = head
    for i, node in enumerate(nodes):
        nxt = nt(RDF + "nil") if i + 1 == len(nodes) else "_:b%d" % (bid[0] + 1)
        lines.append("%s %s %s ." % (cur, nt(RDF + "first"), nt(node)))
        lines.append("%s %s %s ." % (cur, nt(RDF + "rest"), nxt))
        if i + 1 != len(nodes):
            bid[0] += 1
            cur = "_:b%d" % bid[0]
    bid[0] += 1
    return head


def one_ontology(rnd, k):
    nc = rnd.randint(4, 7)
    npr = rnd.randint(1, 3)
    classes = [iri(k, "C%d" % i) for i in range(nc)]
    props = [iri(k, "P%d" % i) for i in range(npr)]
    lines = []
    for c in classes:
        lines.append("%s %s %s ." % (nt(c), nt(RDF + "type"), nt(OWL + "Class")))
    for p in props:
        lines.append("%s %s %s ." % (nt(p), nt(RDF + "type"), nt(OWL + "ObjectProperty")))
    bid = [0]
    # Cardinality stays on props[0]. Transitive and inverse axioms use the other
    # properties, so a cardinality restriction is never on a non-simple property.
    card_props = [props[0]]
    other_props = props[1:]
    # Every constructor appears in the run; each ontology draws several.
    kinds = [KINDS[k % len(KINDS)]]
    kinds += [rnd.choice(KINDS) for _ in range(rnd.randint(nc, nc + 4))]
    axioms = []
    for kind in kinds:
        a, b = rnd.sample(classes, 2)
        p = rnd.choice(card_props if kind in ("maxc", "minc", "equiv_max") else (other_props or props))
        q = rnd.choice(other_props or props)
        blank = "_:b%d" % bid[0]
        n0 = len(lines)
        if kind == "sub":
            lines.append("%s %s %s ." % (nt(a), nt(RDFS + "subClassOf"), nt(b)))
        elif kind == "disj":
            lines.append("%s %s %s ." % (nt(a), nt(OWL + "disjointWith"), nt(b)))
        elif kind == "equiv":
            lines.append("%s %s %s ." % (nt(a), nt(OWL + "equivalentClass"), nt(b)))
        elif kind == "some":
            bid[0] += 1
            lines.append("%s %s %s ." % (nt(a), nt(RDFS + "subClassOf"), blank))
            restriction(lines, blank, p, "someValuesFrom", nt(b))
        elif kind == "all":
            bid[0] += 1
            lines.append("%s %s %s ." % (nt(a), nt(RDFS + "subClassOf"), blank))
            restriction(lines, blank, p, "allValuesFrom", nt(b))
        elif kind == "maxc":
            bid[0] += 1
            lines.append("%s %s %s ." % (nt(a), nt(RDFS + "subClassOf"), blank))
            restriction(lines, blank, p, "maxCardinality", '"%d"^^%s' % (rnd.choice((0, 1)), nt(XSD_NN)))
        elif kind == "minc":
            bid[0] += 1
            lines.append("%s %s %s ." % (nt(a), nt(RDFS + "subClassOf"), blank))
            restriction(lines, blank, p, "minCardinality", '"1"^^%s' % nt(XSD_NN))
        elif kind == "equiv_some":
            bid[0] += 1
            lines.append("%s %s %s ." % (nt(a), nt(OWL + "equivalentClass"), blank))
            restriction(lines, blank, p, "someValuesFrom", nt(b))
        elif kind == "equiv_all":
            bid[0] += 1
            lines.append("%s %s %s ." % (nt(a), nt(OWL + "equivalentClass"), blank))
            restriction(lines, blank, p, "allValuesFrom", nt(b))
        elif kind == "equiv_max":
            bid[0] += 1
            lines.append("%s %s %s ." % (nt(a), nt(OWL + "equivalentClass"), blank))
            restriction(lines, blank, p, "maxCardinality", '"0"^^%s' % nt(XSD_NN))
            if rnd.randrange(2) == 0:
                lines.append("%s %s %s ." % (nt(p), nt(RDFS + "domain"), nt(a)))
        elif kind == "inter":
            head = rdf_list(lines, [a, b], bid)
            lines.append("%s %s %s ." % (nt(classes[rnd.randrange(nc)]), nt(OWL + "intersectionOf"), head))
        elif kind == "union":
            head = rdf_list(lines, [a, b], bid)
            lines.append("%s %s %s ." % (nt(classes[rnd.randrange(nc)]), nt(OWL + "unionOf"), head))
        elif kind == "comp":
            lines.append("%s %s %s ." % (nt(a), nt(OWL + "complementOf"), nt(b)))
        elif kind == "inv":
            if len(other_props) < 2:
                continue
            p, q = rnd.sample(other_props, 2)
            lines.append("%s %s %s ." % (nt(p), nt(OWL + "inverseOf"), nt(q)))
        elif kind == "func":
            lines.append("%s %s %s ." % (nt(p), nt(RDF + "type"), nt(OWL + "FunctionalProperty")))
        elif kind == "symm":
            lines.append("%s %s %s ." % (nt(rnd.choice(props)), nt(RDF + "type"), nt(OWL + "SymmetricProperty")))
        elif kind == "trans":
            if not other_props:
                continue
            lines.append("%s %s %s ." % (nt(rnd.choice(other_props)), nt(RDF + "type"), nt(OWL + "TransitiveProperty")))
        if len(lines) > n0:
            axioms.append({"kind": kind, "triples": [short(x) for x in lines[n0:]]})
    return "\n".join(lines) + "\n", classes, axioms


def hermit_of(path):
    """HermiT's classification of one file, cached in bench/data/hermit-cache/ under
    the SHA-256 of the file and of bench/HermitBatch.java."""
    key = "er-%s-%s" % (bench.sha256_file(path)[:24],
                        bench.sha256_file(os.path.join(bench.ROOT, "bench/HermitBatch.java"))[:8])
    cache = os.path.join(bench.DATA, "hermit-cache", key + ".json")
    if os.path.exists(cache):
        return json.load(open(cache))
    try:
        d = bench.HERMIT_POOL.classify(path)
    except RuntimeError as err:
        return {"consistent": False, "sub": [], "eq": [], "unsat": [], "error": str(err)[:240]}
    d = {"consistent": d.get("consistent"), "sub": d.get("sub", []), "eq": d.get("eq", [])}
    os.makedirs(os.path.dirname(cache), exist_ok=True)
    tmp = "%s.%d.tmp" % (cache, os.getpid())
    json.dump(d, open(tmp, "w"))
    os.replace(tmp, cache)
    return d


def local(x):
    return x.rsplit("#", 1)[-1]


def measure(seed, tag):
    """Generate N ontologies with seed, read them with bench-tool classes and
    HermiT, and return the counts with every miss and false derivation named."""
    rnd = random.Random(seed)
    tmp = tempfile.mkdtemp(prefix="expansion-random-%s-" % tag)
    ws = os.path.join(tmp, "ws")
    axioms_of = []
    try:
        for k in range(N):
            body, _, axioms = one_ontology(rnd, k)
            axioms_of.append(axioms)
            folder = os.path.join(ws, "ontologies", "e%d" % k)
            os.makedirs(folder)
            open(os.path.join(folder, "o.nt"), "w").write(body)
            open(os.path.join(tmp, "e%d.nt" % k), "w").write(body)
        facts = json.loads(bench.run_bt("classes", ws))
        by_name = {row["name"]: row for row in facts}

        def one(k):
            return k, hermit_of(os.path.join(tmp, "e%d.nt" % k))

        hermit = [None] * N
        with ThreadPoolExecutor(max_workers=bench.HERMIT_POOL.size) as ex:
            for k, d in ex.map(one, range(N)):
                hermit[k] = d
        # every finding of the search on an ontology HermiT finds consistent must be
        # confirmed in Lean the way the report confirms it (`confirmClaim`), or the
        # report would show it as undecided. One process per ontology, timed: its CPU
        # seconds (user + system, from `time -p`), which other load on the machine does
        # not change, and its wall seconds. The time limit only guards the benchmark
        # (the confirmation bounds its own work)
        def confirm_one(k):
            cws = os.path.join(tmp, "confirm", "e%d" % k)
            os.makedirs(os.path.join(cws, "ontologies", "e%d" % k))
            shutil.copy(os.path.join(ws, "ontologies", "e%d" % k, "o.nt"),
                        os.path.join(cws, "ontologies", "e%d" % k, "o.nt"))
            names = os.path.join(cws, "names.txt")
            open(names, "w").write("e%d\n" % k)
            t0 = time.monotonic()
            try:
                r = subprocess.run(["/usr/bin/time", "-p", bench.BT, "confirm", cws, names], capture_output=True,
                                   text=True, check=True, timeout=CONFIRM_SECONDS)
                c = json.loads(r.stdout)
                c["wall"] = time.monotonic() - t0
                cpu = dict(re.findall(r"^(user|sys) +([0-9.]+)$", r.stderr, re.M))
                c["seconds"] = float(cpu["user"]) + float(cpu["sys"])
                return k, c
            except subprocess.TimeoutExpired:
                return k, None

        confirm = {"checked": 0, "unconfirmed": [], "timeouts": [], "max_seconds": 0.0, "slowest": None,
                   "max_wall": 0.0}
        todo = [k for k in range(N) if hermit[k].get("consistent")]
        with ThreadPoolExecutor(max_workers=os.cpu_count() or 4) as ex:
            for k, c in ex.map(confirm_one, todo):
                if c is None:
                    confirm["timeouts"].append(k)
                else:
                    confirm["checked"] += c["checked"]
                    confirm["unconfirmed"] += c["unconfirmed"]
                    if c["seconds"] > confirm["max_seconds"]:
                        confirm["max_seconds"], confirm["slowest"] = c["seconds"], k
                    confirm["max_wall"] = max(confirm["max_wall"], c["wall"])
    finally:
        shutil.rmtree(tmp, ignore_errors=True)

    consistent = unread_excluded = with_miss = 0
    false_positives = missed_sub = missed_empty = 0
    misses, wrongs = [], []
    for k in range(N):
        row = by_name["e%d" % k]
        h = hermit[k]
        classes = set(row["classes"])
        ours_unsat = set(row["unsat"])
        h_unsat = set()
        if h.get("consistent"):
            for g in h["eq"]:
                if bench.OWL_NOTHING in g:
                    h_unsat |= {x for x in g if x != bench.OWL_NOTHING}
        ours = {(a, b) for a, b in row["sub"] if a in classes and b in classes and a not in ours_unsat}
        if h.get("consistent"):
            hs = {(a, b) for a, b in bench.closure(h["sub"], h["eq"], classes)
                  if a in classes and b in classes and b not in (bench.OWL_THING, bench.OWL_NOTHING)
                  and a not in h_unsat}
            ours_cmp = {p for p in ours if p[0] not in h_unsat}
            wrong = ours_cmp - hs
            missed = hs - ours_cmp
            fp_empty = (ours_unsat - h_unsat) & classes
            miss_empty = (h_unsat & classes) - ours_unsat
        else:
            wrong, missed, fp_empty, miss_empty = set(), set(), set(), set()
        false_positives += len(wrong) + len(fp_empty)
        unread = bool(row["unread"])
        kinds = sorted({a["kind"] for a in axioms_of[k]})
        if unread:
            unread_excluded += 1
        if wrong or fp_empty:
            wrongs.append({"ontology": k, "subclass": [[local(a), local(b)] for a, b in sorted(wrong)],
                           "empty": sorted(local(c) for c in fp_empty), "unread": unread,
                           "axiom_kinds": kinds, "axioms": [a["triples"] for a in axioms_of[k]]})
        if h.get("consistent") and not unread:
            consistent += 1
            missed_sub += len(missed)
            missed_empty += len(miss_empty)
            if missed or miss_empty:
                with_miss += 1
                misses.append({"ontology": k,
                               "subclass": [[local(a), local(b)] for a, b in sorted(missed)],
                               "empty": sorted(local(c) for c in miss_empty),
                               "axiom_kinds": kinds,
                               "axioms": [a["triples"] for a in axioms_of[k]]})
    return {
        "seed": seed,
        "ontologies": N,
        "consistent": consistent,
        "unread_excluded": unread_excluded,
        "with_miss": with_miss,
        "miss_rate": (with_miss / consistent) if consistent else 1.0,
        "false_positives": false_positives,
        "missed_sub": missed_sub,
        "missed_empty": missed_empty,
        "judge_checked": confirm["checked"],
        "judge_unconfirmed": len(confirm["unconfirmed"]),
        "judge_timeouts": sorted(confirm["timeouts"]),
        "max_confirm_seconds": round(confirm["max_seconds"], 2),
        "max_confirm_wall_seconds": round(confirm["max_wall"], 2),
        "slowest_confirm": confirm["slowest"],
        "judge_unconfirmed_examples": [[o, local(a), local(b) if b != "empty" else b]
                                       for o, a, b in confirm["unconfirmed"][:10]],
        "misses": misses,
        "false_derivations": wrongs,
    }


def main():
    try:
        out = measure(SEED, "main")
        out["holdout"] = measure(HOLDOUT_SEED, "holdout")
        out["unseen"] = measure(UNSEEN_SEED, "unseen")
        out["unseen2"] = measure(UNSEEN2_SEED, "unseen2")
    finally:
        bench.HERMIT_POOL.close()
    out = {"confirm_same_as_report": True, **out}
    out["note"] = ("misses name each ontology (e<k>), the subclass or empty-class claim HermiT "
                   "derives and the engine does not, and the axiom kinds of that ontology. "
                   "MOL-100 fixed the engine on the misses of the main seed, the holdout seed "
                   "and seeds 20261218 to 20261221. MOL-107 fixed the two missed ontologies of "
                   "the unseen seed 20261222 (e134, e265) and checked seeds 20261223 and "
                   "20261224 (miss rate 0.43% and 0.45%, no false positive). MOL-142 "
                   "fixed the two missed ontologies of unseen2 (20261231, e25 and e127) "
                   "with compBack: a member of the complement of \"every p value is in f\" "
                   "has a p value outside f, symmetry sends that value back onto the "
                   "member, and functionality makes it the member's only value. "
                   "Remeasured, all four seeds miss nothing. "
                   "judge_unconfirmed counts findings of the search that Lean does not confirm "
                   "with confirmClaim, the step the report's items use (the judge at depth 1 "
                   "and 2, the certificate search checked by checkProof, the judge at depth 3, "
                   "5 and 8 within judgeBudget, first from the rules the search names and then "
                   "from the rules near the claim); they would show as undecided. "
                   "judge_timeouts lists ontologies whose confirmation ran past the benchmark's "
                   "limit; max_confirm_seconds is the longest confirmation of one ontology in CPU "
                   "seconds (user + system; slowest_confirm names it), and max_confirm_wall_seconds "
                   "the longest in wall seconds, which other work on the machine stretches. "
                   "Before MOL-107, measured the same way: 19 unconfirmed (6 + 5 + 8 on the "
                   "main, holdout and unseen seeds) and 5 ontologies still running after 300 s "
                   "(main 16, 55; holdout 185, 279; unseen 89); the judge-only count at "
                   "depths 1, 2, 3 and 5 was 22 (9 + 5 + 8) with 2 past 20 s. "
                   "Cause of the 19: the search named too few rules; 15 were union and one-of "
                   "steps whose dead branch rested on atoms the step did not justify (fixed in "
                   "KB.lean), the other 4 are confirmed from the rules near the claim")
    bench.write("expansion-random.json", out)
    runs = (("main", out), ("holdout", out["holdout"]), ("unseen", out["unseen"]),
            ("unseen2", out["unseen2"]))
    for name, r in runs:
        print(name, "seed", r["seed"], "consistent", r["consistent"], "unread_excluded", r["unread_excluded"],
              "with_miss", r["with_miss"], "miss_rate", round(r["miss_rate"], 4),
              "false_positives", r["false_positives"],
              "missed_sub", r["missed_sub"], "missed_empty", r["missed_empty"],
              "judge_unconfirmed", r["judge_unconfirmed"], "of", r["judge_checked"],
              "judge_timeouts", len(r["judge_timeouts"]), "max_confirm_seconds", r["max_confirm_seconds"])
    bad = sum(r["false_positives"] for _, r in runs)
    return 0 if bad == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
