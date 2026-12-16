#!/usr/bin/env python3
"""300 random OWL ontologies (seed 20261216) against HermiT.

Not part of scripts/bench.sh or bench/run.py ALL_STEPS. Reads each ontology
with bench-tool classes (the KB) and classifies the same N-Triples with the
resident HermiT JVM. Ontologies with an unread axiom are counted in
unread_excluded and left out of the miss rate. A derivation HermiT does not
have is a false positive on those ontologies too.

Writes bench/results/expansion-random.json.
"""
import json
import os
import random
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import run as bench

SEED = 20261216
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
    for kind in kinds:
        a, b = rnd.sample(classes, 2)
        p = rnd.choice(card_props if kind in ("maxc", "minc", "equiv_max") else (other_props or props))
        q = rnd.choice(other_props or props)
        blank = "_:b%d" % bid[0]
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
    return "\n".join(lines) + "\n", classes


def hermit_of(path):
    try:
        return bench.HERMIT_POOL.classify(path)
    except RuntimeError as err:
        return {"consistent": False, "sub": [], "eq": [], "unsat": [], "error": str(err)[:240]}


def main():
    rnd = random.Random(SEED)
    tmp = tempfile.mkdtemp(prefix="expansion-random-")
    ws = os.path.join(tmp, "ws")
    bodies = []
    try:
        for k in range(N):
            body, _ = one_ontology(rnd, k)
            bodies.append(body)
            folder = os.path.join(ws, "ontologies", "e%d" % k)
            os.makedirs(folder)
            open(os.path.join(folder, "o.nt"), "w").write(body)
            open(os.path.join(tmp, "e%d.nt" % k), "w").write(body)
        facts = json.loads(bench.run_bt("classes", ws))
        by_name = {row["name"]: row for row in facts}

        def one(k):
            return k, hermit_of(os.path.join(tmp, "e%d.nt" % k))

        hermit = [None] * N
        workers = min(4, N)
        with ThreadPoolExecutor(max_workers=workers) as ex:
            for k, d in ex.map(one, range(N)):
                hermit[k] = d

        consistent = unread_excluded = with_miss = 0
        false_positives = missed_sub = missed_empty = 0
        examples = []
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
            if unread:
                unread_excluded += 1
            if h.get("consistent") and not unread:
                consistent += 1
                missed_sub += len(missed)
                missed_empty += len(miss_empty)
                if missed or miss_empty:
                    with_miss += 1
                    if len(examples) < 8:
                        examples.append({"ontology": k, "missed_sub": sorted(missed)[:4],
                                         "missed_empty": sorted(miss_empty)[:4],
                                         "wrong": sorted(wrong)[:4]})
            if (wrong or fp_empty) and len(examples) < 12:
                examples.append({"ontology": k, "false_sub": sorted(wrong)[:4],
                                 "false_empty": sorted(fp_empty)[:4], "unread": unread})
        miss_rate = (with_miss / consistent) if consistent else 1.0
        out = {
            "seed": SEED,
            "ontologies": N,
            "consistent": consistent,
            "unread_excluded": unread_excluded,
            "with_miss": with_miss,
            "miss_rate": miss_rate,
            "false_positives": false_positives,
            "missed_sub": missed_sub,
            "missed_empty": missed_empty,
        }
        dest = os.path.join(bench.RES, "expansion-random.json")
        json.dump(out, open(dest, "w"), indent=1, sort_keys=True)
        open(dest, "a").write("\n")
        print("consistent", consistent, "unread_excluded", unread_excluded,
              "with_miss", with_miss, "miss_rate", round(miss_rate, 4),
              "false_positives", false_positives,
              "missed_sub", missed_sub, "missed_empty", missed_empty)
        if examples:
            print(json.dumps(examples, indent=1)[:4000])
        dump = []
        for k in range(N):
            row = by_name["e%d" % k]
            h = hermit[k]
            if not (h.get("consistent") and not row["unread"]):
                continue
            classes = set(row["classes"])
            ours_unsat = set(row["unsat"])
            h_unsat = set()
            for g in h["eq"]:
                if bench.OWL_NOTHING in g:
                    h_unsat |= {x for x in g if x != bench.OWL_NOTHING}
            hs = {(a, b) for a, b in bench.closure(h["sub"], h["eq"], classes)
                  if a in classes and b in classes and b not in (bench.OWL_THING, bench.OWL_NOTHING)
                  and a not in h_unsat}
            ours = {(a, b) for a, b in row["sub"] if a in classes and b in classes and a not in ours_unsat}
            ours_cmp = {p for p in ours if p[0] not in h_unsat}
            missed = sorted(hs - ours_cmp)
            miss_empty = sorted((h_unsat & classes) - ours_unsat)
            if missed or miss_empty:
                dump.append({"k": k, "missed_sub": missed, "missed_empty": miss_empty,
                             "nt": bodies[k]})
        json.dump(dump, open("/tmp/mol-misses.json", "w"))
        return 0 if false_positives == 0 else 1
    finally:
        bench.HERMIT_POOL.close()
        shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    sys.exit(main())
