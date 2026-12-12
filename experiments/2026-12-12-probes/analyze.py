"""Empirical probes for the meta-ontology PRD.

Usage: python -I analyze.py <data_dir> <out_json>
Reads public ontologies (untrusted data) and measures:
  1. which rule kinds real ontologies use (construct census)
  2. how many negative constraints exist (what logic can refute at all)
  3. how many classes are structurally indistinguishable (names ignored)
  4. OAEI Conference: coverage of the reference alignment, violations in it,
     and how often logic checks reject wrong mappings
"""
import sys, json, random, itertools, hashlib, os
import xml.etree.ElementTree as ET
from collections import defaultdict, Counter
import rdflib
from rdflib import RDF, RDFS, OWL, URIRef, BNode, Literal

DATA, OUT = sys.argv[1], sys.argv[2]
SDO = rdflib.Namespace("https://schema.org/")
DCAM = rdflib.Namespace("http://purl.org/dc/dcam/")
random.seed(20261212)


def load(path, fmt):
    g = rdflib.Graph()
    g.parse(path, format=fmt)
    return g


def rdf_list(g, head):
    out = []
    seen = set()
    while head and head != RDF.nil and head not in seen:
        seen.add(head)
        first = g.value(head, RDF.first)
        if first is not None:
            out.append(first)
        head = g.value(head, RDF.rest)
    return out


class Onto:
    """Sound core reading of one ontology: named classes, subsumption edges,
    disjoint pairs, property domains, existential edges."""

    def __init__(self, g, name):
        self.g, self.name = g, name
        self.classes = set()
        for t in (OWL.Class, RDFS.Class):
            for s in g.subjects(RDF.type, t):
                if isinstance(s, URIRef):
                    self.classes.add(s)
        self.props = set()
        for t in (OWL.ObjectProperty, OWL.DatatypeProperty, RDF.Property,
                  OWL.FunctionalProperty, OWL.InverseFunctionalProperty,
                  OWL.TransitiveProperty, OWL.SymmetricProperty):
            for s in g.subjects(RDF.type, t):
                if isinstance(s, URIRef):
                    self.props.add(s)
        self.sub = defaultdict(set)       # class -> direct named superclasses
        self.disj = set()                 # frozenset({a, b})
        self.domain = defaultdict(set)    # prop -> named domain classes
        self.subprop = defaultdict(set)   # prop -> direct superprops
        self.exists = defaultdict(set)    # class -> props it must have a value for
        self.census = Counter()
        self._read()

    def _named(self, x):
        return isinstance(x, URIRef)

    def _superclass_expr(self, a, expr):
        """a is a subclass of expr; record what the core can soundly use."""
        g = self.g
        if self._named(expr):
            self.sub[a].add(expr)
            self.census["subClassOf (named)"] += 1
            return
        # blank node: restriction or boolean combination
        if (expr, RDF.type, OWL.Restriction) in g:
            p = g.value(expr, OWL.onProperty)
            kinds = []
            if g.value(expr, OWL.someValuesFrom) is not None:
                kinds.append("restriction some")
                if self._named(p):
                    self.exists[a].add(p)
            if g.value(expr, OWL.allValuesFrom) is not None:
                kinds.append("restriction all")
            if g.value(expr, OWL.hasValue) is not None:
                kinds.append("restriction hasValue")
                if self._named(p):
                    self.exists[a].add(p)
            for q in (OWL.cardinality, OWL.minCardinality, OWL.maxCardinality,
                      OWL.qualifiedCardinality, OWL.minQualifiedCardinality,
                      OWL.maxQualifiedCardinality):
                v = g.value(expr, q)
                if v is not None:
                    kinds.append("restriction cardinality")
                    try:
                        n = int(v)
                    except Exception:
                        n = 0
                    if n >= 1 and q in (OWL.cardinality, OWL.minCardinality,
                                        OWL.qualifiedCardinality,
                                        OWL.minQualifiedCardinality) and self._named(p):
                        self.exists[a].add(p)
            for k in kinds or ["restriction other"]:
                self.census[k] += 1
            return
        inter = g.value(expr, OWL.intersectionOf)
        if inter is not None:
            self.census["intersectionOf"] += 1
            for m in rdf_list(g, inter):
                self._superclass_expr(a, m)
            return
        if g.value(expr, OWL.unionOf) is not None:
            self.census["unionOf"] += 1
            return
        if g.value(expr, OWL.complementOf) is not None:
            self.census["complementOf"] += 1
            return
        if g.value(expr, OWL.oneOf) is not None:
            self.census["oneOf"] += 1
            return
        self.census["other class expression"] += 1

    def _read(self):
        g = self.g
        for a, b in g.subject_objects(RDFS.subClassOf):
            if self._named(a):
                self._superclass_expr(a, b)
        for a, b in g.subject_objects(OWL.equivalentClass):
            if self._named(a) and self._named(b):
                self.sub[a].add(b)
                self.sub[b].add(a)
                self.census["equivalentClass (named)"] += 1
            elif self._named(a):
                self.census["equivalentClass (expression)"] += 1
                self._superclass_expr(a, b)   # a is below the expression
        for a, b in g.subject_objects(OWL.disjointWith):
            if self._named(a) and self._named(b):
                self.disj.add(frozenset((a, b)))
                self.census["disjointWith"] += 1
        for s in g.subjects(RDF.type, OWL.AllDisjointClasses):
            ms = [m for m in rdf_list(g, g.value(s, OWL.members)) if self._named(m)]
            for a, b in itertools.combinations(ms, 2):
                self.disj.add(frozenset((a, b)))
            self.census["AllDisjointClasses"] += 1
        for p, d in g.subject_objects(RDFS.domain):
            if self._named(d):
                self.domain[p].add(d)
                self.census["domain (named)"] += 1
            else:
                self.census["domain (expression)"] += 1
        for p, d in g.subject_objects(RDFS.range):
            self.census["range (named)" if self._named(d) else "range (expression)"] += 1
        for p, q in g.subject_objects(RDFS.subPropertyOf):
            if self._named(p) and self._named(q):
                self.subprop[p].add(q)
            self.census["subPropertyOf"] += 1
        for pred, label in ((OWL.inverseOf, "inverseOf"),
                            (OWL.equivalentProperty, "equivalentProperty"),
                            (SDO.domainIncludes, "schema domainIncludes"),
                            (SDO.rangeIncludes, "schema rangeIncludes"),
                            (DCAM.domainIncludes, "dcam domainIncludes"),
                            (DCAM.rangeIncludes, "dcam rangeIncludes")):
            n = len(list(g.subject_objects(pred)))
            if n:
                self.census[label] += n
        for t, label in ((OWL.FunctionalProperty, "FunctionalProperty"),
                         (OWL.InverseFunctionalProperty, "InverseFunctionalProperty"),
                         (OWL.TransitiveProperty, "TransitiveProperty"),
                         (OWL.SymmetricProperty, "SymmetricProperty")):
            n = len(list(g.subjects(RDF.type, t)))
            if n:
                self.census[label] += n


CORE = {"subClassOf (named)", "equivalentClass (named)", "disjointWith",
        "AllDisjointClasses", "domain (named)", "range (named)", "subPropertyOf",
        "equivalentProperty"}


class Merge:
    """Union of ontologies plus bridge equivalences; closure-based checks."""

    def __init__(self, ontos, class_bridges=(), prop_bridges=()):
        self.sub = defaultdict(set)
        self.disj = set()
        self.domain = defaultdict(set)
        self.subprop = defaultdict(set)
        self.exists = defaultdict(set)
        self.classes = set()
        for o in ontos:
            self.classes |= o.classes
            for a, bs in o.sub.items():
                self.sub[a] |= bs
            self.disj |= o.disj
            for p, ds in o.domain.items():
                self.domain[p] |= ds
            for p, qs in o.subprop.items():
                self.subprop[p] |= qs
            for a, ps in o.exists.items():
                self.exists[a] |= ps
        for a, b in class_bridges:
            self.sub[a].add(b)
            self.sub[b].add(a)
        for p, q in prop_bridges:
            self.subprop[p].add(q)
            self.subprop[q].add(p)
        # a class that must have a value for p lies in every domain of p and of p's superprops
        for a, ps in self.exists.items():
            for p in ps:
                for q in self._up(self.subprop, p):
                    self.sub[a] |= self.domain.get(q, set())
        self._reach = {}

    @staticmethod
    def _up(edges, start):
        seen, stack = {start}, [start]
        while stack:
            x = stack.pop()
            for y in edges.get(x, ()):
                if y not in seen:
                    seen.add(y)
                    stack.append(y)
        return seen

    def reach(self, a):
        r = self._reach.get(a)
        if r is None:
            r = self._up(self.sub, a)
            self._reach[a] = r
        return r

    def unsat(self):
        out = set()
        for c in self.classes:
            r = self.reach(c)
            for d in self.disj:
                x, y = tuple(d) if len(d) == 2 else (next(iter(d)),) * 2
                if x in r and y in r:
                    out.add(c)
                    break
        return out

    def subsumptions_within(self, classes):
        out = set()
        for a in classes:
            r = self.reach(a)
            for b in r:
                if b != a and b in classes:
                    out.add((a, b))
        return out


def violations(o1, o2, cb, pb):
    """New unsatisfiable classes and new within-ontology subsumptions caused by bridges."""
    m = Merge([o1, o2], cb, pb)
    base1, base2 = Merge([o1]), Merge([o2])
    new_unsat = m.unsat() - base1.unsat() - base2.unsat()
    s1 = m.subsumptions_within(o1.classes) - base1.subsumptions_within(o1.classes)
    s2 = m.subsumptions_within(o2.classes) - base2.subsumptions_within(o2.classes)
    return frozenset(("unsat", c) for c in new_unsat), frozenset(
        [("sub1",) + p for p in s1] + [("sub2",) + p for p in s2])


def read_alignment(path):
    ns = "{http://knowledgeweb.semanticweb.org/heterogeneity/alignment}"
    rdfns = "{http://www.w3.org/1999/02/22-rdf-syntax-ns#}"
    if os.path.getsize(path) > 2_000_000:
        raise ValueError("alignment file too large")
    cells = []
    for cell in ET.parse(path).getroot().iter(ns + "Cell"):
        e1 = cell.find(ns + "entity1").get(rdfns + "resource")
        e2 = cell.find(ns + "entity2").get(rdfns + "resource")
        rel = (cell.find(ns + "relation").text or "").strip()
        cells.append((URIRef(e1), URIRef(e2), rel))
    return cells


def wl_indistinguishable(o):
    """1-WL colour refinement over schema triples, names ignored.
    Returns (#named classes sharing a colour with another class, #classes)."""
    g = o.g
    preds = {RDFS.subClassOf, OWL.equivalentClass, OWL.disjointWith, RDFS.domain, RDFS.range,
             RDFS.subPropertyOf, OWL.inverseOf, OWL.onProperty, OWL.someValuesFrom,
             OWL.allValuesFrom, OWL.hasValue, OWL.unionOf, OWL.intersectionOf, OWL.complementOf,
             OWL.oneOf, OWL.members, RDF.first, RDF.rest, OWL.cardinality, OWL.minCardinality,
             OWL.maxCardinality, OWL.equivalentProperty, SDO.domainIncludes, SDO.rangeIncludes,
             DCAM.domainIncludes, DCAM.rangeIncludes, OWL.qualifiedCardinality, OWL.onClass}
    meta = {OWL.Class, RDFS.Class, OWL.ObjectProperty, OWL.DatatypeProperty, RDF.Property,
            OWL.FunctionalProperty, OWL.InverseFunctionalProperty, OWL.TransitiveProperty,
            OWL.SymmetricProperty, OWL.Restriction, OWL.AllDisjointClasses}
    nbr = defaultdict(list)
    nodes = set()
    for s, p, x in g:
        if p in preds:
            nodes.add(s)
            nodes.add(x)
            nbr[s].append((str(p), "o", x))
            nbr[x].append((str(p), "i", s))
    nodes |= o.classes
    def init(n):
        if isinstance(n, Literal):
            return "lit:" + str(n)
        kinds = sorted(str(t) for t in g.objects(n, RDF.type) if t in meta)
        return ("b" if isinstance(n, BNode) else "u") + "|" + ",".join(kinds)
    col = {n: init(n) for n in nodes}
    count = len(set(col.values()))
    for _ in range(50):
        new = {}
        for n in nodes:
            sig = sorted((p, d, col[m]) for p, d, m in nbr[n])
            new[n] = hashlib.sha1(repr((col[n], sig)).encode()).hexdigest()
        col = new
        c2 = len(set(col.values()))
        if c2 == count:
            break
        count = c2
    cnt = Counter(col[c] for c in o.classes)
    return sum(1 for c in o.classes if cnt[col[c]] > 1), len(o.classes)


def twins(o):
    """Classes whose direct schema neighbourhood is identical to another class's:
    swapping two such classes is an exact automorphism of the schema graph."""
    g = o.g
    preds = [RDFS.subClassOf, OWL.equivalentClass, OWL.disjointWith, RDFS.domain, RDFS.range,
             SDO.domainIncludes, SDO.rangeIncludes, DCAM.domainIncludes, DCAM.rangeIncludes,
             OWL.someValuesFrom, OWL.allValuesFrom, OWL.onClass, RDF.first, RDF.type]
    sig = {}
    for c in o.classes:
        out = set()
        for p in preds:
            for x in g.objects(c, p):
                out.add((str(p), "o", str(x) if not isinstance(x, BNode) else "_bnode"))
            if p != RDF.type:
                for s in g.subjects(p, c):
                    out.add((str(p), "i", str(s) if not isinstance(s, BNode) else "_bnode"))
        # a class that is the subject or filler of an anonymous expression is not a clean twin
        sig[c] = frozenset(out) if not any(v == "_bnode" for _, _, v in out) else None
    cnt = Counter(s for s in sig.values() if s is not None)
    return sum(1 for c in o.classes if sig[c] is not None and cnt[sig[c]] > 1), len(o.classes)


result = {}

# ---------- 1-3: census, negative constraints, structural indistinguishability ----------
files = [("FOAF", f"{DATA}/foaf/foaf.rdf", "xml"),
         ("schema.org", f"{DATA}/schemaorg/schemaorg.nt", "nt"),
         ("DCMI Terms", f"{DATA}/dcterms/dcterms.ttl", "turtle")]
conf_names = ["cmt", "Conference", "confOf", "edas", "ekaw", "iasted", "sigkdd"]
others = ["MyReview", "linklings", "PCS", "paperdyne", "OpenConf", "crs_dr", "MICRO", "confious", "Cocus"]
for n in conf_names + others:
    files.append((f"conf:{n}", f"{DATA}/oaei/onto/{n}.owl", "xml"))

ontos = {}
rows = []
for name, path, fmt in files:
    try:
        o = Onto(load(path, fmt), name)
    except Exception as e:
        rows.append({"name": name, "error": str(e)[:120]})
        continue
    ontos[name] = o
    total = sum(o.census.values())
    core = sum(v for k, v in o.census.items() if k in CORE)
    wl, ncls = wl_indistinguishable(o)
    tw, _ = twins(o)
    rows.append({"name": name, "classes": len(o.classes), "props": len(o.props),
                 "rules": total, "core_rules": core,
                 "core_share": round(core / total, 3) if total else None,
                 "disjoint_pairs": len(o.disj),
                 "unsat_alone": len(Merge([o]).unsat()),
                 "wl_indistinguishable": wl, "wl_share": round(wl / ncls, 3) if ncls else None,
                 "twins": tw, "twin_share": round(tw / ncls, 3) if ncls else None,
                 "census": dict(o.census.most_common())})
result["ontologies"] = rows

# schema.org: enumeration members that are instances of a domain class (instance/class mixing)
g = ontos["schema.org"].g
sdo_classes = ontos["schema.org"].classes
members = {s for s, t in g.subject_objects(RDF.type) if t in sdo_classes and isinstance(s, URIRef)}
result["schemaorg_meta"] = {
    "instances_of_domain_classes": len(members),
    "also_declared_as_class": len(members & sdo_classes),
    "properties_with_multiple_domainIncludes": sum(
        1 for p in set(g.subjects(SDO.domainIncludes, None))
        if len(list(g.objects(p, SDO.domainIncludes))) > 1),
    "properties_total": len(set(g.subjects(RDF.type, RDF.Property))),
}

# cross-vocabulary declarations inside FOAF / DCMI / schema.org
cross = {}
for name in ("FOAF", "schema.org", "DCMI Terms"):
    o = ontos[name]
    own = Counter(str(c).rsplit("/", 1)[0].rsplit("#", 1)[0] for c in o.classes).most_common(1)[0][0]
    out = []
    for pred in (OWL.equivalentClass, OWL.equivalentProperty, RDFS.subClassOf, RDFS.subPropertyOf):
        for s, x in o.g.subject_objects(pred):
            if isinstance(s, URIRef) and isinstance(x, URIRef) and str(s).startswith(own) and not str(x).startswith(own):
                out.append((pred.split("#")[-1], str(s), str(x)))
    cross[name] = {"count": len(out), "sample": sorted(out)[:12]}
result["cross_vocabulary_declarations"] = cross

# ---------- 4: OAEI Conference ----------
C = {n: ontos[f"conf:{n}"] for n in conf_names}
key = {"cmt": "cmt", "conference": "Conference", "confof": "confOf", "edas": "edas",
       "ekaw": "ekaw", "iasted": "iasted", "sigkdd": "sigkdd"}
pairs = []
agg = Counter()
rel_types = Counter()
kind_types = Counter()
exp = defaultdict(lambda: [0, 0])   # label -> [flagged, total]

def flagged(o1, o2, base_cb, pb, extra, base_v=None):
    if base_v is None:
        base_v = violations(o1, o2, base_cb, pb)
    v = violations(o1, o2, list(base_cb) + [extra], pb)
    return bool((v[0] - base_v[0]) or (v[1] - base_v[1])), bool(v[0] - base_v[0])

for fn in sorted(os.listdir(f"{DATA}/oaei/ref")):
    a, b = fn[:-4].split("-")
    o1, o2 = C[key[a.lower()]], C[key[b.lower()]]
    cells = read_alignment(f"{DATA}/oaei/ref/{fn}")
    cb, pb = [], []
    for e1, e2, rel in cells:
        rel_types[rel] += 1
        if e1 in o1.classes and e2 in o2.classes:
            cb.append((e1, e2)); kind_types["class-class"] += 1
        elif e1 in o1.props and e2 in o2.props:
            pb.append((e1, e2)); kind_types["property-property"] += 1
        else:
            kind_types["other/mixed"] += 1
    un, cons = violations(o1, o2, cb, pb)
    equiv_viol = sum(1 for v in cons if (v[0], v[2], v[1]) in cons) // 2
    cov1 = len({x for x, _ in cb}) / len(o1.classes)
    cov2 = len({y for _, y in cb}) / len(o2.classes)
    pairs.append({"pair": fn[:-4], "class_maps": len(cb), "prop_maps": len(pb),
                  "coverage_o1": round(cov1, 3), "coverage_o2": round(cov2, 3),
                  "new_unsat_classes": len(un), "new_subsumptions": len(cons),
                  "new_equivalences": equiv_viol})
    agg["class_maps"] += len(cb); agg["prop_maps"] += len(pb)
    agg["new_unsat"] += len(un); agg["new_subs"] += len(cons); agg["new_equiv"] += equiv_viol
    agg["pairs_with_unsat"] += bool(un); agg["pairs_with_subs"] += bool(cons)
    agg["o1_classes"] += len(o1.classes); agg["o2_classes"] += len(o2.classes)
    agg["o1_mapped"] += len({x for x, _ in cb}); agg["o2_mapped"] += len({y for _, y in cb})

    true = set(cb)
    c1, c2 = sorted(o1.classes), sorted(o2.classes)
    base_v_full = violations(o1, o2, cb, pb)
    # (a) random wrong mapping added on top of the full reference
    for _ in range(60):
        w = (random.choice(c1), random.choice(c2))
        if w in true:
            continue
        f, _u = flagged(o1, o2, cb, pb, w, base_v_full)
        exp["random wrong, all reference maps trusted"][0] += f
        exp["random wrong, all reference maps trusted"][1] += 1
    # (b) random wrong mapping alone (cold start: nothing trusted yet)
    base_v_empty = violations(o1, o2, [], [])
    for _ in range(60):
        w = (random.choice(c1), random.choice(c2))
        if w in true:
            continue
        f, _u = flagged(o1, o2, [], [], w, base_v_empty)
        exp["random wrong, nothing trusted (cold start)"][0] += f
        exp["random wrong, nothing trusted (cold start)"][1] += 1
    # (c) half of the reference trusted
    for _ in range(60):
        half = [m for m in cb if random.random() < 0.5]
        w = (random.choice(c1), random.choice(c2))
        if w in true:
            continue
        f, _u = flagged(o1, o2, half, pb, w)
        exp["random wrong, half of reference trusted"][0] += f
        exp["random wrong, half of reference trusted"][1] += 1
    # (d) near misses: replace a true map by its target's parent / child / sibling
    children2 = defaultdict(set)
    for x, ps in o2.sub.items():
        for p in ps:
            if x in o2.classes and p in o2.classes:
                children2[p].add(x)
    for (x, y) in cb:
        rest = [m for m in cb if m != (x, y)]
        bv = violations(o1, o2, rest, pb)
        f, _u = flagged(o1, o2, rest, pb, (x, y), bv)
        exp["true mapping (control, should NOT be flagged)"][0] += f
        exp["true mapping (control, should NOT be flagged)"][1] += 1
        parents = [p for p in o2.sub.get(y, ()) if p in o2.classes and y not in o2.sub.get(p, ())]
        kids = sorted(children2.get(y, ()))
        sibs = sorted({s for p in parents for s in children2.get(p, ()) if s != y})
        for label, cands in (("near miss: parent of the true target", parents),
                             ("near miss: child of the true target", kids),
                             ("near miss: sibling of the true target", sibs)):
            for w in cands[:5]:
                if (x, w) in true:
                    continue
                f, _u = flagged(o1, o2, rest, pb, (x, w), bv)
                exp[label][0] += f
                exp[label][1] += 1

result["oaei_conference"] = {
    "pairs": pairs,
    "totals": dict(agg),
    "relation_symbols": dict(rel_types),
    "correspondence_kinds": dict(kind_types),
    "mean_class_coverage": round((agg["o1_mapped"] + agg["o2_mapped"]) / (agg["o1_classes"] + agg["o2_classes"]), 3),
    "wrong_mapping_rejection": {k: {"flagged": v[0], "total": v[1],
                                    "rate": round(v[0] / v[1], 3) if v[1] else None}
                                for k, v in exp.items()},
}

with open(OUT, "w") as fh:
    json.dump(result, fh, indent=1, ensure_ascii=False)

print("name | classes | props | rules | core% | disjoint | WL-indist% | twins%")
for r in rows:
    if "error" in r:
        print(r["name"], "ERROR", r["error"]); continue
    print(f'{r["name"]:16} | {r["classes"]:4} | {r["props"]:4} | {r["rules"]:5} | '
          f'{(r["core_share"] or 0)*100:5.1f} | {r["disjoint_pairs"]:4} | '
          f'{(r["wl_share"] or 0)*100:5.1f} | {(r["twin_share"] or 0)*100:5.1f}')
print("\nschema.org meta:", result["schemaorg_meta"])
print("\ncross-vocabulary declarations:")
for k, v in cross.items():
    print(" ", k, v["count"])
    for s in v["sample"][:8]:
        print("    ", s)
oc = result["oaei_conference"]
print("\nOAEI Conference totals:", oc["totals"])
print("relation symbols:", oc["relation_symbols"], "| kinds:", oc["correspondence_kinds"])
print("mean class coverage by reference alignment:", oc["mean_class_coverage"])
print("\npair | class maps | cov1 | cov2 | new unsat | new subs | new equiv")
for p in pairs:
    print(f'{p["pair"]:20} | {p["class_maps"]:3} | {p["coverage_o1"]:.2f} | {p["coverage_o2"]:.2f} | '
          f'{p["new_unsat_classes"]:3} | {p["new_subsumptions"]:4} | {p["new_equivalences"]:3}')
print("\nwrong-mapping rejection by logic checks:")
for k, v in oc["wrong_mapping_rejection"].items():
    print(f'  {k:52} {v["flagged"]:5}/{v["total"]:5} = {v["rate"]}')
