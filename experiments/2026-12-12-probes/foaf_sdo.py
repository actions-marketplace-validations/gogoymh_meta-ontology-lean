"""FOAF + schema.org merged under FOAF's own declarations, then with same-name candidates.
Usage: python -I foaf_sdo.py <data_dir>
"""
import sys, os, io, contextlib, re
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
DATA = sys.argv[1]
sys.argv = [sys.argv[0], DATA, os.path.join(HERE, "results.json")]
with contextlib.redirect_stdout(io.StringIO()):
    import analyze as A
from rdflib import URIRef, OWL

foaf, sdo = A.ontos["FOAF"], A.ontos["schema.org"]
F = "http://xmlns.com/foaf/0.1/"
S = "https://schema.org/"
def loc(x):
    return re.split(r"[#/]", str(x))[-1]

declared = []
for s, x in foaf.g.subject_objects(OWL.equivalentClass):
    if str(x).startswith("http://schema.org/"):
        declared.append((s, URIRef(str(x).replace("http://", "https://"))))
print("FOAF-declared class bridges (http->https):", [(loc(a), loc(b)) for a, b in declared])
print("bridge targets exist in schema.org:", [b in sdo.classes for _, b in declared])

def report(label, bridges):
    un, cons = A.violations(foaf, sdo, bridges, [])
    print(f"\n[{label}] bridges={len(bridges)}")
    print("  new unsatisfiable classes:", len(un), sorted(loc(c) for _, c in un)[:25])
    s1 = sorted((loc(a), loc(b)) for t, a, b in cons if t == "sub1")
    s2 = sorted((loc(a), loc(b)) for t, a, b in cons if t == "sub2")
    print("  new subsumptions inside FOAF:", len(s1), s1[:12])
    print("  new subsumptions inside schema.org:", len(s2), s2[:12])

report("FOAF's own declarations only", declared)
same = [(c, URIRef(S + loc(c))) for c in foaf.classes if URIRef(S + loc(c)) in sdo.classes]
print("\nsame-name classes:", sorted(loc(a) for a, _ in same))
report("declarations + same-name candidates", sorted(set(declared) | set(same)))
org = (URIRef(F + "Organization"), URIRef(S + "Organization"))
report("declarations + Organization = Organization", declared + [org])

# which schema.org classes sit under two classes that FOAF's rules would make disjoint?
m = A.Merge([sdo])
both = lambda x, y: sorted(loc(c) for c in sdo.classes if URIRef(S + x) in m.reach(c) and URIRef(S + y) in m.reach(c))
for x, y in (("Person", "Organization"), ("CreativeWork", "Organization"), ("CreativeWork", "Project"), ("Person", "Project")):
    print(f"schema.org classes under both {x} and {y}:", both(x, y)[:15])
