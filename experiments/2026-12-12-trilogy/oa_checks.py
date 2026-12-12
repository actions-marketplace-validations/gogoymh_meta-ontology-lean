"""What Ontology Anything output carries for a mapping checker.
Usage: python -I oa_checks.py <work_dir>
<work_dir> holds groupA/ and groupB/ (each with property_graph.out, json_ld.out, turtle.out),
roundtrip.out (group B extracted with the auto-ontology-mcp export as schema) and owl.out
(group B extracted with owl-schema.ttl as schema). run.sh writes them.
"""
import sys, json, re
from collections import Counter
import rdflib
from rdflib import RDF, RDFS, OWL

W = sys.argv[1].rstrip("/") + "/"
RIGHT = {("Person", "Employee"), ("Project", "Product"), ("Organization", "Team")}


def load(path):
    return json.load(open(W + path))


print("1. Schema detail kept per output format (group B: 4 types, 3 relations, 2 constraints)")
pg = load("groupB/property_graph.out")
s = pg["schema"]
blob = json.dumps(s)
print("   property_graph: iri", sum(1 for e in s["entity_types"] if e.get("iri")), "| same_as", sum(len(e.get("same_as") or []) for e in s["entity_types"]),
      "| subclass_of", sum(1 for e in s["entity_types"] if e.get("subclass_of")), "| cardinality", sum(1 for r in s["relation_types"] if r.get("cardinality")),
      "| constraints", len(s["constraints"]), "| enum", blob.count('"enum_values": ['), "| keys", sum(1 for e in s["entity_types"] if e.get("keys")))
for fmt, parser in (("json_ld", "json-ld"), ("turtle", "turtle")):
    g = rdflib.Graph()
    g.parse(W + f"groupB/{fmt}.out", format=parser)
    as_rdf = {name: len(list(g.subject_objects(p))) for name, p in (("subClassOf", RDFS.subClassOf), ("equivalentClass", OWL.equivalentClass), ("domain", RDFS.domain), ("range", RDFS.range))}
    classes = len(set(g.subjects(RDF.type, OWL.Class)))
    in_owl_terms = [w for w in ("cardinal", "one_to_one", "irreflexive", "unique") if any(re.search(w, str(p) + (str(o) if not isinstance(o, rdflib.Literal) else ""), re.I) for _, p, o in g)]
    print(f"   {fmt}: {len(g)} triples | owl:Class {classes} | {as_rdf} | cardinality or constraints as RDF terms: {in_owl_terms or 'none'}")
    if fmt == "json_ld":
        leak = [(str(a), str(b)) for a, b in g.subject_objects(RDFS.subClassOf) if "schema.org" in str(a)]
        print("   json_ld states about a public term:", leak)

print("\n2. Does the same thing get the same id in both groups?")
ids = {}
for grp in ("groupA", "groupB"):
    g = rdflib.Graph()
    g.parse(W + f"{grp}/turtle.out", format="turtle")
    for subj, label in g.subject_objects(RDFS.label):
        ids[(grp, str(label))] = str(subj).rsplit(":", 1)[-1]
names = sorted(n for (grp, n) in ids if grp == "groupA")
print("   example:", names[0], "->", ids[("groupA", names[0])], "|", ids.get(("groupB", names[0])))
print("   same id in both groups:", sum(1 for n in names if ids.get(("groupB", n)) == ids[("groupA", n)]), "of", len(names))
print("   property_graph ids:", [e["id"] for e in load("groupA/property_graph.out")["entities"]][:3], "(per document)")

print("\n3. Key values shared between the two groups' types")


def keys(grp):
    p = load(f"{grp}/property_graph.out")
    kdef = {e["name"]: e["keys"] for e in p["schema"]["entity_types"]}
    out = {n: set() for n in kdef}
    for e in p["entities"]:
        out[e["type"]].add(tuple(e["properties"].get(k) for k in kdef[e["type"]]))
    return out


A, B = keys("groupA"), keys("groupB")
for a in A:
    print("  ", a.ljust(13), {b: f"{len(A[a] & B[b])}/{len(A[a])}" for b in B})
print("   pairs where overlap agrees with the intended mapping:", sum(1 for a in A for b in B if (len(A[a] & B[b]) > 0) == ((a, b) in RIGHT)), "of", len(A) * len(B))

print("\n4. Schema after a trip through auto-ontology-mcp (export used as --schema)")
before = {"entity types": 7, "relation types": 6, "cardinality": 3, "constraints": 2, "subclass_of": 1, "iri or same_as": 3, "enum": 1}
r = load("roundtrip.out")["schema"]
user = [e for e in r["entity_types"] if e["name"] in ("Person", "Project", "Organization", "Staff", "Employee", "Product", "Team")]
after = {"entity types": len(user), "relation types": len(r["relation_types"]), "cardinality": sum(1 for x in r["relation_types"] if x.get("cardinality")),
         "constraints": len(r["constraints"]), "subclass_of": sum(1 for e in user if e.get("subclass_of")),
         "iri or same_as": sum(1 for e in user if e.get("iri")) + sum(len(e.get("same_as") or []) for e in user),
         "enum": json.dumps(user).count('"enum_values": [')}
for k in before:
    print(f"   {k}: {before[k]} -> {after[k]}")

print("\n5. An OWL schema read by Ontology Anything (owl-schema.ttl)")
o = load("owl.out")
so = o["schema"]
text = json.dumps(o).lower()
print("   kept: classes", len(so["entity_types"]), "| subclass_of", sum(1 for e in so["entity_types"] if e.get("subclass_of")),
      "| relations", len(so["relation_types"]), "| functional as many_to_one", sum(1 for x in so["relation_types"] if x.get("cardinality") == "many_to_one"))
print("   dropped:", {w: (w.lower() not in text) for w in ("disjoint", "equivalentClass", "schema.org/Person", "inverseOf", "someValuesFrom")})
print("   warnings about the dropped rules:", o["meta"].get("warnings") or "none")
