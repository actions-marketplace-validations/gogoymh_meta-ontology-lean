"""Small facts for the write-up and compact ontology summaries for an AI matcher.
Usage: python -I summarize.py <data_dir> <out_dir>
"""
import sys, os, json, re
from collections import Counter, defaultdict
import rdflib
from rdflib import RDF, RDFS, OWL, URIRef, BNode

DATA, OUT = sys.argv[1], sys.argv[2]
os.makedirs(OUT, exist_ok=True)
SDO = rdflib.Namespace("https://schema.org/")

res = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "results.json")))
agg = Counter()
for r in res["ontologies"]:
    if r["name"].startswith("conf:"):
        agg.update(r["census"])
tot = sum(agg.values())
print("conference ontologies (16), rule kinds:")
for k, v in agg.most_common():
    print(f"  {k:32} {v:5} {v / tot * 100:5.1f}%")
for n in ("schema.org", "FOAF", "DCMI Terms"):
    r = next(x for x in res["ontologies"] if x["name"] == n)
    print(n, r["census"])

g = rdflib.Graph(); g.parse(f"{DATA}/schemaorg/schemaorg.nt", format="nt")
for p in (SDO.spatial, SDO.spatialCoverage):
    print(p, [(str(a).split("#")[-1].split("/")[-1], str(b)) for a, b in g.predicate_objects(p)
              if a not in (RDFS.comment, RDFS.label)])
f = rdflib.Graph(); f.parse(f"{DATA}/foaf/foaf.rdf", format="xml")
print("FOAF disjoint:", sorted((str(a).split("/")[-1], str(b).split("/")[-1]) for a, b in f.subject_objects(OWL.disjointWith)))


def local(x):
    return re.split(r"[#/]", str(x))[-1]


def summary(path):
    g = rdflib.Graph(); g.parse(path, format="xml")
    lines = []
    classes = sorted({s for s in g.subjects(RDF.type, OWL.Class) if isinstance(s, URIRef)}, key=str)
    lines.append("CLASSES (name; parents; comment)")
    for c in classes:
        parents = sorted(local(p) for p in g.objects(c, RDFS.subClassOf) if isinstance(p, URIRef))
        comment = " ".join(str(x) for x in g.objects(c, RDFS.comment))[:160]
        lines.append(f"- {local(c)}; parents: {', '.join(parents) or '-'}" + (f"; {comment}" if comment else ""))
    lines.append("PROPERTIES (name; domain -> range)")
    props = sorted({s for t in (OWL.ObjectProperty, OWL.DatatypeProperty) for s in g.subjects(RDF.type, t)
                    if isinstance(s, URIRef)}, key=str)
    for p in props:
        d = sorted(local(x) for x in g.objects(p, RDFS.domain) if isinstance(x, URIRef))
        r = sorted(local(x) for x in g.objects(p, RDFS.range) if isinstance(x, URIRef))
        lines.append(f"- {local(p)}; {', '.join(d) or '?'} -> {', '.join(r) or '?'}")
    return "\n".join(lines), len(classes)


for name in ("cmt", "confOf", "Conference", "ekaw", "edas", "iasted", "sigkdd"):
    text, n = summary(f"{DATA}/oaei/onto/{name}.owl")
    with open(os.path.join(OUT, f"{name}.txt"), "w") as fh:
        fh.write(text + "\n")
    print(f"summary {name}: {n} classes, {len(text)} chars")
