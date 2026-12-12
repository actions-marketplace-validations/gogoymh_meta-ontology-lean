"""Converts the OAEI Conference ontologies (RDF/XML) to N-Triples and writes
compact summaries for the AI matcher. meta-ontology reads RDF/XML itself now;
the N-Triples copies keep the OAEI measurements as they were made.

Usage: python -I prepare.py <bench/data>
Writes <bench/data>/oaei/nt/<name>.nt and <bench/data>/summaries/<name>.txt
"""
import os, re, sys
import rdflib
from rdflib import RDF, RDFS, OWL, URIRef

DATA = sys.argv[1]
NAMES = ["cmt", "Conference", "confOf", "edas", "ekaw", "iasted", "sigkdd"]
os.makedirs(f"{DATA}/oaei/nt", exist_ok=True)
os.makedirs(f"{DATA}/summaries", exist_ok=True)


def local(x):
    return re.split(r"[#/]", str(x))[-1]


def skolem(g):
    """Blank nodes get stable labels so the N-Triples output is deterministic."""
    out = rdflib.Graph()
    ids = {}
    def term(t):
        if isinstance(t, rdflib.BNode):
            if t not in ids:
                ids[t] = rdflib.BNode(f"b{len(ids)}")
            return ids[t]
        return t
    for s, p, o in sorted(g, key=lambda t: (isinstance(t[0], rdflib.BNode), str(t[0]), str(t[1]), str(t[2]))):
        out.add((term(s), p, term(o)))
    return out


for name in NAMES:
    g = rdflib.Graph()
    g.parse(f"{DATA}/oaei/onto/{name}.owl", format="xml")
    lines = sorted(set(skolem(g).serialize(format="nt").splitlines()))
    with open(f"{DATA}/oaei/nt/{name}.nt", "w") as fh:
        fh.write("\n".join(l for l in lines if l.strip()) + "\n")
    s = ["CLASSES (name; parents; comment)"]
    for c in sorted({x for x in g.subjects(RDF.type, OWL.Class) if isinstance(x, URIRef)}, key=str):
        parents = sorted(local(p) for p in g.objects(c, RDFS.subClassOf) if isinstance(p, URIRef))
        label = " ".join(str(x) for x in g.objects(c, RDFS.label))
        comment = " ".join(str(x) for x in g.objects(c, RDFS.comment))[:160]
        extra = "; ".join(x for x in (label and f"label: {label}", comment) if x)
        s.append(f"- {local(c)}; parents: {', '.join(parents) or '-'}" + (f"; {extra}" if extra else ""))
    s.append("PROPERTIES (name; domain -> range)")
    for p in sorted({x for t in (OWL.ObjectProperty, OWL.DatatypeProperty) for x in g.subjects(RDF.type, t)
                     if isinstance(x, URIRef)}, key=str):
        d = sorted(local(x) for x in g.objects(p, RDFS.domain) if isinstance(x, URIRef))
        r = sorted(local(x) for x in g.objects(p, RDFS.range) if isinstance(x, URIRef))
        s.append(f"- {local(p)}; {', '.join(d) or '?'} -> {', '.join(r) or '?'}")
    with open(f"{DATA}/summaries/{name}.txt", "w") as fh:
        fh.write("\n".join(s) + "\n")
    print(f"prepare: {name}: {len(lines)} triples")
