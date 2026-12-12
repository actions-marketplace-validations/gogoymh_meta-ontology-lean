"""RDF/XML or Turtle -> deterministic N-Triples (the conversion step the PRD allows)."""
import sys, time, rdflib
src, dst = sys.argv[1], sys.argv[2]
fmt = "turtle" if src.endswith(".ttl") else "xml"
t = time.time()
g = rdflib.Graph(); g.parse(src, format=fmt)
ids = {}
def term(x):
    if isinstance(x, rdflib.BNode):
        ids.setdefault(x, rdflib.BNode(f"b{len(ids)}")); return ids[x]
    return x
out = rdflib.Graph()
for s, p, o in sorted(g, key=lambda t: (isinstance(t[0], rdflib.BNode), str(t[0]), str(t[1]), str(t[2]))):
    out.add((term(s), p, term(o)))
lines = sorted(set(out.serialize(format="nt").splitlines()))
open(dst, "w").write("\n".join(l for l in lines if l.strip()) + "\n")
print(f"{src.rsplit('/',1)[-1]}: {len(lines)} triples in {time.time()-t:.1f}s")
