"""Writes Lean files that ask the kernel to check real schema.org subclass facts.
Usage: python -I gen_lean_bench.py <schemaorg.nt> <out_dir>
"""
import sys, os
import rdflib
from rdflib import RDF, RDFS, URIRef

src, out = sys.argv[1], sys.argv[2]
g = rdflib.Graph()
g.parse(src, format="nt")
classes = sorted({s for s in g.subjects(RDF.type, RDFS.Class) if isinstance(s, URIRef)})
idx = {c: i for i, c in enumerate(classes)}
edges = sorted({(idx[a], idx[b]) for a, b in g.subject_objects(RDFS.subClassOf) if a in idx and b in idx})
thing = idx[URIRef("https://schema.org/Thing")]
dentist = idx[URIRef("https://schema.org/Dentist")]
person = idx[URIRef("https://schema.org/Person")]

# depth of every class under Thing (longest chain), to size the fuel
parents = {}
for a, b in edges:
    parents.setdefault(a, []).append(b)
def depth(c, seen=()):
    if c in seen:
        return 0
    return 1 + max([depth(p, seen + (c,)) for p in parents.get(c, [])] or [0])
maxdepth = max(depth(i) for i in range(len(classes)))
under_thing = [i for i in range(len(classes)) if i != thing and thing in
               (lambda c: (lambda f: f(f, c, set()))(lambda f, x, s: s if x in s else
                (s.add(x) or [f(f, p, s) for p in parents.get(x, [])] and s) or s))(i)]

PRELUDE = f"""/- Generated from schema.org: {len(classes)} classes, {len(edges)} subclass edges. -/
def edges : List (Nat × Nat) := [{", ".join(f"({a},{b})" for a, b in edges)}]

/-- Direct superclasses of `c`. -/
def parents (c : Nat) : List Nat := (edges.filter (fun e => e.1 == c)).map (·.2)

/-- Does `c` reach `target` by going up at most `fuel` steps? Structural recursion on `fuel`. -/
def reaches (target : Nat) : Nat → List Nat → Bool
  | 0, frontier => frontier.contains target
  | fuel + 1, frontier =>
      frontier.contains target || reaches target fuel (frontier.flatMap parents)

def subclassOf (c target : Nat) : Bool := reaches target {maxdepth + 1} [c]
"""

def write(name, body):
    with open(os.path.join(out, name), "w") as fh:
        fh.write(PRELUDE + "\n" + body + "\n")

write("One.lean", f"""set_option maxRecDepth 1000000 in
/-- Dentist is a kind of Thing (kernel-checked). -/
theorem dentist_is_thing : subclassOf {dentist} {thing} = true := by decide +kernel

set_option maxRecDepth 1000000 in
/-- Person is not a kind of Dentist (kernel-checked). -/
theorem person_is_not_dentist : subclassOf {person} {dentist} = false := by decide +kernel
#print axioms dentist_is_thing
""")

sample = under_thing[:: max(1, len(under_thing) // 100)][:100]
write("Hundred.lean", f"""def sample : List Nat := [{", ".join(map(str, sample))}]
set_option maxRecDepth 1000000 in
/-- {len(sample)} classes are each a kind of Thing (kernel-checked). -/
theorem hundred_under_thing : sample.all (fun c => subclassOf c {thing}) = true := by decide +kernel
#print axioms hundred_under_thing
""")

write("All.lean", f"""def allClasses : List Nat := [{", ".join(map(str, under_thing))}]
set_option maxRecDepth 1000000 in
/-- All {len(under_thing)} classes below Thing are a kind of Thing (kernel-checked). -/
theorem all_under_thing : allClasses.all (fun c => subclassOf c {thing}) = true := by decide +kernel
#print axioms all_under_thing
""")

write("AllNative.lean", f"""def allClasses : List Nat := [{", ".join(map(str, under_thing))}]
/-- Same statement, checked by compiled code instead of the kernel. -/
theorem all_under_thing : allClasses.all (fun c => subclassOf c {thing}) = true := by native_decide
#print axioms all_under_thing
""")

print(f"classes={len(classes)} edges={len(edges)} maxdepth={maxdepth} under_thing={len(under_thing)} sample={len(sample)}")
