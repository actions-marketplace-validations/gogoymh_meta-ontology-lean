"""Compare the engine's derived class hierarchy with HermiT on each ontology alone.
Usage: python diff.py <java> <dump exe> <single dir> <nt dir> name..."""
import json, os, re, subprocess, sys, time
import owlready2
JAVA, DUMP, SINGLE, NT = sys.argv[1:5]
H = os.path.join(os.path.dirname(owlready2.__file__), "hermit")
NOTHING, THING = "http://www.w3.org/2002/07/owl#Nothing", "http://www.w3.org/2002/07/owl#Thing"

def hermit(nt):
    t = time.time()
    p = subprocess.run([JAVA, "-Xmx3000M", "-cp", f"{H}:{H}/HermiT.jar", "org.semanticweb.HermiT.cli.CommandLine",
                        "-c", "-O", "-D", "-I", "file://" + nt], capture_output=True, text=True, timeout=600)
    if p.returncode != 0:
        return None, (p.stderr.strip().splitlines() or ["?"])[-1][:200], time.time() - t
    sub, eq = set(), []
    for line in p.stdout.splitlines():
        ids = re.findall(r"<([^>]+)>", line)
        ids = [i for i in ids]
        if line.startswith("SubClassOf(") and len(ids) == 2: sub.add((ids[0], ids[1]))
        elif line.startswith("EquivalentClasses("):
            names = ids + ([NOTHING] if "owl:Nothing" in line else []) + ([THING] if "owl:Thing" in line else [])
            eq.append(names)
    return (sub, eq, p.stdout), None, time.time() - t

def closure(sub, eq, classes):
    up = {}
    for a, b in sub: up.setdefault(a, set()).add(b)
    for g in eq:
        for a in g:
            for b in g:
                if a != b: up.setdefault(a, set()).add(b)
    out = set()
    for c in classes:
        seen, todo = set(), [c]
        while todo:
            x = todo.pop()
            for y in up.get(x, ()):
                if y not in seen: seen.add(y); todo.append(y)
        for y in seen:
            if y != c: out.add((c, y))
    return out

rows = []
for name in sys.argv[5:]:
    d = json.loads(subprocess.run([DUMP, f"{SINGLE}/{name}"], capture_output=True, text=True).stdout)[0]
    classes = {c for c in d["classes"] if c.startswith("http")}
    ours_unsat = set(d["unsat"])
    ours = {(a, b) for a, b in d["sub"] if a in classes and b in classes and a not in ours_unsat}
    res, err, secs = hermit(f"{NT}/{name}.nt")
    if res is None:
        rows.append({"ontology": name, "classes": len(classes), "hermit": "cannot process: " + err, "ours_sub": len(ours), "ours_unsat": len(ours_unsat)})
        print(json.dumps(rows[-1])); continue
    sub, eq, raw = res
    h_unsat = set()
    for g in eq:
        if NOTHING in g: h_unsat |= {x for x in g if x != NOTHING}
    hall = closure(sub, eq, classes)
    hs = {(a, b) for a, b in hall if a in classes and b in classes and b not in (THING, NOTHING) and a not in h_unsat}
    ours_cmp = {(a, b) for a, b in ours if a not in h_unsat}
    wrong = sorted(ours_cmp - hs)
    missed = sorted(hs - ours_cmp)
    rows.append({"ontology": name, "classes": len(classes), "hermit_seconds": round(secs, 1),
                 "ours_unsat": len(ours_unsat), "hermit_unsat": len(h_unsat & classes),
                 "unsat_ours_not_hermit": sorted(ours_unsat - h_unsat), "unsat_hermit_not_ours": sorted((h_unsat & classes) - ours_unsat),
                 "ours_sub": len(ours_cmp), "hermit_sub": len(hs), "ours_not_hermit": len(wrong), "hermit_not_ours": len(missed),
                 "wrong_examples": wrong[:5], "missed_examples": missed[:5]})
    r = rows[-1]
    print(name, "| classes", r["classes"], "| unsat ours/hermit", r["ours_unsat"], r["hermit_unsat"], "| sub ours/hermit", r["ours_sub"], r["hermit_sub"],
          "| ours not hermit", r["ours_not_hermit"], "| hermit not ours", r["hermit_not_ours"], f"| hermit {r['hermit_seconds']}s", flush=True)
json.dump(rows, open(os.path.join(os.path.dirname(SINGLE), "diff.json"), "w"), indent=1)
