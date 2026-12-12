"""For each wrong rule alone: does it break the ontology for HermiT, and for the Lean judge?
Usage: python oracle.py <java> <meta-ontology> <terms> <nt dir> <work> <repair.json> <out.json> <seeds>"""
import json, os, re, subprocess, sys
from multiprocessing import Pool
import owlready2
JAVA, EXE, TERMS, NT, WORK, ROWS, OUT = sys.argv[1:8]
SEEDS = int(sys.argv[8])
WORK = os.path.abspath(WORK)
H = os.path.join(os.path.dirname(owlready2.__file__), "hermit")
XSD = "http://www.w3.org/2001/XMLSchema#"
BAD = ("date", "time", "duration", "gYear", "gYearMonth", "gMonth", "gDay", "gMonthDay")
LIT = "<http://www.w3.org/2000/01/rdf-schema#Literal>"

def relax(lines):
    out = []
    for l in lines:
        if "<http://www.w3.org/2002/07/owl#imports>" in l:
            continue
        for d in BAD:
            l = l.replace(f"^^<{XSD}{d}> .", " .").replace(f"<{XSD}{d}> .", LIT + " .")
        out.append(l)
    return out

def hermit(path):
    try:
        p = subprocess.run([JAVA, "-Xmx2000M", "-cp", f"{H}:{H}/HermiT.jar", "org.semanticweb.HermiT.cli.CommandLine",
                            "-c", "-O", "-D", "-I", "file://" + path], capture_output=True, text=True, timeout=300)
    except subprocess.TimeoutExpired:
        return "timeout"
    if p.returncode != 0:
        err = p.stderr.lower()
        return "inconsistent" if "inconsisten" in err else "error: " + (p.stderr.strip().splitlines() or ["?"])[-1][:120]
    unsat = set()
    for line in p.stdout.splitlines():
        if line.startswith("EquivalentClasses(") and ("owl:Nothing" in line or "owl#Nothing>" in line):
            unsat |= set(re.findall(r"<([^>]+)>", line)) - {"http://www.w3.org/2002/07/owl#Nothing"}
    return sorted(unsat)

def ours(ws, lines):
    d = os.path.join(ws, "ontologies", "x"); os.makedirs(d, exist_ok=True)
    open(os.path.join(d, "x.nt"), "w").write("\n".join(lines) + "\n")
    subprocess.run([EXE, "check", ws, "--out", ws + "/out", "--lang", "en", "--no-kernel"], capture_output=True, text=True)
    rep = json.load(open(ws + "/out/report.json"))
    return len([i for i in rep["items"] if not i.get("mapping")]), rep["ontologies"][0].get("contradicts_itself")

def task(a):
    name, key, lines, extra = a
    ws = os.path.join(WORK, key)
    os.makedirs(ws, exist_ok=True)
    f = os.path.join(ws, "h.nt")
    open(f, "w").write("\n".join(relax(lines + extra)) + "\n")
    h = hermit(f)
    n, contra = ours(ws, lines + extra)
    return {"ontology": name, "key": key, "hermit": h if isinstance(h, str) else len(h), "ours_items": n, "ours_contradicts": contra}

if __name__ == "__main__":
    rows = [r for r in json.load(open(ROWS)) if "blind" in r and r["seed"] < SEEDS]
    tasks, gold = [], {}
    for name in sorted({r["ontology"] for r in rows}):
        gold[name] = [l for l in open(os.path.join(NT, name + ".nt")).read().splitlines() if l.strip()]
        tasks.append((name, f"{name}-base", gold[name], []))
    for r in rows:
        for i, w in enumerate(r["wrong_rules"]):
            tasks.append((r["ontology"], f"{r['ontology']}-{r['seed']}-{i}", gold[r["ontology"]], [w["line"]]))
    with Pool(4) as pool:
        res = pool.map(task, tasks, chunksize=1)
    by = {x["key"]: x for x in res}
    out = []
    for r in rows:
        b = by[f"{r['ontology']}-base"]
        for i, w in enumerate(r["wrong_rules"]):
            x = by[f"{r['ontology']}-{r['seed']}-{i}"]
            hb, hx = b["hermit"], x["hermit"]
            if isinstance(hb, str) or (isinstance(hx, str) and hx != "inconsistent"):
                hv = "n/a"
            else:
                hv = "breaks" if (hx == "inconsistent" or hx > hb) else "consistent"
            ov = "breaks" if (x["ours_items"] > b["ours_items"] or x["ours_contradicts"]) else "consistent"
            out.append({"ontology": r["ontology"], "seed": r["seed"], "kind": w["kind"], "line": w["line"], "hermit": hv, "ours": ov,
                        "hermit_raw": [hb, hx]})
    json.dump(out, open(OUT, "w"), indent=1)
    print("done", len(out))
