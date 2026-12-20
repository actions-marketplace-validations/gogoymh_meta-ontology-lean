#!/usr/bin/env python3
"""Full check against `check --baseline <dir> --incremental` (MOL-124).

For each case a working folder is checked once (the baseline), edited in place,
then checked twice against that baseline: without `--incremental` (the full
check) and with it. Both reports must be the same bytes once
`impact.incremental_ms` (the time the run took) is set to 0. Work is counted in
instructions retired (`/usr/bin/time -l`), because wall time on this shared
machine varies twofold. `/usr/bin/time` counts the check process only, not the
`lake` and `lean` processes the kernel stage starts; a `lake` wrapper on PATH
runs those under `/usr/bin/time` too, and their instructions are added.

Writes bench/results/incremental.json. Cases kept from an earlier run (the
7-ontology joint case unless --joint is given) stay in the file as they were.

usage: incremental_bench.py <repo> [--joint] [--out <file>] [--cases name,name]
"""
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time

# the repository: the first argument when run, this file's parent when imported
ROOT = os.path.abspath(sys.argv[1]) if __name__ == "__main__" else os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
MO = os.path.join(ROOT, ".lake/build/bin/meta-ontology")
RES = os.path.join(ROOT, "bench/results/incremental.json")
RDF = "<http://www.w3.org/1999/02/22-rdf-syntax-ns#type>"
OWL_CLASS = "<http://www.w3.org/2002/07/owl#Class>"
SUB = "<http://www.w3.org/2000/01/rdf-schema#subClassOf>"
DISJ = "<http://www.w3.org/2002/07/owl#disjointWith>"
# the only field of report.json allowed to differ: the time the run took
VOLATILE = [("impact", "incremental_ms")]


def instr_of(text):
    return sum(int(m) for m in re.findall(r"(\d+)\s+instructions retired", text))


def wrapper_dir(tmp):
    """A `lake` on PATH whose processes, and the `lean` it resolves, run under /usr/bin/time.

    The check resolves Lean once with `lake env printenv` and then runs that
    `lean` itself; the wrapper hands back a
    `lean` that runs the real one under /usr/bin/time. `lake env lean <file>`,
    the fallback, is timed the same way."""
    d = os.path.join(tmp, "bin")
    os.makedirs(d, exist_ok=True)
    real = shutil.which("lake")
    w = os.path.join(d, "lake")
    with open(w, "w") as fh:
        fh.write("#!/bin/sh\n")
        fh.write('if [ "$1" = env ] && [ "$2" = lean ]; then shift 2\n')
        fh.write(f'  exec /usr/bin/time -l -a -o "$MO_KERNEL_LOG" "{real}" env /usr/bin/time -l -a -o "$MO_KERNEL_LOG" lean "$@"\n')
        fh.write("fi\n")
        fh.write('if [ "$1" = env ] && [ "$2" = printenv ] && [ $# -eq 2 ]; then\n')
        fh.write(f'  /usr/bin/time -l -a -o "$MO_KERNEL_LOG" "{real}" "$@" > "{d}/env.out" || exit $?\n')
        fh.write(f'  sed -n "s/^LEAN=//p" "{d}/env.out" > "{d}/lean.real"\n')
        fh.write(f'  sed "s|^LEAN=.*|LEAN={d}/lean|" "{d}/env.out"; exit 0\n')
        fh.write("fi\n")
        fh.write(f'exec "{real}" "$@"\n')
    os.chmod(w, 0o755)
    lw = os.path.join(d, "lean")
    with open(lw, "w") as fh:
        fh.write("#!/bin/sh\n")
        fh.write(f'exec /usr/bin/time -l -a -o "$MO_KERNEL_LOG" "$(cat "{d}/lean.real")" "$@"\n')
    os.chmod(lw, 0o755)
    return d


def check(tmp, ws, out, extra):
    log = os.path.join(tmp, "kernel.log")
    if os.path.exists(log):
        os.remove(log)
    env = dict(os.environ, PATH=wrapper_dir(tmp) + os.pathsep + os.environ.get("PATH", ""), MO_KERNEL_LOG=log)
    t0 = time.perf_counter()
    p = subprocess.run(["/usr/bin/time", "-l", MO, "check", ws, "--out", out, "--lang", "en"] + extra,
                       capture_output=True, text=True, env=env)
    wall = time.perf_counter() - t0
    if p.returncode not in (0, 1):
        raise SystemExit(f"check {ws} failed ({p.returncode}): {p.stderr[-2000:]}")
    kernel = instr_of(open(log).read()) if os.path.exists(log) else 0
    reuse = re.findall(r"\[meta-ontology\] reuse: reused \[(.*?)\]; recomputed \[(.*?)\]", p.stderr)
    stages = re.findall(r"\[meta-ontology\] time: (\S[^\d]*?) (\d+) ms", p.stderr)
    return {"instructions": instr_of(p.stderr) + kernel, "kernel_instructions": kernel, "wall_s": round(wall, 3),
            "reuse": reuse[-1] if reuse else None, "stages": stages}


def norm(path):
    j = json.load(open(path))
    for a, b in VOLATILE:
        if isinstance(j.get(a), dict) and b in j[a]:
            j[a][b] = 0
    return json.dumps(j, sort_keys=True, ensure_ascii=False)


def kept(path):
    """the `prior` a run hands to a run made against it (`Prior.ofReport`): every
    mapping row, marked when the run left it 'same'"""
    j = json.load(open(os.path.join(path, "report.json")))
    return sorted(f"{m.get('source')}|{m.get('target')}" + ("|same" if m.get("relation") == "same" else "")
                  for m in j.get("mappings", []))


def nt(path, lines):
    with open(path, "a") as fh:
        for l in lines:
            fh.write(l + "\n")


def twelve(ws):
    for i in range(12):
        od = os.path.join(ws, "ontologies", f"o{i}")
        os.makedirs(od)
        e = f"http://ex.org/o{i}#"
        nt(os.path.join(od, "o.nt"), [f"<{e}{c}> {RDF} {OWL_CLASS} ." for c in "ABC"] +
           [f"<{e}B> {SUB} <{e}A> .", f"<{e}B> {DISJ} <{e}C> ."])


def rule_added(onto):
    """a class and a rule added to one of the 12 ontologies (bench/expansion_bench.py edits o0)"""
    def edit(ws):
        e = f"http://ex.org/{onto}#"
        nt(os.path.join(ws, f"ontologies/{onto}/o.nt"), [f"<{e}D> {RDF} {OWL_CLASS} .", f"<{e}D> {SUB} <{e}A> ."])
    return edit


def comment(rel):
    def edit(ws):
        nt(os.path.join(ws, rel), ["# a comment only: no statement changes"])
    return edit


def small(ws):
    """three ontologies, a decision and data cases: rules, mappings, decisions and cases can all change"""
    a = "http://ex.org/a#"
    b = "http://ex.org/b#"
    c = "http://ex.org/c#"
    for name, lines in [
        ("a", [f"<{a}{x}> {RDF} {OWL_CLASS} ." for x in ("Person", "Staff", "Robot")] +
              [f"<{a}Staff> {SUB} <{a}Person> .", f"<{a}Person> {DISJ} <{a}Robot> ."]),
        ("b", [f"<{b}{x}> {RDF} {OWL_CLASS} ." for x in ("Human", "Worker", "Machine")] +
              [f"<{b}Worker> {SUB} <{b}Human> ."]),
        ("c", [f"<{c}{x}> {RDF} {OWL_CLASS} ." for x in ("Item", "Book")] + [f"<{c}Book> {SUB} <{c}Item> ."])]:
        os.makedirs(os.path.join(ws, "ontologies", name))
        nt(os.path.join(ws, "ontologies", name, "o.nt"), lines)
    os.makedirs(os.path.join(ws, "decisions"))
    json.dump({"mappings": [{"from": "a:Person", "to": "b:Human", "relation": "same"}]},
              open(os.path.join(ws, "decisions/d.json"), "w"))
    os.makedirs(os.path.join(ws, "mappings"))
    json.dump({"mappings": [{"from": "a:Staff", "to": "b:Worker", "relation": "same", "confidence": 0.8, "by": "ai"},
                            {"from": "a:Robot", "to": "b:Machine", "relation": "same", "confidence": 0.6, "by": "ai"}]},
              open(os.path.join(ws, "mappings/ai.json"), "w"))


def small_mapping_changed(ws):
    p = os.path.join(ws, "mappings/ai.json")
    j = json.load(open(p))
    j["mappings"][1]["relation"] = "narrower"
    json.dump(j, open(p, "w"))


def small_decision_added(ws):
    p = os.path.join(ws, "decisions/d.json")
    j = json.load(open(p))
    j["mappings"].append({"from": "c:Book", "to": "b:Machine", "relation": "disjoint"})
    json.dump(j, open(p, "w"))


def joint(ws):
    shutil.copytree(os.path.join(ROOT, "bench/data/work/joint"), ws)


# name, builder, edit, rule-free edit (no rule, mapping, decision or case changes).
# A row is `rule_free` only when the edit is and the chain of baselines has
# settled (`prior_settled`: the baseline kept what the run before it kept), since
# the baseline's mappings are an input of the next run too. A mapping the
# baseline left 'same' is not weakened while another one can be (MOL-161), so a
# rerun of an unchanged folder, the 7-ontology joint folder too, keeps every
# verdict and hands on the same prior.
CASES = [
    ("twelve_rule_added_last", twelve, rule_added("o9"), False),
    ("twelve_rule_added_first", twelve, rule_added("o0"), False),
    ("twelve_comment_only", twelve, comment("ontologies/o0/o.nt"), True),
    ("small_mapping_changed", small, small_mapping_changed, False),
    ("small_decision_added", small, small_decision_added, False),
    ("small_comment_only", small, comment("ontologies/a/o.nt"), True),
    ("joint_comment_only", joint, comment("ontologies/cmt/o.nt"), True),
]


def median_check(tmp, ws, out, extra, reps):
    """the run with the median instruction count of `reps` runs (Lean's own count varies a few percent)"""
    runs = []
    for _ in range(reps):
        if os.path.exists(out):
            shutil.rmtree(out)
        runs.append(check(tmp, ws, out, extra))
    runs.sort(key=lambda r: r["instructions"])
    return runs[len(runs) // 2]


def run_case(name, build, edit, rule_free, reps):
    tmp = tempfile.mkdtemp(prefix="mol124-inc-")
    try:
        ws = os.path.join(tmp, "ws")
        build(ws)
        base0, base, full, inc = (os.path.join(tmp, x) for x in ("base0", "base", "full", "inc"))
        # the baseline is a run made against an earlier run, as in a chain of
        # checks: the mappings it kept order its candidates (`prior`)
        check(tmp, ws, base0, [])
        check(tmp, ws, base, ["--baseline", base0])
        settled = kept(base0) == kept(base)
        edit(ws)
        f = median_check(tmp, ws, full, ["--baseline", base], reps)
        i = median_check(tmp, ws, inc, ["--baseline", base, "--incremental"], reps)
        same_json = norm(os.path.join(full, "report.json")) == norm(os.path.join(inc, "report.json"))
        same_md = open(os.path.join(full, "report.md"), "rb").read() == open(os.path.join(inc, "report.md"), "rb").read()
        # byte for byte once the volatile field is equal
        fj = json.load(open(os.path.join(full, "report.json")))
        raw_inc = open(os.path.join(inc, "report.json")).read()
        ms = fj.get("impact", {}).get("incremental_ms")
        ij = json.load(open(os.path.join(inc, "report.json")))
        same_bytes = False
        if ms is not None and "impact" in ij:
            raw_inc = raw_inc.replace(f'"incremental_ms": {ij["impact"]["incremental_ms"]}', f'"incremental_ms": {ms}')
            same_bytes = raw_inc == open(os.path.join(full, "report.json")).read()
        reused, recomputed = (i["reuse"] or ("", ""))
        row = {
            "name": name, "rule_free": rule_free and settled,
            "edit_rule_free": rule_free, "prior_settled": settled,
            "full_instructions": f["instructions"], "incremental_instructions": i["instructions"],
            "full_kernel_instructions": f["kernel_instructions"], "incremental_kernel_instructions": i["kernel_instructions"],
            "full_wall_s": f["wall_s"], "incremental_wall_s": i["wall_s"],
            "instructions_ratio": round(i["instructions"] / f["instructions"], 4) if f["instructions"] else None,
            "reports_identical": same_json and same_md and same_bytes,
            "report_md_identical": same_md,
            "reused": [x for x in reused.split(", ") if x], "recomputed": [x for x in recomputed.split(", ") if x],
            "full_stage_ms": {k.strip(): int(v) for k, v in f["stages"] if not k.startswith("minimal weakening round")},
            "incremental_stage_ms": {k.strip(): int(v) for k, v in i["stages"] if not k.startswith("minimal weakening round")},
            "changes": len(fj.get("changes", [])),
            "repetitions": 1 if name.startswith("joint") else 3,
        }
        return row
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


def main():
    args = sys.argv[2:]
    out = RES
    if "--out" in args:
        out = args[args.index("--out") + 1]
    want = None
    if "--cases" in args:
        want = set(args[args.index("--cases") + 1].split(","))
    with_joint = "--joint" in args
    src = subprocess.run(["sh", os.path.join(ROOT, "scripts/source-hash.sh")], capture_output=True, text=True).stdout.strip()
    old = {}
    if os.path.exists(out):
        old = {c["name"]: c for c in json.load(open(out)).get("cases", [])}
    rows = []
    for name, build, edit, rf in CASES:
        if (want is not None and name not in want) or (name.startswith("joint") and not with_joint):
            if name in old:
                rows.append(dict(old[name], kept_from_earlier_run=True))
            continue
        t = time.time()
        row = run_case(name, build, edit, rf, 1 if name.startswith("joint") else 3)
        print(f"{name}: ratio {row['instructions_ratio']}, identical {row['reports_identical']}, "
              f"reused {row['reused']} ({time.time() - t:.0f} s)", flush=True)
        row["source"] = src
        rows.append(row)
    res = {
        "about": "full check against check --baseline --incremental after one edit of the working folder; "
                 "instructions retired include the kernel's Lean process; reports compared byte for byte "
                 "with impact.incremental_ms set equal (bench/incremental_bench.py)",
        "volatile_fields": [".".join(v) for v in VOLATILE],
        "source": src,
        "cases": rows,
    }
    with open(out, "w") as fh:
        json.dump(res, fh, indent=2, ensure_ascii=False)
        fh.write("\n")
    print(f"wrote {out}")
    bad = [r["name"] for r in rows if not r["reports_identical"]]
    if bad:
        raise SystemExit(f"reports differ: {bad}")


if __name__ == "__main__":
    main()
