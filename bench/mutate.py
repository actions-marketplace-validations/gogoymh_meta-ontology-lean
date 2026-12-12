"""Mutation test: put each fault of bench/mutants.json into a copy of the
repository, one at a time, and record what catches it.

A fault is caught when `lake build` fails (a proof about the judge no longer
goes through, or the code no longer compiles) or when `lake test` fails.
Writes bench/results/mutation.json. Exits 0 only when every fault is caught.

    python3 -I bench/mutate.py <repository root>
"""
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = os.path.abspath(sys.argv[1])
ENV = dict(os.environ)
ENV["PATH"] = os.pathsep.join(["/opt/homebrew/bin", os.path.expanduser("~/.elan/bin"), ENV.get("PATH", "")])


def log(msg):
    print(f"[mutate] {msg}", file=sys.stderr, flush=True)


def run(cmd, cwd, timeout=900):
    p = subprocess.run(cmd, cwd=cwd, env=ENV, capture_output=True, text=True, timeout=timeout)
    return p.returncode, p.stdout + p.stderr


def copy_repo(dst):
    files = subprocess.run(["git", "-c", "core.quotepath=off", "ls-files", "--cached", "--others", "--exclude-standard"],
                           cwd=ROOT, capture_output=True, text=True, check=True).stdout.splitlines()
    for f in files:
        src = os.path.join(ROOT, f)
        if not os.path.isfile(src):
            continue
        os.makedirs(os.path.dirname(os.path.join(dst, f)), exist_ok=True)
        shutil.copy2(src, os.path.join(dst, f))
    # reuse the build: a copy-on-write clone where the file system has one
    lake = os.path.join(ROOT, ".lake")
    if os.path.isdir(lake):
        if subprocess.run(["cp", "-cR", lake, dst], capture_output=True).returncode != 0:
            shutil.rmtree(os.path.join(dst, ".lake"), ignore_errors=True)
            subprocess.run(["cp", "-R", lake, dst], check=True)
        shutil.rmtree(os.path.join(dst, ".lake", "test-work"), ignore_errors=True)


def build_and_test(work):
    code, out = run(["lake", "build", "MetaOntology", "meta-ontology", "tests"], work)
    if code != 0:
        m = re.search(r"error: (?:\S*/)?([^/\s]+\.lean):(\d+)", out)
        return "build", (f"{m.group(1)}:{m.group(2)}" if m else "build failed")
    code, out = run([os.path.join(".lake", "build", "bin", "tests")], work)
    if code != 0:
        failed = re.findall(r"^FAIL (\S+?):", out, re.M)
        return "lake test", ", ".join(failed) or "lake test failed"
    return None, ""


def main():
    t0 = time.time()
    spec = json.load(open(os.path.join(ROOT, "bench", "mutants.json")))
    source_hash = subprocess.run(["sh", os.path.join(ROOT, "scripts", "source-hash.sh")],
                                 capture_output=True, text=True, check=True).stdout.strip()
    work = tempfile.mkdtemp(prefix="meta-ontology-mutate.")
    try:
        copy_repo(work)
        stage, why = build_and_test(work)
        if stage:
            log(f"the unchanged copy does not pass ({stage}: {why})")
            return 2
        rows = []
        for m in spec["mutants"]:
            path = os.path.join(work, m["file"])
            text = open(path, encoding="utf-8").read()
            if text.count(m["find"]) != 1:
                log(f"{m['id']}: the text to change occurs {text.count(m['find'])} times in {m['file']}")
                return 2
            open(path, "w", encoding="utf-8").write(text.replace(m["find"], m["replace"]))
            s = time.time()
            stage, why = build_and_test(work)
            open(path, "w", encoding="utf-8").write(text)
            row = {"id": m["id"], "file": m["file"], "what": m["what"], "caught": stage is not None,
                   "caught_by": f"{stage}: {why}" if stage else None, "seconds": round(time.time() - s, 1)}
            log(f"{m['id']}: {'caught by ' + row['caught_by'] if stage else 'NOT CAUGHT'} ({row['seconds']}s)")
            rows.append(row)
        killed = sum(r["caught"] for r in rows)
        result = {
            "source_hash": source_hash,
            "total": len(rows),
            "killed": killed,
            "by_build": sum(1 for r in rows if (r["caught_by"] or "").startswith("build")),
            "by_tests": sum(1 for r in rows if (r["caught_by"] or "").startswith("lake test")),
            "survived": [r["id"] for r in rows if not r["caught"]],
            "mutants": rows,
            "seconds": round(time.time() - t0),
            "how": "each fault of bench/mutants.json alone in a copy of the repository; caught when lake build or lake test fails",
        }
        out = os.path.join(ROOT, "bench", "results", "mutation.json")
        with open(out, "w") as f:
            json.dump(result, f, indent=1, sort_keys=True)
            f.write("\n")
        log(f"{killed} of {len(rows)} faults caught in {result['seconds']}s; wrote {out}")
        return 0 if killed == len(rows) else 1
    finally:
        shutil.rmtree(work, ignore_errors=True)


if __name__ == "__main__":
    sys.exit(main())
