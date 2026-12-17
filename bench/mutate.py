"""Mutation test: put each fault of bench/mutants.json into a copy of the
repository, one at a time, and record what catches it.

A fault is caught when `lake build` fails (a proof about the judge no longer
goes through, or the code no longer compiles) or when `lake test` fails.
Writes bench/results/mutation.json. Exits 0 only when every fault is caught.

    python3 -I bench/mutate.py <repository root>
"""
from concurrent.futures import ThreadPoolExecutor, as_completed
import ctypes
import json
import os
import queue
import re
import shutil
import subprocess
import sys
import tempfile
import threading
import time

try:
    _LIBC = ctypes.CDLL("/usr/lib/libSystem.B.dylib") if sys.platform == "darwin" else None
    _CLONEFILE = _LIBC.clonefile if _LIBC is not None else None
except OSError:
    _CLONEFILE = None

ROOT = os.path.abspath(sys.argv[1])
ENV = dict(os.environ)
ENV["PATH"] = os.pathsep.join(["/opt/homebrew/bin", os.path.expanduser("~/.elan/bin"), ENV.get("PATH", "")])
# a fault costs mostly its rebuild (about 1.6 cores, at most 1 GB for the largest file)
WORKERS = max(1, int(os.environ.get("MUTATE_WORKERS", str(min(12, os.cpu_count() or 4)))))
LOG_LOCK = threading.Lock()


def log(msg):
    with LOG_LOCK:
        print(f"[mutate] {msg}", file=sys.stderr, flush=True)


def run(cmd, cwd, timeout=900):
    p = subprocess.run(cmd, cwd=cwd, env=ENV, capture_output=True, text=True, timeout=timeout)
    return p.returncode, p.stdout + p.stderr


def tracked_files():
    return subprocess.run(
        ["git", "-c", "core.quotepath=off", "ls-files", "--cached", "--others", "--exclude-standard"],
        cwd=ROOT, capture_output=True, text=True, check=True,
    ).stdout.splitlines()


def _clone_file(src, dst):
    if _CLONEFILE is not None:
        if _CLONEFILE(os.fsencode(src), os.fsencode(dst), 0) == 0:
            return
    shutil.copy2(src, dst)


def copy_repo(dst, files):
    for f in files:
        src = os.path.join(ROOT, f)
        if not os.path.isfile(src):
            continue
        target = os.path.join(dst, f)
        os.makedirs(os.path.dirname(target), exist_ok=True)
        _clone_file(src, target)
    # reuse the build: a copy-on-write clone where the file system has one
    lake = os.path.join(ROOT, ".lake")
    if os.path.isdir(lake):
        dst_lake = os.path.join(dst, ".lake")
        cloned = _CLONEFILE is not None and _CLONEFILE(os.fsencode(lake), os.fsencode(dst_lake), 0) == 0
        if not cloned:
            if subprocess.run(["cp", "-cR", lake, dst], capture_output=True).returncode != 0:
                shutil.rmtree(dst_lake, ignore_errors=True)
                subprocess.run(["cp", "-R", lake, dst], check=True)
        shutil.rmtree(os.path.join(dst_lake, "test-work"), ignore_errors=True)


def build_and_test(work, fail_fast=False, first=()):
    code, out = run(["lake", "build", "MetaOntology", "meta-ontology", "tests"], work)
    if code != 0:
        m = re.search(r"error: (?:\S*/)?([^/\s]+\.lean):(\d+)", out)
        return "build", (f"{m.group(1)}:{m.group(2)}" if m else "build failed")
    cmd = [os.path.join(".lake", "build", "bin", "tests")]
    if fail_fast:
        cmd.append("--fail-fast")
    if first:
        # the tests that caught this fault last time; the whole suite if none fails now
        code, out = run(cmd + list(first), work)
        if code != 0:
            failed = re.findall(r"^FAIL (\S+?):", out, re.M)
            return "lake test", ", ".join(failed) or "lake test failed"
    code, out = run(cmd, work)
    if code != 0:
        failed = re.findall(r"^FAIL (\S+?):", out, re.M)
        return "lake test", ", ".join(failed) or "lake test failed"
    return None, ""


def main():
    t0 = time.time()
    spec = json.load(open(os.path.join(ROOT, "bench", "mutants.json")))
    mutants = spec["mutants"]
    source_hash = subprocess.run(["sh", os.path.join(ROOT, "scripts", "source-hash.sh")],
                                 capture_output=True, text=True, check=True).stdout.strip()
    # Validate all mutant targets up front before spawning worker copies.
    for m in mutants:
        path = os.path.join(ROOT, m["file"])
        text = open(path, encoding="utf-8").read()
        cnt = text.count(m["find"])
        if cnt != 1:
            log(f"{m['id']}: the text to change occurs {cnt} times in {m['file']}")
            return 2

    files = tracked_files()
    num_workers = min(WORKERS, max(1, len(mutants)))
    pool_root = tempfile.mkdtemp(prefix="meta-ontology-mutate.")
    baseline_dir = os.path.join(pool_root, "baseline")
    work_dirs = [os.path.join(pool_root, f"w{i}") for i in range(num_workers)]
    for d in [baseline_dir] + work_dirs:
        os.makedirs(d, exist_ok=True)
    try:
        # Prepare CoW worker copies in parallel.
        with ThreadPoolExecutor(max_workers=num_workers + 1) as prep_ex:
            prep_futs = [prep_ex.submit(copy_repo, d, files) for d in [baseline_dir] + work_dirs]
            for fut in prep_futs:
                fut.result()

        log(f"prepared {num_workers + 1} CoW copies ({round(time.time() - t0, 1)}s); running baseline + {len(mutants)} mutants across {num_workers} workers")
        worker_q = queue.Queue()
        for d in work_dirs:
            worker_q.put(d)

        # Longest first, so no slow mutant starts last and runs alone: the seconds
        # the last run recorded for each fault; a new fault counts as slow, and with
        # no record test-stage mutants (non-Judge.lean) go before build-stage ones.
        try:
            rows_before = json.load(open(os.path.join(ROOT, "bench", "results", "mutation.json")))["mutants"]
            last = {r["id"]: r["seconds"] for r in rows_before}
            caught_by = {r["id"]: tuple(t.strip() for t in r["caught_by"][len("lake test: "):].split(","))
                         for r in rows_before if (r.get("caught_by") or "").startswith("lake test: ")}
        except (OSError, ValueError, KeyError, TypeError, AttributeError):
            last, caught_by = {}, {}
        slow = max(last.values(), default=0) + 1
        indexed = list(enumerate(mutants))
        dispatch_order = sorted(indexed, key=lambda it: (
            -last.get(it[1]["id"], slow) if last else (1 if it[1]["file"].endswith("Judge.lean") else 0),
            it[0]))

        def run_one(idx, m):
            work = worker_q.get()
            try:
                path = os.path.join(work, m["file"])
                text = open(path, encoding="utf-8").read()
                if text.count(m["find"]) != 1:
                    raise RuntimeError(f"{m['id']}: the text to change occurs {text.count(m['find'])} times in {m['file']}")
                s = time.time()
                try:
                    open(path, "w", encoding="utf-8").write(text.replace(m["find"], m["replace"]))
                    stage, why = build_and_test(work, fail_fast=True, first=caught_by.get(m["id"], ()))
                finally:
                    open(path, "w", encoding="utf-8").write(text)
                row = {
                    "id": m["id"],
                    "file": m["file"],
                    "what": m["what"],
                    "caught": stage is not None,
                    "caught_by": f"{stage}: {why}" if stage else None,
                    "seconds": round(time.time() - s, 1),
                }
                log(f"{m['id']}: {'caught by ' + row['caught_by'] if stage else 'NOT CAUGHT'} ({row['seconds']}s)")
                return idx, row
            finally:
                worker_q.put(work)

        rows = [None] * len(mutants)
        with ThreadPoolExecutor(max_workers=num_workers + 1) as ex:
            base_fut = ex.submit(build_and_test, baseline_dir, False)
            futs = [ex.submit(run_one, idx, m) for idx, m in dispatch_order]
            for fut in as_completed(futs):
                idx, row = fut.result()
                rows[idx] = row
            stage, why = base_fut.result()
        if stage:
            log(f"the unchanged copy does not pass ({stage}: {why})")
            return 2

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
        shutil.rmtree(pool_root, ignore_errors=True)


if __name__ == "__main__":
    sys.exit(main())
