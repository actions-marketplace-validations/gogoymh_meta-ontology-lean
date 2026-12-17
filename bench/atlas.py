"""Verified mapping atlas over ohi.dev (MOL-121).

Stages, each resumable:

  python3 -I bench/atlas.py plan    # bench/atlas/bundles.json -> bench/atlas/plan.json (pinned)
  python3 -I bench/atlas.py fetch   # plan.json -> bench/data/atlas/<bundle>/<owner>-<name>/<file>
  python3 -I bench/atlas.py run [--bundle B] [--no-kernel]
                                    # one workspace per bundle, `meta-ontology check`, timed
  python3 -I bench/atlas.py publish # bench/results/atlas/*.json -> bench/results/atlas.json, docs/atlas.md
  python3 -I bench/atlas.py --check # the published atlas equals the bundle results; MEMORY.md has the times

A bundle is a domain group of ohi.dev packages small enough to check in one
workspace. The engine makes the candidate mappings itself (same name, label,
synonym); no AI proposals are used. Only `match` and `difference` mappings are
listed as verified: the engine proved the relation it kept (kernel proof when
`run` used the kernel, else the execution check of the same proof). Every
bundle result records its wall time, CPU time, instructions retired and peak
memory (`/usr/bin/time -l`), so a slow bundle is seen, not guessed.

Not part of the merge checks: one bundle can take minutes. `bench/results/atlas.json`
is what the README and `--check` read.
"""
import hashlib
import json
import os
import re
import subprocess
import sys
import time
import urllib.request

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
CONF = os.path.join(ROOT, "bench/atlas/bundles.json")
PLAN = os.path.join(ROOT, "bench/atlas/plan.json")
DATA = os.path.join(ROOT, "bench/data/atlas")
RES = os.path.join(ROOT, "bench/results/atlas")
TOOL = os.path.join(ROOT, ".lake/build/bin/meta-ontology")
BROWSE = "https://ohi.dev/browse?owner={owner}&page={page}"
API = "https://api.ohi.dev/files/packages/{owner}/{name}/{version}/"
UA = {"User-Agent": "meta-ontology-bench/1.0", "Accept": "text/markdown"}
# formats meta-ontology reads, best first; anything else (OBO flat files, ...) is skipped with its reason
READABLE = ["owl-turtle", "rdfs-turtle", "skos-turtle", "turtle", "owl-rdfxml", "rdfs-rdfxml", "skos-rdfxml",
            "rdfxml", "owl-xml", "owl-functional", "owl-manchester", "ntriples", "jsonld"]


def log(msg):
    print(f"[atlas] {msg}", file=sys.stderr, flush=True)


def get(url, accept="text/markdown"):
    req = urllib.request.Request(url, headers={**UA, "Accept": accept})
    with urllib.request.urlopen(req, timeout=60) as r:
        return r.read()


def sha256_file(p):
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for b in iter(lambda: f.read(1 << 20), b""):
            h.update(b)
    return h.hexdigest()


# ------------------------------------------------------------------ plan
LINE = re.compile(r"^- \[([^/\]]+)/([^@\]]+)@([^\]]+)\]\(https://ohi\.dev/o/[^@]+@([^)]+)\): (.*)\(([^,()]*), Updated [^)]*\)\s*$")


def browse_owner(owner):
    """Every package of one owner; a page past the end repeats an earlier one, so stop when nothing is new."""
    out, seen, page = [], set(), 1
    while True:
        md = get(BROWSE.format(owner=owner, page=page)).decode("utf-8", "replace").replace("\\_", "_")
        rows = [m for m in (LINE.match(l) for l in md.splitlines()) if m]
        new = [m for m in rows if (m.group(1), m.group(2)) not in seen]
        for m in new:
            seen.add((m.group(1), m.group(2)))
            out.append({"owner": m.group(1), "name": m.group(2), "release": m.group(3), "version": m.group(4),
                        "title": m.group(5).strip(), "license": m.group(6).strip()})
        if not new or f"page={page + 1}" not in md:
            return out
        page += 1


def pick_file(meta):
    ups = [a for a in meta.get("artifacts", []) if a.get("origin") == "UPSTREAM"]
    for fmt in READABLE:
        for a in ups:
            if a.get("format") == fmt:
                return a, None
    return None, "no upstream file in a notation meta-ontology reads (" + ", ".join(sorted({a.get("format", "?") for a in ups})) + ")"


def plan():
    conf = json.load(open(CONF))
    pkgs = {}
    for b in conf["bundles"]:
        for owner in b["owners"]:
            if owner not in pkgs:
                pkgs[owner] = browse_owner(owner)
                log(f"{owner}: {len(pkgs[owner])} packages")
    bundles = []
    for b in conf["bundles"]:
        members, skipped, total = [], [], 0
        cands = [p for o in b["owners"] for p in pkgs[o]]
        if "names" in b:
            cands = [p for p in cands if f"{p['owner']}/{p['name']}" in b["names"]]
        if "keywords" in b:
            kw = [k.lower() for k in b["keywords"]]
            cands = [p for p in cands if any(k in p["title"].lower() for k in kw)]
        for p in sorted(cands, key=lambda p: (p["owner"], p["name"])):
            key = f"{p['owner']}/{p['name']}"
            try:
                meta = json.loads(get(API.format(owner=p["owner"], name=p["name"], version=p["version"]), "application/json"))
            except Exception as e:  # noqa: BLE001 - recorded, never hidden
                skipped.append({"package": key, "reason": f"metadata not fetched: {e}"})
                continue
            a, why = pick_file(meta)
            if a is None:
                skipped.append({"package": key, "reason": why})
                continue
            size = a.get("size_bytes", 0)
            if size > b.get("max_file_bytes", 2_000_000):
                skipped.append({"package": key, "reason": f"{size} bytes, over the bundle's {b.get('max_file_bytes', 2_000_000)}"})
                continue
            if total + size > b.get("max_bundle_bytes", 6_000_000) or len(members) >= b.get("max_ontologies", 25):
                skipped.append({"package": key, "reason": "bundle full"})
                continue
            total += size
            members.append({"package": key, "version": p["version"], "license": p["license"], "title": p["title"],
                            "url": a["url"], "file": a["url"].rsplit("/", 1)[1], "format": a["format"],
                            "sha256": a["sha256"], "bytes": size})
        bundles.append({"name": b["name"], "topic": b["topic"], "members": members, "skipped": skipped, "bytes": total})
        log(f"bundle {b['name']}: {len(members)} ontologies, {total} bytes, {len(skipped)} skipped")
    json.dump({"source": "https://ohi.dev (pinned versions; files at https://api.ohi.dev/files/packages/<owner>/<name>/<version>/)",
               "bundles": bundles}, open(PLAN, "w"), indent=1)
    log(f"wrote {PLAN}")


# ------------------------------------------------------------------ fetch
def member_dir(bundle, m):
    return os.path.join(DATA, bundle, m["package"].replace("/", "-"))


def fetch():
    pl = json.load(open(PLAN))
    for b in pl["bundles"]:
        for m in b["members"]:
            d = member_dir(b["name"], m)
            p = os.path.join(d, m["file"])
            if os.path.exists(p) and sha256_file(p) == m["sha256"]:
                continue
            os.makedirs(d, exist_ok=True)
            data = get(m["url"], "*/*")
            if hashlib.sha256(data).hexdigest() != m["sha256"]:
                raise SystemExit(f"atlas: {m['package']}: SHA-256 differs from the pinned plan")
            open(p, "wb").write(data)
            log(f"fetched {m['package']} ({len(data)} bytes)")


# ------------------------------------------------------------------ run
def workspace(b):
    """One ontology folder per member, each with a manifest pointing at the fetched file."""
    ws = os.path.join(DATA, "ws", b["name"])
    onto = os.path.join(ws, "ontologies")
    os.makedirs(onto, exist_ok=True)
    keep = set()
    for m in b["members"]:
        n = m["package"].replace("/", "-")
        keep.add(n)
        d = os.path.join(onto, n)
        os.makedirs(d, exist_ok=True)
        rel = os.path.relpath(os.path.join(member_dir(b["name"], m), m["file"]), d)
        json.dump({"title": m["title"], "version": m["version"], "files": [rel]}, open(os.path.join(d, "ontology.json"), "w"))
    for n in os.listdir(onto):
        if n not in keep:
            subprocess.run(["rm", "-rf", os.path.join(onto, n)], check=True)
    return ws


def timed(cmd):
    """Run under /usr/bin/time -l: exit code, wall s, user+sys s, instructions retired, peak bytes."""
    t0 = time.time()
    p = subprocess.run(["/usr/bin/time", "-l"] + cmd, capture_output=True, text=True)
    wall = time.time() - t0
    err = p.stderr
    num = lambda pat: int(m.group(1)) if (m := re.search(pat, err)) else None  # noqa: E731
    flt = lambda pat: float(m.group(1)) if (m := re.search(pat, err)) else None  # noqa: E731
    cpu = (flt(r"([\d.]+) user") or 0) + (flt(r"([\d.]+) sys") or 0)
    return p.returncode, wall, cpu, num(r"(\d+)\s+instructions retired"), num(r"(\d+)\s+maximum resident set size"), err


def run(only=None, kernel=True):
    pl = json.load(open(PLAN))
    os.makedirs(RES, exist_ok=True)
    for b in pl["bundles"]:
        if only and b["name"] not in only:
            continue
        if not b["members"]:
            continue
        ws = workspace(b)
        out = os.path.join(DATA, "out", b["name"])
        cmd = [TOOL, "check", ws, "--out", out, "--lang", "en"] + ([] if kernel else ["--no-kernel"])
        log(f"bundle {b['name']}: checking {len(b['members'])} ontologies ({b['bytes']} bytes)")
        code, wall, cpu, ins, rss, err = timed(cmd)
        if code not in (0, 1):
            log(f"bundle {b['name']}: check failed ({code}): {err.strip().splitlines()[-1] if err.strip() else ''}")
            json.dump({"bundle": b["name"], "finished": False, "exit": code, "seconds": round(wall, 1)},
                      open(os.path.join(RES, f"{b['name']}.json"), "w"), indent=1)
            continue
        rep = json.load(open(os.path.join(out, "report.json")))
        json.dump(summarize(b, rep, wall, cpu, ins, rss, kernel), open(os.path.join(RES, f"{b['name']}.json"), "w"), indent=1)
        log(f"bundle {b['name']}: done in {wall:.1f} s")


def summarize(b, rep, wall, cpu, ins, rss, kernel):
    ms = rep.get("mappings", [])
    status = {}
    for m in ms:
        status[m["status"]] = status.get(m["status"], 0) + 1
    verified = [{"source": m["source"], "target": m["target"], "source_iri": m.get("source_iri"),
                 "target_iri": m.get("target_iri"), "relation": m["relation"], "status": m["status"],
                 "sentence": m.get("sentence", ""), "level": m.get("level", ""), "theorem": m.get("theorem", ""),
                 "from": (m.get("evidence") or {}).get("from", [])}
                for m in ms if m["status"] in ("match", "difference")]
    verified.sort(key=lambda v: (v["source"], v["target"]))
    by_rel = {}
    for v in verified:
        by_rel[v["relation"]] = by_rel.get(v["relation"], 0) + 1
    kernel_n = sum(1 for v in verified if v["level"] == "kernel proof")
    kn = (rep.get("summary") or {}).get("kernel") or {}
    onts = rep.get("ontologies", [])
    return {
        "bundle": b["name"], "topic": b["topic"], "finished": True,
        "ontologies": [m["package"] for m in b["members"]], "bytes": b["bytes"],
        "skipped": b["skipped"],
        "terms": sum(o.get("terms", 0) for o in onts) if isinstance(onts, list) else None,
        "candidates": len(ms), "status": dict(sorted(status.items())),
        "verified": len(verified), "verified_by_relation": dict(sorted(by_rel.items())),
        "kernel_proved": kernel_n, "kernel": kernel,
        "kernel_items": {"proved": kn.get("proved", 0), "refuted": kn.get("refuted", 0), "note": kn.get("note", "")},
        "seconds": round(wall, 1), "cpu_seconds": round(cpu, 1), "instructions_retired": ins, "peak_bytes": rss,
        "mappings": verified,
    }


# ------------------------------------------------------------------ publish
KERNEL_ATTEMPT = os.path.join(RES, "kernel-attempt-w3c-data-catalog.json")


def collect():
    pl = json.load(open(PLAN))
    rows = []
    for b in pl["bundles"]:
        p = os.path.join(RES, f"{b['name']}.json")
        if not os.path.exists(p):
            rows.append({"bundle": b["name"], "topic": b["topic"], "finished": False, "ontologies": len(b["members"]),
                         "reason": "not run yet"})
            continue
        r = json.load(open(p))
        if not r.get("finished"):
            code = r.get("exit")
            why = (f"stopped unfinished after {r.get('seconds')} s" if isinstance(code, int) and code < 0
                   else f"check exited {code} after {r.get('seconds')} s")
            rows.append({"bundle": b["name"], "topic": b["topic"], "finished": False, "ontologies": len(b["members"]),
                         "reason": why, "seconds": r.get("seconds"), "bytes": b["bytes"]})
            continue
        rows.append({k: r.get(k) for k in ("bundle", "topic", "finished", "candidates", "verified", "verified_by_relation",
                                           "kernel", "seconds", "cpu_seconds", "instructions_retired", "peak_bytes",
                                           "status", "terms")} | {"ontologies": len(b["members"]), "skipped": len(b["skipped"])})
    done = [r for r in rows if r.get("finished")]
    out = {"source": pl["source"], "candidates_from": "the engine's own same-name, label and synonym candidates; no AI proposals",
           "verified_means": "status match or difference: the relation kept is proved from the rules of the bundle (execution check of the proof)",
           "bundles": rows, "bundles_finished": len(done), "bundles_planned": len(rows),
           "verified_total": sum(r["verified"] for r in done),
           "candidates_total": sum(r["candidates"] for r in done),
           "ontologies_checked": sum(r["ontologies"] for r in done),
           "seconds_total": round(sum(r["seconds"] for r in done), 1)}
    if os.path.exists(KERNEL_ATTEMPT):
        k = json.load(open(KERNEL_ATTEMPT))
        out["kernel_attempt"] = {"bundle": k["bundle"], "seconds": k["seconds"], "peak_bytes": k["peak_bytes"],
                                 "note": (k.get("kernel_items") or {}).get("note") or "the kernel step proved nothing",
                                 "verified": k["verified"]}
    return out


README = os.path.join(ROOT, "README.md")
A_START, A_END = "<!-- atlas:start -->", "<!-- atlas:end -->"


def readme_block(out):
    fin = [r for r in out["bundles"] if r.get("finished")]
    rel = {}
    for r in fin:
        for k, n in r["verified_by_relation"].items():
            rel[k] = rel.get(k, 0) + n
    unfinished = [r for r in out["bundles"] if not r.get("finished")]
    s = (f"`bench/atlas.py` groups ohi.dev packages into topic bundles and checks each bundle as one workspace with "
         f"the engine's own candidates. {out['bundles_finished']} of {out['bundles_planned']} bundles, "
         f"{out['ontologies_checked']} ontologies: {out['candidates_total']} candidates, **{out['verified_total']}** "
         f"proved ({', '.join(f'{n} {k}' for k, n in sorted(rel.items()))}), {out['seconds_total']} s of checking")
    if unfinished:
        s += "; " + "; ".join(f"{r['bundle']} {r['reason']}" for r in unfinished)
    return s + ". Every proved mapping, per bundle: [docs/atlas.md](docs/atlas.md)."


def splice(text, block):
    a = text.index(A_START) + len(A_START)
    return text[:a] + "\n" + block + "\n" + text[text.index(A_END):]


def publish():
    out = collect()
    open(os.path.join(ROOT, "bench/results/atlas.json"), "w").write(json.dumps(out, indent=1) + "\n")
    open(os.path.join(ROOT, "docs/atlas.md"), "w").write(docs(out))
    text = splice(open(README).read(), readme_block(out))
    open(README, "w").write(text)
    log(f"atlas: {out['bundles_finished']} of {out['bundles_planned']} bundles, {out['verified_total']} verified mappings")


def check():
    """The published atlas equals what its bundle results give, every planned
    bundle has a result, and MEMORY.md records the measured times."""
    bad = []
    out = collect()
    try:
        if json.load(open(os.path.join(ROOT, "bench/results/atlas.json"))) != out:
            bad.append("bench/results/atlas.json differs from bench/results/atlas/*.json; run publish")
        if open(os.path.join(ROOT, "docs/atlas.md")).read() != docs(out):
            bad.append("docs/atlas.md differs from bench/results/atlas.json; run publish")
        readme = open(README).read()
        if splice(readme, readme_block(out)) != readme:
            bad.append("the README atlas paragraph differs from bench/results/atlas.json; run publish")
    except FileNotFoundError as e:
        bad.append(f"missing {e.filename}")
    missing = [r["bundle"] for r in out["bundles"] if r.get("reason") == "not run yet"]
    if missing:
        bad.append(f"bundles never run: {', '.join(missing)}")
    for r in out["bundles"]:
        if r.get("finished") and (r.get("seconds") is None or r.get("candidates") is None):
            bad.append(f"{r['bundle']}: no time or counts")
    mem = open(os.path.join(ROOT, "MEMORY.md")).read()
    if "atlas" not in mem.lower() or not re.search(r"atlas[^\n]*\d+(\.\d+)? s", mem, re.I):
        bad.append("MEMORY.md records no measured atlas time")
    for b in bad:
        print(f"atlas: {b}")
    if bad:
        raise SystemExit(1)
    print(f"atlas: {out['bundles_finished']} of {out['bundles_planned']} bundles published, {out['ontologies_checked']} "
          f"ontologies, {out['candidates_total']} candidates, {out['verified_total']} verified, {out['seconds_total']} s")


def docs(out):
    L = ["# Verified mapping atlas over ohi.dev", "",
         "Generated by `python3 -I bench/atlas.py publish` from `bench/results/atlas/*.json`; do not edit by hand.", "",
         "Each bundle is a group of ohi.dev packages on one topic, checked together in one workspace by "
         "`meta-ontology check`. Candidates come from the engine itself (same name, label, synonym; no AI proposals). "
         "A mapping is listed when its status is `match` or `difference`: the relation kept is proved from the rules "
         "of the bundle's ontologies (execution check of the proof). Times are wall-clock on a shared machine.", "",
         "| Bundle | Topic | Ontologies | Candidates | Verified | same / narrower / broader / overlaps / disjoint | Time | Peak memory |",
         "|---|---|---:|---:|---:|---|---:|---:|"]
    for r in out["bundles"]:
        if not r.get("finished"):
            L.append(f"| {r['bundle']} | {r['topic']} | {r['ontologies']} | – | – | {r.get('reason', 'did not finish')} | – | – |")
            continue
        vr = r["verified_by_relation"]
        rel = " / ".join(str(vr.get(k, 0)) for k in ("same", "narrower", "broader", "overlaps", "disjoint"))
        mem = f"{r['peak_bytes'] / 1e6:.0f} MB" if r.get("peak_bytes") else "–"
        L.append(f"| [{r['bundle']}](../bench/results/atlas/{r['bundle']}.json) | {r['topic']} | {r['ontologies']} | "
                 f"{r['candidates']} | {r['verified']} | {rel} | {r['seconds']} s | {mem} |")
    L += ["", f"{out['bundles_finished']} of {out['bundles_planned']} bundles finished: {out['ontologies_checked']} ontologies, "
          f"{out['candidates_total']} candidates, {out['verified_total']} verified mappings, {out['seconds_total']} s of checking.", ""]
    if "kernel_attempt" in out:
        k = out["kernel_attempt"]
        L += [f"With the Lean kernel step on, `{k['bundle']}` took {k['seconds']} s and its kernel step did not finish "
              f"(\"{k['note']}\", peak {k['peak_bytes'] / 1e9:.1f} GB) and gave the same {k['verified']} verified mappings. "
              "The bundles above ran with `--no-kernel`: the engine's proofs are checked by execution, not by the kernel.", ""]
    for r in out["bundles"]:
        if not r.get("finished"):
            continue
        d = json.load(open(os.path.join(RES, f"{r['bundle']}.json")))
        L += [f"## {r['bundle']}", "", f"{d['topic']}: {', '.join(d['ontologies'])}.", ""]
        if not d["mappings"]:
            L += ["No candidate was proved." if d["candidates"] else
                  "No candidate: the files share no names (or the same IRIs, one vocabulary in several files).", ""]
            continue
        L += ["| Mapping | Status |", "|---|---|"]
        for m in d["mappings"]:
            L.append(f"| {m['sentence']} | {m['status']} |")
        L.append("")
    return "\n".join(L)


if __name__ == "__main__":
    args = sys.argv[1:]
    if not args:
        raise SystemExit(__doc__)
    cmd = args[0]
    if cmd == "plan":
        plan()
    elif cmd == "fetch":
        fetch()
    elif cmd == "run":
        only = [args[i + 1] for i, a in enumerate(args) if a == "--bundle"]
        run(only or None, kernel="--no-kernel" not in args)
    elif cmd == "publish":
        publish()
    elif cmd == "--check":
        check()
    else:
        raise SystemExit(__doc__)
