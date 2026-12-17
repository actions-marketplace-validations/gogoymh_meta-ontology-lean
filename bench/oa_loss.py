#!/usr/bin/env python3
"""Ontology Anything's loss_report, checked by Meta Ontology Lean (MOL-122).

  make    --oa <ontology-anything binary> --out <run folder> [--input bench/oa-loss/input]
          Run Ontology Anything once per format (property_graph, turtle, json_ld,
          neo4j_csv) with --loss-report and lay the outputs out as a run folder
          `meta-ontology oa-loss` reads. SOURCE.json records the commit and commands.
  check   [--run bench/oa-loss/run] [--write]
          Run `meta-ontology oa-loss` on the run folder and compare its verdicts with
          bench/results/oa-loss.json (--write stores them there instead).
  repro   --oa <binary> [--run bench/oa-loss/run] [--out out/oa-loss-report]
          For every disagreement, build the smallest input that still has it (only
          the types, rules and facts the lost items name), run Ontology Anything on
          it, check the result again and write a folder with the input, the outputs,
          the loss_report, our check and a README.md.

No network. `check` takes a few seconds once `lake build meta-ontology` is done.
"""
import argparse
import json
import os
import re
import shutil
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
TOOL = os.path.join(ROOT, ".lake", "build", "bin", "meta-ontology")
RESULT = os.path.join(ROOT, "bench", "results", "oa-loss.json")
FORMATS = ["property_graph", "turtle", "json_ld", "neo4j_csv"]
TARGET = {"property_graph": "property_graph.json", "turtle": "turtle.ttl",
          "json_ld": "json_ld.jsonld", "neo4j_csv": "neo4j_csv"}


def log(msg):
    print(f"[oa-loss] {msg}", file=sys.stderr)


def report_line(stderr):
    """The loss_report Ontology Anything printed: the stderr line that is a JSON report."""
    for line in stderr.splitlines():
        line = line.strip()
        if not line.startswith("{"):
            continue
        try:
            j = json.loads(line)
        except ValueError:
            continue
        if isinstance(j, dict) and ("format" in j or "loss_report" in j):
            return j.get("loss_report", j)
    return None


def run_oa(oa, cwd, text, schema, plugin, out, formats=FORMATS, mode="strict"):
    """Run Ontology Anything per format into run folder `out`; returns the commands."""
    os.makedirs(os.path.join(out, "loss_report"), exist_ok=True)
    cmds = []
    for f in formats:
        target = os.path.join(out, TARGET[f])
        if os.path.isdir(target):
            shutil.rmtree(target)
        args = [oa, "extract", text, "--schema", schema, "--strategy", plugin, "-m", mode,
                "-f", f, "--loss-report", "-o", target]
        p = subprocess.run(args, cwd=cwd, capture_output=True, text=True)
        if p.returncode != 0:
            raise SystemExit(f"ontology-anything -f {f} failed ({p.returncode}): {p.stderr[-2000:]}")
        rep = report_line(p.stderr)
        if rep is None:
            raise SystemExit(f"ontology-anything -f {f} printed no loss_report")
        with open(os.path.join(out, "loss_report", f + ".json"), "w") as fh:
            json.dump(rep, fh, indent=1, sort_keys=True)
            fh.write("\n")
        cmds.append(" ".join(["ontology-anything"] + args[1:-1] + [TARGET[f]]))
        log(f"{f}: written, loss_report lossless={rep.get('lossless')}")
    return cmds


def oa_commit(oa):
    """The commit of the checkout `oa` was built from, if it says (`--version`), else none."""
    try:
        p = subprocess.run([oa, "--version"], capture_output=True, text=True)
        return p.stdout.strip()
    except OSError:
        return ""


def cmd_make(a):
    inp = os.path.abspath(a.input)
    out = os.path.abspath(a.out)
    if os.path.isdir(out):
        shutil.rmtree(out)
    cmds = run_oa(a.oa, inp, "loss.txt", "loss.schema.yaml", "loss_plugin.py", out)
    src = {"tool": "Ontology Anything", "repository": "https://github.com/gogoymh/ontology-anything",
           "commit": a.commit, "version": oa_commit(a.oa), "license": "Apache-2.0",
           "input": os.path.relpath(inp, ROOT), "commands": cmds}
    with open(os.path.join(out, "SOURCE.json"), "w") as fh:
        json.dump(src, fh, indent=1)
        fh.write("\n")
    log(f"run folder {out}")


def oa_loss(run, out_json, kernel=False):
    args = [TOOL, "oa-loss", run, "-o", out_json]
    if not kernel:
        args.append("--no-kernel")
    p = subprocess.run(args, capture_output=True, text=True)
    if p.returncode not in (0, 1):
        raise SystemExit(f"meta-ontology oa-loss {run} failed ({p.returncode}): {p.stderr[-2000:]}")
    with open(out_json) as fh:
        return json.load(fh)


def summary(d):
    """What must not change between runs: every verdict with its counts and items."""
    rows = []
    for f in d["formats"]:
        for x in f.get("features", []):
            rows.append({"format": f["format"], "feature": x["feature"], "verdict": x["verdict"],
                         "claimed": x["claimed"] and [x["claimed"]["kept"], x["claimed"]["total"]],
                         "found": x["found"] and [x["found"]["kept"], x["found"]["total"]],
                         "lost": x.get("lost", [])})
    mism = [{k: m[k] for k in ("format", "feature", "kind", "claimed", "found", "note", "lost", "repro")}
            for m in d["mismatches"]]
    return {"made_by": "bench/oa_loss.py check (meta-ontology oa-loss bench/oa-loss/run)",
            "agree": d["agree"], "mismatch_count": d["mismatch_count"],
            "not_compared": d["not_compared"], "not_claimed": d["not_claimed"],
            # theorems (proofs and countermodels of judged rules) the Lean kernel checked, per format
            "kernel_checked": {f["format"]: f.get("kernel", {}).get("checked") for f in d["formats"]},
            "mismatches": mism, "verdicts": rows}


def cmd_check(a):
    run = os.path.abspath(a.run)
    tmp = os.path.join(ROOT, ".lake", "oa-loss-check.json")
    d = oa_loss(run, tmp, kernel=True)
    s = summary(d)
    for k in s["kernel_checked"].values():
        if k is not None and k == 0:
            raise SystemExit("check-oa-loss: the kernel checked no proof")
    if a.write:
        with open(RESULT, "w") as fh:
            json.dump(s, fh, indent=1)
            fh.write("\n")
        log(f"wrote {RESULT}")
    else:
        with open(RESULT) as fh:
            want = json.load(fh)
        if want != s:
            for key in s:
                if want.get(key) != s[key]:
                    log(f"differs: {key}")
            raise SystemExit("check-oa-loss: the verdicts differ from bench/results/oa-loss.json")
    for m in s["mismatches"]:
        print(f"check-oa-loss: {m['format']} {m['feature']}: {m['kind']} "
              f"(claimed {m['claimed']['kept']} of {m['claimed']['total']}, found {m['found']['kept']} of {m['found']['total']})")
    print(f"check-oa-loss: {s['agree']} claims agree, {s['mismatch_count']} disagree, "
          f"{s['not_compared']} not compared, {s['not_claimed']} not claimed; same as {os.path.relpath(RESULT, ROOT)}")


# ---------------------------------------------------------------- minimal repros

def names_in(text, known):
    return [n for n in re.split(r"[^A-Za-z0-9_]+", text) if n in known]


def reduce_schema(schema, feature, items):
    """The reference schema cut to the types and rules the lost items name."""
    ents = {e["name"]: e for e in schema.get("entity_types", [])}
    rels = {r["name"]: r for r in schema.get("relation_types", [])}
    want_e, want_r = set(), set()
    for it in items:
        for n in names_in(it, set(ents) | set(rels)):
            (want_e if n in ents else want_r).add(n)
    for r in list(want_r):
        want_e.update([rels[r]["source"], rels[r]["target"]])
    keep_e = []
    for n, e in ents.items():
        if n not in want_e:
            continue
        e = dict(e)
        for k in ("auto_ontology_mcp", "iri", "iri_source"):
            e.pop(k, None)
        if e.get("subclass_of") not in want_e or feature not in ("inheritance", "ogs_native:inheritance"):
            e.pop("subclass_of", None)
        dj = [x for x in e.get("disjoint_with", []) if x in want_e]
        if dj and feature in ("disjoint_with", "ogs_native:disjoint_with"):
            e["disjoint_with"] = dj
        else:
            e.pop("disjoint_with", None)
        keep_e.append(e)
    keep_r = []
    for n, r in rels.items():
        if n not in want_r:
            continue
        r = dict(r)
        for k in ("iri", "iri_source"):
            r.pop(k, None)
        if r.get("subclass_of") not in want_r or feature not in ("inheritance", "ogs_native:relation_inheritance"):
            r.pop("subclass_of", None)
        dj = [x for x in r.get("disjoint_with", []) if x in want_r]
        if dj and feature in ("property_disjoint_with", "ogs_native:disjoint_with"):
            r["disjoint_with"] = dj
        else:
            r.pop("disjoint_with", None)
        keep_r.append(r)
    kinds = {"symmetric": ["symmetric"], "transitive": ["transitive"], "asymmetric": ["asymmetric"],
             "inverse_of": ["inverse_of", "inverse", "inverseof", "inverse_relation"],
             "property_chain": ["property_chain", "chain"]}
    cons = []
    for c in schema.get("constraints", []):
        kind = (c.get("kind") or "").strip().lower().replace("-", "_")
        if not any(kind in ks for f, ks in kinds.items() if f == feature or feature == "ogs_native:constraints"):
            continue
        refs = [c.get("target")] + names_in(json.dumps(c.get("params")), set(rels))
        if all(x in want_r for x in refs):
            cons.append({k: v for k, v in c.items() if v is not None})
    out = {"entity_types": keep_e, "relation_types": keep_r}
    if cons:
        out["constraints"] = cons
    return drop_empty(out)


def drop_empty(v):
    """Leave out null values and empty lists and objects: the input stays short."""
    if isinstance(v, dict):
        return {k: drop_empty(x) for k, x in v.items() if x not in (None, [], {})}
    if isinstance(v, list):
        return [drop_empty(x) for x in v]
    return v


FACT = re.compile(r"key:(.+?) (?:has (\S+) key:(.+?)|is a (\S+))\. \((\w+)\)$")


def reduce_facts(pg, feature, items):
    """The reference facts the lost items name, with their ends."""
    ents = {e["id"]: e for e in pg.get("entities", [])}
    by_name = {}
    for e in ents.values():
        by_name.setdefault((e.get("properties") or {}).get("name"), []).append(e["id"])
    keep_e, keep_r = [], []
    for it in items:
        m = FACT.search(it)
        if not m:
            continue
        a, rel, b, cls, _ = m.groups()
        if rel:
            for r in pg.get("relations", []):
                if r["type"] == rel and r["source_id"] in by_name.get(a, []) and r["target_id"] in by_name.get(b, []) \
                        and r.get("status"):
                    keep_r.append(r)
                    keep_e += [r["source_id"], r["target_id"]]
        else:
            keep_e += [i for i in by_name.get(a, []) if ents[i]["type"] == cls]
    def plain(f):
        out = {k: f[k] for k in ("id", "type", "properties", "status", "retracted_reason", "source_id", "target_id") if k in f}
        quotes = [p.get("evidence") for p in f.get("provenance", []) if p.get("evidence")]
        out["evidence"] = quotes[0] if quotes else ""
        out["chunk_id"] = 0
        return out
    es = [plain(ents[i]) for i in dict.fromkeys(keep_e)]
    rs = [plain(r) for r in keep_r]
    return es, rs


PLUGIN = '''#!/usr/bin/env python3
"""Offline stand-in for a model (protocol 1): returns the facts in facts.json."""
import json, os, sys
json.load(sys.stdin)
facts = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "facts.json")))
json.dump({**facts, "meta": {"model_used": "fixture", "ai_calls": 1}}, sys.stdout)
'''


def cmd_repro(a):
    run = os.path.abspath(a.run)
    out = os.path.abspath(a.out)
    os.makedirs(out, exist_ok=True)
    full = oa_loss(run, os.path.join(out, "full-check.json"))
    pg = json.load(open(os.path.join(run, "property_graph.json")))
    src = json.load(open(os.path.join(run, "SOURCE.json")))
    made = []
    for m in full["mismatches"]:
        d = os.path.join(out, m["repro"])
        if os.path.isdir(d):
            shutil.rmtree(d)
        os.makedirs(d)
        items = m["lost"] or m["kept"]
        schema = reduce_schema(pg["schema"], m["feature"], items)
        ents, rels = reduce_facts(pg, m["feature"], m["lost"]) if m["feature"] in ("fact_status", "facts") else ([], [])
        # the facts' types must be in the schema
        if ents or rels:
            schema = reduce_schema(pg["schema"], m["feature"], [e["type"] for e in ents] + [r["type"] for r in rels])
        text = " ".join(dict.fromkeys(f["evidence"] for f in ents + rels if f["evidence"])) or "Nothing is stated here."
        with open(os.path.join(d, "schema.yaml"), "w") as fh:
            json.dump(schema, fh, indent=1)
            fh.write("\n")
        with open(os.path.join(d, "input.txt"), "w") as fh:
            fh.write(text + "\n")
        with open(os.path.join(d, "facts.json"), "w") as fh:
            json.dump({"entities": ents, "relations": rels}, fh, indent=1)
            fh.write("\n")
        with open(os.path.join(d, "plugin.py"), "w") as fh:
            fh.write(PLUGIN)
        rd = os.path.join(d, "run")
        cmds = run_oa(a.oa, d, "input.txt", "schema.yaml", "plugin.py", rd, formats=["property_graph", m["format"]])
        check = oa_loss(rd, os.path.join(d, "meta-ontology-oa-loss.json"))
        again = [x for x in check["mismatches"]
                 if (x["format"], x["feature"], x["kind"]) == (m["format"], m["feature"], m["kind"])]
        res = {"reproduced": bool(again), "format": m["format"], "feature": m["feature"], "kind": m["kind"],
               "full_run": {"claimed": m["claimed"], "found": m["found"], "lost": m["lost"], "note": m.get("note", "")},
               "minimal_run": again[0] if again else None,
               "ontology_anything": {"commit": src.get("commit"), "commands": cmds},
               "check_command": f"meta-ontology oa-loss {rd}"}
        with open(os.path.join(d, "check.json"), "w") as fh:
            json.dump(res, fh, indent=1)
            fh.write("\n")
        rep = json.load(open(os.path.join(rd, "loss_report", m["format"] + ".json")))
        mm = again[0] if again else m
        lines = [
            f"# loss_report {m['format']} / {m['feature']}: {m['kind']}",
            "",
            f"Ontology Anything `{src.get('commit', '')[:12]}` writes a `loss_report` for `-f {m['format']}` that says "
            f"**{mm['claimed']['kept']} of {mm['claimed']['total']}** `{m['feature']}` items are kept "
            f"(`{mm['claimed']['from']}`). Meta Ontology Lean reads the output and finds "
            f"**{mm['found']['kept']} of {mm['found']['total']}**.",
            "",
            "Lost, though the report says kept:" if m["kind"].startswith("claimed kept") else "Kept, though the report says lost:",
            "",
        ] + [f"- {x}" for x in (mm["lost"] if m["kind"].startswith("claimed kept") else mm["kept"])] + [
            "",
        ] + ([f"Why: {m['note']}", ""] if m.get("note") else []) + [
            "Reproduce (offline: `plugin.py` returns the facts in `facts.json`):",
            "",
            "```sh",
        ] + cmds + [
            f"meta-ontology oa-loss run   # exit 1, see meta-ontology-oa-loss.json",
            "```",
            "",
            "Files: `schema.yaml` and `input.txt` (the input), `run/` (the outputs and "
            "`run/loss_report/*.json`), `meta-ontology-oa-loss.json` (our check), `check.json` "
            f"(`reproduced: {str(bool(again)).lower()}`).",
            "",
            f"The report's `preserved_features`: {', '.join(rep.get('preserved_features', []))}.",
            "",
        ]
        outf = os.path.join(rd, "turtle.ttl" if m["format"] == "turtle" else "json_ld.jsonld"
                            if m["format"] == "json_ld" else os.path.join("neo4j_csv", "schema.ogs.json"))
        text_out = open(outf).read()
        if m["format"] != "turtle":
            text_out = json.dumps(json.loads(text_out), indent=1, ensure_ascii=False)
        text_out = text_out.splitlines()
        if len(text_out) <= 400:
            lang = "turtle" if m["format"] == "turtle" else "json"
            lines += [f"The output (`{os.path.relpath(outf, d)}`):", "", f"```{lang}"] + text_out + ["```", ""]
        with open(os.path.join(d, "README.md"), "w") as fh:
            fh.write("\n".join(lines))
        log(f"{m['repro']}: reproduced={bool(again)}")
        made.append((d, bool(again)))
    for d, ok in made:
        print(f"{d}\t{'reproduced' if ok else 'NOT reproduced'}")
    if not all(ok for _, ok in made):
        raise SystemExit("oa-loss repro: some mismatches did not reproduce on the minimal input")


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    m = sub.add_parser("make")
    m.add_argument("--oa", required=True)
    m.add_argument("--out", required=True)
    m.add_argument("--input", default=os.path.join(ROOT, "bench", "oa-loss", "input"))
    m.add_argument("--commit", default="")
    c = sub.add_parser("check")
    c.add_argument("--run", default=os.path.join(ROOT, "bench", "oa-loss", "run"))
    c.add_argument("--write", action="store_true")
    r = sub.add_parser("repro")
    r.add_argument("--oa", required=True)
    r.add_argument("--run", default=os.path.join(ROOT, "bench", "oa-loss", "run"))
    r.add_argument("--out", default=os.path.join(ROOT, "out", "oa-loss-report"))
    a = ap.parse_args()
    {"make": cmd_make, "check": cmd_check, "repro": cmd_repro}[a.cmd](a)


if __name__ == "__main__":
    main()
