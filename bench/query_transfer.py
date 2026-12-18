"""Public CLI tests for MOL-146. Run from the repository root.

Use 'all --before /path/to/cb665d8-binary --record' to refresh the paired
observations. Normal runs check the stored control without writing results.
"""

import argparse
import hashlib
import itertools
import json
import random
import re
import statistics
import subprocess
import tempfile
from pathlib import Path

BASE = "cb665d8bcaad13979e2287b48e1e34863cac735d"
CLI = Path(".lake/build/bin/meta-ontology")
RESULTS = Path("bench/results/query-transfer.json")
RDF = "http://www.w3.org/1999/02/22-rdf-syntax-ns#"
OWL = "http://www.w3.org/2002/07/owl#"
RDFS = "http://www.w3.org/2000/01/rdf-schema#"
P, D = "https://id.example/p1", "https://id.example/d1"
A, B = ("Person", "Paper", "writes"), ("Human", "Article", "authors")


def dump(f, x):
    f.parent.mkdir(exist_ok=True, parents=True)
    f.write_text(json.dumps(x))


def decisions(w, pairs):
    dump(
        w / "decisions/d.json",
        {
            "mappings": [
                dict(relation="same", **{"from": "a:" + x, "to": "b:" + y}) for x, y in pairs
            ]
        },
    )


def cls(c):
    return dict(kind="class", **{"class": "a:" + c})


def op(k, l, r):
    return {"kind": k, "left": l, "right": r}


def ask(q, i, aggregation="count"):
    return {
        "id": str(i),
        "source_ontology": "a",
        "target_ontology": "b",
        "aggregation": aggregation,
        "completeness": "complete",
        "query": q,
    }


def rel(p, q):
    return {"kind": "rel", "property": "a:" + p, "target": q}


def hop(ps, q):
    return {"kind": "hop", "properties": ["a:" + p for p in ps], "target": q}


def attr(value, name="tag", **kw):
    return dict(kind="attr", property="a:" + name, value=value, **kw)


def run(w, queries, exe=CLI, error=None, timed=False):
    dump(w / "q.json", {"queries": queries})
    out = w / "result.json"
    out.unlink(missing_ok=True)
    cmd = [exe, "query", w, "--spec", w / "q.json", "-o", out]
    if timed:
        cmd = ["/usr/bin/time", "-l"] + cmd
    r = subprocess.run(cmd, capture_output=True, text=True, check=False, timeout=90)
    if error:
        assert r.returncode == 2 and error in r.stderr and not out.exists(), r.stderr[-600:]
        return
    assert r.returncode == 0, r.stderr[-1000:]
    data = json.loads(out.read_text())
    rows = data["queries"]
    assert len(queries) == data["total"] == len(rows)
    assert [q["id"] for q in queries] == [q["id"] for q in rows]
    for k in ["full", "partial", "withheld"]:
        assert data[k] == sum(row["coverage"] == k for row in rows)
    return (rows, r.stderr) if timed else rows


def correct(row, keys):
    obs = row.get("observed_facts") or {}
    return (
        row["coverage"] == "full"
        and row["bound_kind"] == "exact"
        and obs.get("target_answers") == sorted(keys)
        and obs.get("exists_answer") is bool(keys)
        and all(
            obs.get(k) == len(keys)
            for k in ["target_count", "source_count", "count_lower_bound", "count_upper_bound"]
        )
    )


def score(rows, gold):
    assert len(rows) == len(gold)
    exact = sum(correct(q, g) for q, g in zip(rows, gold))
    full = sum(q["coverage"] == "full" for q in rows)
    held = sum(q["coverage"] == "withheld" for q in rows)
    return {
        "total": len(rows),
        "correct": exact,
        "wrong_full": full - exact,
        "withheld": held,
        "partial": len(rows) - full - held,
    }


def paired(w, pairs, before):
    queries = [ask(q, i, ["exists", "count", "select"][i % 3]) for i, (q, _) in enumerate(pairs)]
    gold = [g for _, g in pairs]
    rows = run(w, queries)
    for row, g in zip(rows, gold):
        assert correct(row, g), (w.name, row, g)
    stats = {"after": score(rows, gold)}
    if before:
        stats["before"] = score(run(w, queries, before), gold)
    return stats


def author(w):
    for g, (x, y, r) in zip("ab", [A, B]):
        d = w / "ontologies" / g
        dump(d / "cases.json", {"cases": [{"key": P, "type": x}, {"key": D, "type": y}]})
        (d / "o.ttl").write_text(f"""@prefix : <https://ex.org/{g}#> .
@prefix owl: <http://www.w3.org/2002/07/owl#> .
@prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> .
:{x} a owl:Class ; owl:disjointWith :{y} .
:{y} a owl:Class .
:{r} a owl:ObjectProperty ; rdfs:domain :{x} ; rdfs:range :{y} .
:reverse a owl:ObjectProperty ; rdfs:domain :{y} ; rdfs:range :{x} .
<{P}> a :{x} ; :{r} <{D}> .
<{D}> a :{y} .
""")
    decisions(w, zip(A, B))


def fixed():
    leaf = cls("Paper")
    pairs = [(leaf, [D]), (rel("writes", leaf), [P]), (hop(["writes"], leaf), [P])]
    q = leaf
    for i in range(2, 161):
        q = op("and", leaf, q)
        if i in (16, 17, 160):
            pairs.append((q, [D]))
    return pairs


def graph(w):
    for g, (x, y, r) in zip("ab", [A, B]):
        schema = {
            "entity_types": [
                {
                    "name": x,
                    "keys": ["id"],
                    "properties": {"id": {}, "tag": {}},
                    "disjoint_with": [y],
                },
                {"name": y, "keys": ["id"], "properties": {"id": {}}},
            ],
            "relation_types": [
                {"name": r, "source": x, "target": y},
                {"name": "reverse", "source": y, "target": x},
            ],
        }
        entities = [
            {"id": g + "1", "type": x, "properties": {"id": P, "tag": D}},
            {"id": g + "2", "type": y, "properties": {"id": D}},
        ]
        edge = {"type": r, "source_id": g + "1", "target_id": g + "2"}
        dump(
            w / "ontologies" / g / "property_graph.json",
            {"schema": schema, "entities": entities, "relations": [edge, edge]},
        )
    decisions(w, list(zip(A, B)) + [("Person.tag", "Human.tag")])


def rdf(w, fmt):
    """Write the same schema and facts in four RDF syntaxes, without cases."""
    for g, (x, y, r) in zip("ab", [A, B]):
        d = w / "ontologies" / g
        d.mkdir(parents=True, exist_ok=True)
        ns = f"https://ex.org/{g}#"
        # subject, QName of predicate, object, literal flag
        ts = [
            (ns + x, "rdf:type", OWL + "Class", False),
            (ns + y, "rdf:type", OWL + "Class", False),
            (ns + x, "owl:disjointWith", ns + y, False),
            (ns + "tag", "rdf:type", OWL + "DatatypeProperty", False),
            (ns + "tag", "rdfs:domain", ns + x, False),
            (P, "rdf:type", ns + x, False),
            (D, "rdf:type", ns + y, False),
            (P, "t:" + r, D, False),
            (P, "t:tag", D, True),
        ]
        for p, s, t in [(r, x, y), ("reverse", y, x)]:
            ts.extend(
                [
                    (ns + p, "rdf:type", OWL + "ObjectProperty", False),
                    (ns + p, "rdfs:domain", ns + s, False),
                    (ns + p, "rdfs:range", ns + t, False),
                ]
            )
        names = {"t": ns, "rdf": RDF, "owl": OWL, "rdfs": RDFS}

        def iri(p, names=names):
            a, b = p.split(":")
            return names[a] + b

        if fmt == "jsonld":
            nodes = [{"@id": s, iri(p): v if lit else {"@id": v}} for s, p, v, lit in ts]
            dump(d / "o.jsonld", {"@graph": nodes})
        elif fmt == "rdf":
            head = " ".join(f'xmlns:{a}="{b}"' for a, b in names.items())
            xml = [f"<rdf:RDF {head}>"]
            for s, p, v, lit in ts:
                obj = f"<{p}>{v}</{p}>" if lit else f'<{p} rdf:resource="{v}"/>'
                xml.append(f'<rdf:Description rdf:about="{s}">{obj}</rdf:Description>')
            (d / "o.rdf").write_text("\n".join(xml + ["</rdf:RDF>"]))
        else:
            lines = [f"@prefix {a}: <{b}> ." for a, b in names.items()] if fmt == "ttl" else []
            for s, p, v, lit in ts:
                pred = p if fmt == "ttl" else f"<{iri(p)}>"
                obj = json.dumps(v) if lit else f"<{v}>"
                lines.append(f"<{s}> {pred} {obj} .")
            (d / ("o." + fmt)).write_text("\n".join(lines) + "\n")
    decisions(w, list(zip(A, B)) + [("tag", "tag")])


def facts(root, before):
    w = root / "fixed"
    author(w)
    subprocess.run(
        [CLI, "check", w, "--out", w / "out", "--no-kernel"], capture_output=True, check=True
    )
    report = json.loads((w / "out/report.json").read_text())
    assert report["summary"]["status"]["match"] == 3
    assert [o["unread_count"] for o in report["ontologies"]] == [0, 0]
    stats = {"fixed": paired(w, fixed(), before)}
    for fmt in ["nt", "ttl", "rdf", "jsonld", "property_graph"]:
        w = root / fmt
        if fmt == "property_graph":
            graph(w)
            tag = "Person.tag"
        else:
            rdf(w, fmt)
            tag = "tag"
        pairs = fixed()[:3] + [
            (cls("Person"), [P]),
            (attr(D, tag), [P]),
            (rel(tag, cls("Paper")), []),
            (attr(D, "writes"), []),
            (rel("writes", cls("Person")), []),
            (op("and", cls("Person"), cls("Paper")), []),
        ]
        stats[fmt] = paired(w, pairs, before)
    return stats


def cycle(w, seed):
    """Gold graph is built before serialization. Walk forward from each key."""
    author(w)
    rng = random.Random(seed)
    people = [P] + [f"https://id.example/p{i}" for i in range(2, 10)]
    docs = [D] + [f"https://id.example/d{i}" for i in range(2, 10)]
    typed = {"Person": people, "Paper": docs}
    edges = {"writes": {P: [D]}, "reverse": {D: [P]}}
    for pred, src, dst in [("writes", people, docs), ("reverse", docs, people)]:
        for x in src[1:]:
            edges[pred][x] = rng.sample(dst, rng.randrange(4))
    tags = {x: rng.choice(["x", "y", "z"]) for x in docs}
    for g, (person, paper, writer) in zip("ab", [A, B]):
        folder = w / "ontologies" / g
        lines = [":tag a owl:DatatypeProperty ."]
        cases = []
        for typ, keys in [(person, people), (paper, docs)]:
            for x in keys:
                cases.append({"key": x, "type": typ})
                lines.append(f"<{x}> a :{typ} .")
                if x in tags:
                    lines.append(f'<{x}> :tag "{tags[x]}" .')
        for pred, adj in edges.items():
            for x, ys in adj.items():
                for y in ys:
                    name = writer if pred == "writes" else pred
                    lines.append(f"<{x}> :{name} <{y}> .")
        with (folder / "o.ttl").open("a") as f:
            f.write("\n".join(lines) + "\n")
        dump(folder / "cases.json", {"cases": cases})
    decisions(w, list(zip(A, B)) + [("reverse", "reverse"), ("tag", "tag")])

    memo = {}

    def satisfies(x, q):
        key = (x, id(q))
        if key not in memo:
            memo[key] = visit(x, q)
        return memo[key]

    def visit(x, q):
        k = q["kind"]
        if k == "class":
            return x in typed[q["class"][2:]]
        if k == "attr":
            return tags.get(x) == q["value"]
        if k == "or":
            return satisfies(x, q["left"]) or satisfies(x, q["right"])
        if k == "and":
            return satisfies(x, q["left"]) and satisfies(x, q["right"])
        cur = {x}
        for p in q["properties"] if k == "hop" else [q["property"]]:
            cur = {v for u in cur for v in edges[p[2:]].get(u, [])}
        return any(satisfies(y, q["target"]) for y in cur)

    def random_query(depth):
        if depth == 1:
            return rng.choice([cls("Person"), cls("Paper"), attr(rng.choice("xyz"))])
        sub = random_query(depth - 1)
        prop = rng.choice(list(edges))
        return rng.choice(
            [
                rel(prop, sub),
                hop([prop, rng.choice(list(edges))], sub),
                op("or", random_query(1), sub),
                op("and", sub, random_query(1)),
            ]
        )

    # Both orientations, empty paths, duplicate edges, branching and a cycle.
    deep = attr("x")
    for i in range(159):
        deep = op("or", cls("Person"), deep) if i % 2 else op("and", deep, cls("Paper"))
    # A 160-deep existential query whose answer depends on its final class.
    chain = cls("Paper")
    for i in range(159):
        chain = rel("writes" if i % 2 == 0 else "reverse", chain)
    paths = [hop(["writes", "reverse"] * n, cls("Person")) for n in [0, 1, 2, 80]]
    qs = paths + [
        deep,
        chain,
        rel("writes", rel("reverse", cls("Person"))),
        hop(["reverse", "writes"], cls("Paper")),
        rel("writes", attr("x")),
    ]
    qs.extend(random_query(rng.randint(2, 10)) for _ in range(96))
    return [(q, {x for x in people + docs if satisfies(x, q)}) for q in qs]


def depth(root, before):
    w = root / "depth"
    author(w)
    leaf = cls("Paper")
    pairs = []
    q = leaf
    for _ in range(160):
        pairs.append((q, [D]))
        q = op("and", leaf, q)
    stats = paired(w, pairs, before)
    assert stats["after"]["correct"] == 160
    if before:
        assert stats["before"]["correct"] == 16
    for seed in [146, 987641]:
        w = root / f"graph-{seed}"
        stats[str(seed)] = paired(w, cycle(w, seed), before)
    return stats


def safety(root, before):
    w = root / "repro"
    author(w)
    stats = {"fixed": paired(w, fixed(), before)}
    control = stats if before else json.loads(RESULTS.read_text())["safety"]
    bad = control["fixed"]["before"]["wrong_full"]
    assert bad == 4 and stats["fixed"]["after"]["wrong_full"] * 10 <= bad
    base = ask(rel("writes", cls("Paper")), "r", "exists")
    blocked = []
    previous = []

    def withheld(folder, qs):
        rows = run(folder, qs)
        for row in rows:
            assert row["coverage"] == "withheld" and row.get("reason"), (folder.name, row)
            assert row["observed_facts"] is None, row
        blocked.extend(rows)
        if before:
            previous.extend(run(folder, qs, before))

    absent = {k: v for k, v in base.items() if k != "completeness"}
    withheld(
        w,
        [
            dict(absent, id="missing"),
            dict(base, id="unknown", completeness="unknown"),
            dict(base, id="none", key_correspondence="none"),
            dict(base, id="invalid", key_correspondence="maybe"),
            dict(base, id="foreign", source_ontology="b"),
            dict(base, id="absent", target_ontology="missing"),
            dict(base, id="sum", aggregation="sum"),
            ask(cls("writes"), "wrong-kind"),
        ],
    )
    empty = ask(rel("writes", cls("Person")), "empty", "exists")
    partial = run(w, [dict(empty, completeness="partial")])[0]
    assert partial["coverage"] == "partial" and partial["observed_facts"]["exists_answer"] is None
    assert correct(run(w, [empty])[0], [])
    # Explicit types and case keys agree, but the mapped edge disappears.
    b = w / "ontologies/b/o.ttl"
    old = b.read_text()
    b.write_text(old.replace(f" ; :authors <{D}>", ""))
    withheld(w, [base])
    b.write_text(old)
    # A changed run may legitimately be empty on both sides.
    for g, prop in zip("ab", ["writes", "authors"]):
        f = w / "ontologies" / g / "o.ttl"
        s = f.read_text()
        f.write_text(s.replace(f" ; :{prop} <{D}>", ""))
    assert correct(run(w, [base])[0], [])
    for case in ["unread", "cases", "scope", "partial", "blank", "keys", "ambiguous", "unmapped"]:
        w = root / case
        author(w)
        b = w / "ontologies/b"
        if case == "unread":
            (b / "bad.ttl").write_text("bad <triple")
        if case == "cases":
            dump(b / "cases.json", {"cases": [{"type": "Article", "key": ""}]})
        if case == "scope":
            dump(b / "ontology.json", {"scope": {"org": "x"}})
        if case == "partial":
            dump(b / "ontology.json", {"scope": {"completeness": "partial"}})
        if case == "blank":
            for side in "ab":
                d = w / "ontologies" / side
                ns = f"https://ex.org/{side}#"
                (d / "1.nt").write_text(f"<{P}> <{ns}{A[2] if side == 'a' else B[2]}> _:same .\n")
                (d / "2.nt").write_text(
                    f"_:same <{RDF}type> <{ns}{A[1] if side == 'a' else B[1]}> .\n"
                )
        if case == "keys":
            (b / "cases.json").unlink()
            file = b / "o.ttl"
            s = file.read_text()
            file.write_text(s.replace("id.example", "other.example"))
        if case == "ambiguous":
            with (b / "o.ttl").open("a") as f:
                f.write(
                    ":other a owl:ObjectProperty ; rdfs:domain :Human ; rdfs:range :Article .\n"
                )
            decisions(w, list(zip(A, B)) + [("writes", "other")])
        if case == "unmapped":
            decisions(w, zip(A[:2], B[:2]))
        withheld(w, [dict(base, key_correspondence="aligned")])
    for case in ["duplicate-id", "duplicate-key", "missing-key", "dangling"]:
        w = root / case
        graph(w)
        f = w / "ontologies/b/property_graph.json"
        j = json.loads(f.read_text())
        if case == "duplicate-id":
            j["entities"][1]["id"] = "b1"
        if case == "duplicate-key":
            j["entities"][1]["properties"]["id"] = P
        if case == "missing-key":
            j["entities"][0]["properties"].pop("id")
        if case == "dangling":
            j["relations"][0]["target_id"] = "absent"
        dump(f, j)
        withheld(w, [base])

    def unsafe(rows):
        return {
            "total": len(rows),
            "false_full": sum(r["coverage"] == "full" for r in rows),
            "withheld": sum(r["coverage"] == "withheld" for r in rows),
            "partial": sum(r["coverage"] == "partial" for r in rows),
        }

    stats["unanswerable"] = {"after": unsafe(blocked)}
    if before:
        stats["unanswerable"]["before"] = unsafe(previous)

    # A separate seed selects nonempty paths, then removes every target edge.
    # Full would be wrong even if both computed answers happened to be empty.
    w = root / "missing-edges"
    candidates = cycle(w, 380723)
    probes = [
        ask(q, i)
        for i, (q, gold) in enumerate(candidates)
        if gold and q["kind"] in ("rel", "hop") and q.get("properties") != []
    ]
    assert len(probes) >= 5
    file = w / "ontologies/b/o.ttl"
    lines = file.read_text().replace(f" ; :authors <{D}>", "").splitlines()
    file.write_text(
        "\n".join(
            line
            for line in lines
            if not (line.startswith("<") and (" :authors " in line or " :reverse " in line))
        )
        + "\n"
    )
    blocked.clear()
    previous.clear()
    withheld(w, probes)
    stats["missing_edges_380723"] = {"after": unsafe(blocked)}
    if before:
        stats["missing_edges_380723"]["before"] = unsafe(previous)

    # Same local names, and IRIs whose normalized schema spellings coincide.
    w = root / "identity"
    rdf(w, "ttl")
    others = ["https://other.example/p1", "http://id.example/p1", "https://id.example#p1"]
    for g, (person, _, _) in zip("ab", [A, B]):
        with (w / "ontologies" / g / "o.ttl").open("a") as f:
            for x in others:
                f.write(f"<{x}> a t:{person} .\n")
            f.write(f'<{others[1]}> t:tag "p"@en .\n')
            f.write(f'<{others[0]}> t:tag "p"^^<urn:label> .\n')
    stats["identity"] = paired(
        w,
        [
            (cls("Person"), [P] + others),
            (base["query"], [P]),
            (attr("p"), []),
            (attr("p", lang="EN"), [others[1]]),
            (attr("p", datatype="urn:label"), [others[0]]),
        ],
        before,
    )
    # Reuse the very same source in a batch against two distinct targets.
    # With different facts the second transfer must be withheld, even after a hit.
    w = root / "isolation"
    author(w)
    c = w / "ontologies/c"
    c.mkdir()
    s = (w / "ontologies/b/o.ttl").read_text()
    (c / "o.ttl").write_text(s.replace("/b#", "/c#").replace(f" ; :authors <{D}>", ""))
    (c / "cases.json").write_bytes((w / "ontologies/b/cases.json").read_bytes())
    f = w / "decisions/d.json"
    maps = json.loads(f.read_text())["mappings"]
    dump(f, {"mappings": maps + [dict(m, to=m["to"].replace("b:", "c:")) for m in maps]})
    x, y, z = run(w, [base, dict(base, id="c", target_ontology="c"), dict(base, id="b2")])
    assert correct(x, [P]) and correct(z, [P]), (x, z)
    assert y["coverage"] == "withheld" and y["reason"] and y["observed_facts"] is None, y

    # Limits reject the input explicitly with no fabricated numeric answer.
    w = root / "limits"
    author(w)
    q = cls("Paper")
    for _ in range(256):
        q = op("and", cls("Paper"), q)
    run(w, [ask(q, 1)], error="nesting")
    run(w, [ask(hop(["writes"] * 4097, cls("Paper")), 1)], error="steps")
    run(w, [ask({"kind": "hop", "properties": [None], "target": cls("Paper")}, 1)], error="array")
    run(w, [ask(cls("Paper"), i) for i in range(10001)], error="batch")
    run(w, [ask(attr("x" * (8 * 1024 * 1024)), 1)], error="8 MiB")
    run(w, [ask(cls("Pa-per"), 1)], error="cannot resolve")
    run(w, [ask(hop(["writes"] * 8, cls("Paper")), 1)] * 2, error="duplicate")
    stats["rejected_specs"] = 7
    return stats


def control(w):
    rows = json.loads(Path("bench/realdata/cases/ekaw.json").read_text())["cases"]
    ts = sorted({r["type"] for r in rows})
    assert (len(rows), len({r["key"] for r in rows}), len(ts)) == (776, 540, 40)
    for g in "ab":
        d = w / "ontologies" / g
        dump(
            d / "cases.json",
            {"cases": [{"key": r["key"], "type": g + str(ts.index(r["type"]))} for r in rows]},
        )
        (d / "o.ttl").write_text(
            f"""@prefix : <https://ex.org/{g}#> .
@prefix owl: <http://www.w3.org/2002/07/owl#> .
"""
            + "".join(f":{g}{i} a owl:Class .\n" for i in range(40))
        )
    decisions(w, [(f"a{i}", f"b{i}") for i in range(40)])
    gold = {}
    qs = []
    for i, j in itertools.combinations(range(40), 2):
        k = f"{i}-{j}"
        gold[k] = {r["key"] for r in rows if r["type"] in [ts[i], ts[j]]}
        qs.append(ask(op("or", cls(f"a{i}"), cls(f"a{j}")), k))
    dump(w / "q.json", {"queries": qs})
    return qs, gold


def speed(root, before):
    w = root / "speed"
    qs, gold = control(w)
    assert len(qs) == len(gold) == 780
    digest = hashlib.sha256()
    for p in sorted(w.rglob("*.json")) + sorted(w.rglob("*.ttl")):
        digest.update(p.relative_to(w).as_posix().encode())
        digest.update(p.read_bytes())
    stats = {
        "input_sha256": digest.hexdigest(),
        "rows": 776,
        "keys": 540,
        "types": 40,
        "queries": 780,
    }
    if not before:
        saved = json.loads(RESULTS.read_text())
        assert saved["baseline"] == BASE and saved["speed"]["input_sha256"] == stats["input_sha256"]
        stats["before"] = saved["speed"]["before"]
        stats["output_sha256"] = saved["speed"]["output_sha256"]
    for version, exe in [("before", before), ("after", CLI)]:
        if not exe:
            continue
        runs = []
        for _ in range(3):
            rows, log = run(w, qs, exe, timed=True)
            for row in rows:
                assert correct(row, gold[row["id"]]), row
            sha = hashlib.sha256((w / "result.json").read_bytes()).hexdigest()
            assert stats.setdefault("output_sha256", sha) == sha
            sample = {}
            for key, unit in [
                ("instructions", "instructions retired"),
                ("wall_s", "real"),
                ("user_s", "user"),
                ("sys_s", "sys"),
                ("rss_bytes", "maximum resident set size"),
            ]:
                match = re.search(r"([0-9.]+)\s+" + unit + r"\b", log)
                assert match, f"/usr/bin/time -l must report {unit}"
                sample[key] = (float if key.endswith("_s") else int)(match.group(1))
            assert sample["instructions"] > 0
            runs.append(sample)
        stats[version] = {
            "correct_each": 780,
            "runs": runs,
            "median": {key: statistics.median(r[key] for r in runs) for key in runs[0]},
        }
    a, b = (stats[k]["median"] for k in ("before", "after"))
    stats["instruction_ratio"] = round(a["instructions"] / b["instructions"], 3)
    assert b["instructions"] * 10 <= min(a["instructions"], 97780626274), stats
    return stats


def main():
    tests = {"facts": facts, "depth": depth, "safety": safety, "speed": speed}
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("test", choices=["all", *tests])
    parser.add_argument("--before", type=Path, help="CLI built from " + BASE)
    parser.add_argument("--record", action="store_true")
    args = parser.parse_args()
    if args.record and (args.test != "all" or not args.before):
        parser.error("--record requires all and --before")
    subprocess.run(["lake", "build", "meta-ontology"], check=True, stdout=subprocess.DEVNULL)
    results = {"baseline": BASE}
    with tempfile.TemporaryDirectory(prefix="mol-transfer-") as temp:
        for name, test in tests.items():
            if args.test in ("all", name):
                result = test(Path(temp) / name, args.before)
                results[name] = result
                print(name, json.dumps(result, sort_keys=True), flush=True)
    if args.record:
        RESULTS.write_text(json.dumps(results, indent=2) + "\n")


if __name__ == "__main__":
    main()
