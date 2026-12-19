"""Exercise the public programs on a retroactive correction to contract C7."""
import asyncio
import json
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

FIRST = "2026-01-05T00:00:00Z"
CHANGE = "2026-02-10T00:00:00Z"
HANDOFF = "2026-02-10T09:00:00+09:00"
OVERLAP = "2026-02-11T00:00:00Z"
ROOT = Path(__file__).resolve().parents[1]


def check(root, graphs, conflict):
    for source, graph in zip(("original", "correction"), graphs):
        dest = root / "ontologies" / source / "property_graph.json"
        dest.parent.mkdir(parents=True)
        dest.write_text(json.dumps(graph))
    cmd = [ROOT / ".lake/build/bin/meta-ontology", "check", root, "--out", root / "result", "--lang", "en"]
    result = subprocess.run(cmd)
    assert result.returncode in (0, 1), result.returncode
    report = json.loads((root / "result/report.json").read_text())
    conflicts = report["fact_conflicts"]
    assert len(conflicts) == int(conflict), conflicts
    if conflict:
        item, = conflicts
        assert item["rules"] and item["level"] == "kernel proof" and item["property"] == "amount", item
        for side in (item["left"], item["right"]):
            index = ("original", "correction").index(side["source"])
            props = graphs[index]["entities"][0]["properties"]
            assert str(props["amount"]) in side["quote"]
            for key in ("recorded_at", "superseded_at"):
                assert side.get(key) == props.get(key), side


def c7_graphs(start, end):
    graphs = []
    for amount, a, b in [(100, start, end), (120, CHANGE if start else None, None)]:
        props = dict(name="C7", amount=amount, valid_from="2026-01-01")
        if a:
            props["recorded_at"] = a
        if b:
            props["superseded_at"] = b
        schema = dict(entity_types=[dict(name="Contract", keys=["name"], properties={
            "name": {"type": "string", "required": True}, "amount": {"type": "integer"}
        })], relation_types=[])
        graphs.append(dict(schema=schema, entities=[dict(id="c7", type="Contract", properties=props,
                           provenance=[dict(evidence=f"C7 amount {amount}", verified=True)])], relations=[]))
    return graphs


def verify(root):
    for index, (start, end, expected) in enumerate([
        (FIRST, HANDOFF, False), (FIRST, OVERLAP, True), (None, None, True),
        ("invalid", HANDOFF, True), (CHANGE, FIRST, True), (FIRST, "2026-02-10T00:00:00.00001Z", True),
    ]):
        check(root / str(index), c7_graphs(start, end), expected)


async def integration(root, binary, schema):
    from dataclasses import replace
    from fastmcp import Client
    from auto_ontology_mcp.config import Settings
    from auto_ontology_mcp.server import build_server
    from auto_ontology_mcp.service import OntologyService

    for case, end in [("correction", HANDOFF), ("overlap", OVERLAP)]:
        work = root / case
        work.mkdir()
        graphs, batches = [], []
        for source, row in [("original", f"C7,100,2026-01-01,{FIRST},{end}"),
                            ("correction", f"C7,120,2026-01-01,{CHANGE},")]:
            path = work / f"{source}.csv"
            path.write_text(f"name,amount,valid_from,recorded_at,superseded_at\n{row}\n")
            for fmt, dest in [("property_graph", graphs), ("auto_ontology_mcp", batches)]:
                result = subprocess.check_output([binary, "extract", path, "--offline", "--schema", schema,
                                                  "-m", "strict", "-f", fmt])
                dest.append(json.loads(result))
        check(work, graphs, case == "overlap")
        home = work / "home"
        settings = replace(Settings.from_env(), home=home, store_path=home / "store.db", vault=None, token=None)
        async with Client(build_server(settings, OntologyService(settings))) as client:
            for batch in reversed(batches):
                definition, = batch["entities"]
                await client.call_tool("define_entity", definition)
                records, = batch["records"]
                await client.call_tool("add_records", {**records, "source": batch["source"]})
            for date, amounts in [("01-04", []), ("01-31", [100]), ("02-10", [100, 120] if case == "overlap" else [120])]:
                result = await client.call_tool("read_fact", dict(entity="Contract", keys={"name": "C7"},
                    field="amount", valid_at="2026-01-15", known_at=f"2026-{date}T00:00:00Z"))
                out = json.loads(result.content[0].text)
                assert out["status"] == ["no_evidence", "confirmed", "conflict"][len(amounts)], out
                assert sorted(f["value"] for f in out["facts"]) == amounts, out
                for f in out["facts"]:
                    name = "original.csv" if f["value"] == 100 else "correction.csv"
                    assert f["source"] == name and f["locator"] and f"C7,{f['value']}," in f["evidence"], f


if __name__ == "__main__":
    with TemporaryDirectory() as directory:
        if sys.argv[1] == "verify":
            verify(Path(directory))
        else:
            asyncio.run(integration(Path(directory), *sys.argv[2:]))
