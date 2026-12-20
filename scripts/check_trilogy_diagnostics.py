"""Compare live apply_lean_mappings diagnostics and OA-299 -es joins with real Lean exports."""
import asyncio
import hashlib
import json
import os
import shutil
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

from fastmcp import Client
from auto_ontology_mcp.server import build_server
from check_trilogy_time import FIRST, OVERLAP, ROOT, c7_graphs, check

MO = ROOT / ".lake/build/bin/meta-ontology"


def fingerprint(path, label):
    return {"file": label, "sha256": hashlib.sha256(path.read_bytes()).hexdigest()}


def plural_fixtures(root, temp):
    """Build a contract 1.0 workspace pairing Address/Branch with PostalAddress/OfficeBranch,
    and return two Ontology Anything auto_ontology_mcp payloads (extracted via OA_BIN when set)."""
    groups = (
        ("group-a", [("Address", "addresses", ["Seoul", "Busan"]), ("Branch", "branches", ["Gangnam", "Pangyo"])]),
        ("group-b", [("PostalAddress", "postal_addresses", ["Seoul", "Busan"]), ("OfficeBranch", "office_branches", ["Gangnam", "Pangyo"])]),
    )
    oa_bin = os.environ.get("OA_BIN")
    payloads = []
    for gname, specs in groups:
        entity_types, entities = [], []
        idx = 0
        for ename, _table, vals in specs:
            entity_types.append({
                "name": ename,
                "keys": ["name"],
                "properties": {"name": {"type": "string", "required": True}},
            })
            for v in vals:
                idx += 1
                entities.append({"id": f"ent_{idx}", "type": ename, "properties": {"name": v}})
        dest = root / "ontologies" / gname / "property_graph.json"
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_text(json.dumps({
            "meta": {"contract": "ontology-anything-property-graph", "contract_version": "1.0"},
            "schema": {"entity_types": entity_types, "relation_types": [], "constraints": []},
            "entities": entities,
            "relations": [],
        }))
        if oa_bin and os.access(oa_bin, os.X_OK):
            work = Path(temp) / f"oa-{gname}"
            work.mkdir(parents=True, exist_ok=True)
            (t1, _, vs1), (t2, _, vs2) = specs
            schema_yaml = work / "schema.yaml"
            schema_yaml.write_text(
                "entity_types:\n"
                f"  - name: {t1}\n    keys: [name]\n    properties:\n      name: {{ type: string, required: true }}\n"
                f"  - name: {t2}\n    keys: [name]\n    properties:\n      name: {{ type: string, required: true }}\n"
            )
            data_csv = work / "data.csv"
            rows = [f"{t1},{t2}"] + [f"{a},{b}" for a, b in zip(vs1, vs2)]
            data_csv.write_text("\n".join(rows) + "\n")
            aom_out = work / "aom.json"
            subprocess.run(
                [oa_bin, "extract", data_csv, "--schema", schema_yaml, "--offline", "-m", "strict", "-f", "auto_ontology_mcp", "-o", aom_out],
                check=True,
                stderr=subprocess.DEVNULL,
            )
            payloads.append(aom_out.read_text())
        else:
            payloads.append(json.dumps({
                "source": {"title": f"plural-{gname}.csv"},
                "entities": [
                    {"name": ename, "table": table, "keys": ["name"], "columns": [{"name": "name", "type": "text", "required": True}]}
                    for ename, table, _ in specs
                ],
                "records": [{"entity": ename, "records": [{"name": v} for v in vals]} for ename, _, vals in specs],
            }))
    return payloads


def verify(case, root, payload, response):
    label = payload["derived_from"]
    provenance = response["derived_from"]
    report = root / "result/report.json"
    assert provenance["report"] == label["from"] == fingerprint(report, str(report))
    sources = [fingerprint(path, str(path.relative_to(root)))
               for path in sorted((root / "ontologies").glob("*/*.json"))]
    assert len(sources) == 2
    assert sources == [{k: src[k] for k in ("file", "sha256")} for src in label["sources"]]
    assert provenance["sources"] == sources and provenance["counts_match"] is True
    assert provenance["counts"] == label["counts"]
    if case == "C7":
        conflict, = payload["fact_conflicts"]
        assert conflict["entity_key"] == "C7" and conflict["property"] == "amount"
        assert response["fact_conflicts"] == payload["fact_conflicts"]
    elif case == "names":
        assert len(payload["skipped"]) == 2
        assert response["joins_skipped"] == payload["skipped"]
    else:
        assert payload["skipped"] == [] and "joins_skipped" not in response
        want = {
            frozenset(("addresses.name", "postal_addresses.name")),
            frozenset(("branches.name", "office_branches.name")),
        }
        got = {frozenset((j["source"], j["target"])) for j in payload["relationships"]}
        applied = {frozenset((j["source"], j["target"])) for j in response["mapping_verification"]["joins_applied"]}
        checked = response["data_verification"]["checked_joins"]
        assert got == want and applied == want, (got, applied, want)
        assert len(checked) == 2 and all(c["data_verified"] is True and c["containment"] == 1.0 for c in checked), checked


async def main(documents):
    with TemporaryDirectory() as temp:
        async with Client(build_server()) as client:
            for case in ("C7", "names", "plural"):
                root = Path(temp) / case
                report = root / "result/report.json"
                if case == "C7":
                    check(root, c7_graphs(FIRST, OVERLAP), True)
                elif case == "names":
                    for doc in documents:
                        await client.call_tool("ingest_ontology_anything", {"payload": Path(doc).read_text()})
                    shutil.copytree(ROOT / "demo/trilogy/names", root)
                    subprocess.run([MO, "check", root, "--out", report.parent, "--no-kernel"], check=True)
                else:
                    for raw_doc in plural_fixtures(root, temp):
                        await client.call_tool("ingest_ontology_anything", {"payload": raw_doc})
                    subprocess.run([MO, "check", root, "--out", report.parent, "--no-kernel"], check=True)
                export = root / "export.json"
                subprocess.run([MO, "export", "--to", "auto-ontology-mcp", "--report", report,
                                "-o", export], check=True)
                raw = export.read_text()
                result = await client.call_tool("apply_lean_mappings", {"mappings": raw})
                verify(case, root, json.loads(raw), json.loads(result.content[0].text))
                if case == "C7":
                    detail = "1 fact conflict"
                elif case == "names":
                    detail = "2 skipped joins"
                else:
                    detail = "2 -es joins (addresses, branches)"
                print(f"PASS {case} II->III diagnostics: {detail}, report and 2 source hashes, counts_match=true")


if __name__ == "__main__":
    asyncio.run(main(sys.argv[1:]))
