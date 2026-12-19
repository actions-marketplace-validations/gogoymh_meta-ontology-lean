"""Compare live apply_lean_mappings diagnostics with two real Lean exports."""
import asyncio
import hashlib
import json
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
    else:
        assert len(payload["skipped"]) == 2
        assert response["joins_skipped"] == payload["skipped"]


async def main(documents):
    with TemporaryDirectory() as temp:
        async with Client(build_server()) as client:
            for case in ("C7", "names"):
                root = Path(temp) / case
                report = root / "result/report.json"
                if case == "C7":
                    check(root, c7_graphs(FIRST, OVERLAP), True)
                else:
                    for doc in documents:
                        await client.call_tool("ingest_ontology_anything", {"payload": Path(doc).read_text()})
                    shutil.copytree(ROOT / "demo/trilogy/names", root)
                    subprocess.run([MO, "check", root, "--out", report.parent, "--no-kernel"], check=True)
                export = root / "export.json"
                subprocess.run([MO, "export", "--to", "auto-ontology-mcp", "--report", report,
                                "-o", export], check=True)
                raw = export.read_text()
                result = await client.call_tool("apply_lean_mappings", {"mappings": raw})
                verify(case, root, json.loads(raw), json.loads(result.content[0].text))
                detail = "1 fact conflict" if case == "C7" else "2 skipped joins"
                print(f"PASS {case} II->III diagnostics: {detail}, report and 2 source hashes, counts_match=true")


if __name__ == "__main__":
    asyncio.run(main(sys.argv[1:]))
