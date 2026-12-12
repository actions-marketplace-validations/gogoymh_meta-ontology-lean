"""Two groups' Ontology Anything outputs in one auto-ontology-mcp store.
Usage: AUTO_ONTOLOGY_HOME=<empty scratch dir> python aom_checks.py <oa_repo>/tests/fixtures/aom/tool_schemas.json <export_out.json> <groupA.json> <groupB.json>
Run it with the Python of an auto-ontology-mcp checkout.
"""
import asyncio, json, sys
from fastmcp import Client
from auto_ontology_mcp.server import build_server

FIXTURE, EXPORT, DOCS = sys.argv[1], sys.argv[2], sys.argv[3:]
NAMES = ["define_entity", "add_records", "save_concept", "save_passages", "save_glossary"]
JOIN = "SELECT p.name FROM persons p JOIN employees e ON e.name = p.name"


def data(res):
    for attr in ("data", "structured_content"):
        v = getattr(res, attr, None)
        if v is not None:
            return v
    return str(res)


async def main():
    server = build_server()
    live = {t.name: t.parameters for t in await server.list_tools() if t.name in NAMES}
    fixture = json.load(open(FIXTURE))
    same = sum(json.dumps(live.get(n), sort_keys=True) == json.dumps(fixture.get(n), sort_keys=True) for n in NAMES)
    print(f"1. Tool argument schemas equal to the copies kept in Ontology Anything: {same} of {len(NAMES)}")
    async with Client(server) as c:
        async def call(name, args):
            try:
                return True, data(await c.call_tool(name, args))
            except Exception as e:  # noqa: BLE001
                return False, f"{type(e).__name__}: {str(e)[:200]}"

        tally = {}
        for path in DOCS:
            doc = json.load(open(path))
            src = doc.get("source")
            for tool, items in (("define_entity", doc.get("entities", [])),
                                ("add_records", [{**b, "source": src} for b in doc.get("records", [])]),
                                ("save_concept", [{**x, "source": src} for x in doc.get("concepts", [])])):
                for args in items:
                    good, _ = await call(tool, args)
                    t = tally.setdefault(tool, [0, 0])
                    t[0 if good else 1] += 1
            print("   loaded", path.rsplit("/", 2)[-2], "contract", doc["meta"].get("contract"), doc["meta"].get("contract_version"))
        print("2. Calls accepted [ok, failed]:", tally)

        good, r = await call("export_ontology", {"datasource": "knowledge", "format": "json"})
        open(EXPORT, "w").write(r["document"])
        ex = json.loads(r["document"])
        user = ("persons", "projects", "organizations", "employees", "products", "teams", "staffs")
        print("3. Export", ex["format"], "| user tables:", sorted(t["table"] for t in ex["tables"] if t["table"] in user),
              "| relationships between them:", sum(1 for x in ex["relationships"] if x["source"].split(".")[0] in user and x["target"].split(".")[0] in user))
        blob = json.dumps(ex)
        print("   schema detail found in the export:", {w: (w in blob) for w in ("schema.org", "subclass", "one_to_one", "irreflexive", "enum")})

        good, r = await call("run_sql", {"datasource": "knowledge", "sql": "SELECT COUNT(*) AS shared FROM persons p JOIN employees e ON e.name = p.name"})
        print("4. Cross-group join: rows", r.get("rows"), "| warnings", r.get("warnings"))
        good, r = await call("save_concept", {"name": "Person", "relations": [{"relation": "same_as", "target": "Employee", "description": "checked mapping (demo)"}]})
        good2, r2 = await call("run_sql", {"datasource": "knowledge", "sql": "SELECT from_term, relation, to_term FROM term_relations WHERE relation = 'same_as'"})
        print("5. Mapping written back as a typed relation:", "ok" if good else r, "|", r2.get("rows") if good2 else r2)
        good, r = await call("set_relationship", {"datasource": "knowledge", "action": "add", "source": "persons.name", "target": "employees.name",
                                                   "description": "Person same_as Employee (demo)"})
        rel = r.get("relationship", {}) if good else {}
        print("6. Join registered:", "ok" if good else r, "| cardinality", rel.get("cardinality"), "| containment", rel.get("containment"), "| evidence", rel.get("evidence"))
        good, r = await call("validate_sql", {"datasource": "knowledge", "sql": JOIN})
        print("7. The same join validated again: warnings", r.get("warnings"))


asyncio.run(main())
