"""Store side of scripts/trilogy.sh, run with the python of an auto-ontology-mcp checkout.
Grown from apply.py and loop_checks.py of the 2026-12-12 loop run.

  store <store export out> <meta-ontology export> <auto_ontology_mcp output>...
      Loads each group's Ontology Anything output into one empty store
      (AUTO_ONTOLOGY_HOME), applies the meta-ontology export as written, twice,
      and writes the store's export_ontology document. Prints two lines:
        I->III <ok 1|0> <detail>    every call of the groups' outputs accepted
        II->III <ok 1|0> <detail>   every exported call accepted, each mapping
                                    stored once as a typed relation (names compared
                                    without spaces or underscores, lowercased), each join
                                    stored once as a relationship
  matches <report.json> <expected file>
      I->II: the report's 'match' rows include every expected pair.
  compare <group> <property_graph before> <property_graph after> [<group> <before> <after>]...
      III->I: entity types, relation types and relations kept for each group
      after the store's schema is given back to Ontology Anything with --schema.

Every printed line is '<junction> <1|0> <detail>'; scripts/trilogy.sh turns it
into PASS, FAIL, KNOWN or FIXED.
"""
import asyncio
import json
import sys


def say(junction, ok, detail):
    print(f"{junction} {1 if ok else 0} {detail}", flush=True)


def norm(name):
    """A term name without spaces or underscores, lowercased."""
    return "".join(c for c in str(name) if c not in " _").lower()


def data(res):
    for attr in ("data", "structured_content"):
        v = getattr(res, attr, None)
        if v is not None:
            return v
    return str(res)


async def store(out, export, docs):
    from fastmcp import Client
    from auto_ontology_mcp.server import build_server

    async with Client(build_server()) as c:
        async def call(name, args):
            try:
                return True, data(await c.call_tool(name, args))
            except Exception as e:  # noqa: BLE001
                return False, f"{type(e).__name__}: {' '.join(str(e).split())[:200]}"

        # I -> III: the groups' outputs, as Ontology Anything wrote them
        done, failed = 0, []
        for path in docs:
            doc = json.load(open(path, encoding="utf-8"))
            src = doc.get("source")
            for tool, items in (("define_entity", doc.get("entities", [])),
                                ("add_records", [{**b, "source": src} for b in doc.get("records", [])]),
                                ("save_concept", [{**x, "source": src} for x in doc.get("concepts", [])])):
                for args in items:
                    good, r = await call(tool, args)
                    done += 1
                    if not good:
                        failed.append(f"{tool} {args.get('name') or args.get('entity')}: {r}")
        say("I->III", not failed, f"{done - len(failed)} of {done} calls accepted" + (f"; {failed[0]}" if failed else ""))

        # II -> III: the meta-ontology export, as written, applied twice
        m = json.load(open(export, encoding="utf-8"))
        calls, bad = 0, []
        for _ in range(2):
            for tool in ("save_concept", "set_relationship"):
                for args in m.get(tool, []):
                    good, r = await call(tool, args)
                    calls += 1
                    if not good:
                        bad.append(f"{tool} {args.get('name') or args.get('source')}: {r}")
        good, r = await call("run_sql", {"datasource": "knowledge", "sql":
            "SELECT from_term, relation, to_term, COUNT(*) FROM term_relations "
            "WHERE relation IN ('same_as','is_a','overlaps','disjoint_with') GROUP BY 1,2,3"})
        rows = r.get("rows", []) if good and isinstance(r, dict) else []
        # The store keeps a term under its display name ('StaffMember' -> 'Staff Member'),
        # so rows are summed by the normalized name of each end.
        stored = {}
        for a, rel, b, n in rows:
            k = (norm(a), rel, norm(b))
            stored[k] = stored.get(k, 0) + n
        want = [(norm(x["name"]), y["relation"], norm(y["target"]))
                for x in m.get("save_concept", []) for y in x.get("relations", [])]
        missing = [w for w in want if stored.get(w) != 1]
        good, r = await call("export_ontology", {"datasource": "knowledge", "format": "json"})
        if not good:
            say("II->III", False, f"export_ontology failed: {r}")
            return
        open(out, "w", encoding="utf-8").write(r["document"])
        ex = json.loads(r["document"])
        joins = [(x.get("source"), x.get("target")) for x in ex.get("relationships", [])]
        jwant = [(x["source"], x["target"]) for x in m.get("set_relationship", [])]
        jmiss = [j for j in jwant if joins.count(j) + joins.count((j[1], j[0])) != 1]
        skipped = len(m.get("skipped", []))
        ok = not bad and not missing and not jmiss
        detail = (f"{calls - len(bad)} of {calls} calls accepted (applied twice); mappings stored once "
                  f"{len(want) - len(missing)} of {len(want)}; joins stored once {len(jwant) - len(jmiss)} of {len(jwant)}; "
                  f"joins skipped {skipped}")
        if bad:
            detail += f"; {bad[0]}"
        elif missing:
            detail += f"; not stored once: {missing[0]}"
        elif jmiss:
            detail += f"; join not stored once: {jmiss[0]}"
        say("II->III", ok, detail)


def matches(report, expected):
    r = json.load(open(report, encoding="utf-8"))
    got = {(x["source"], x["target"]) for x in r.get("mappings", []) if x.get("status") == "match"}
    got |= {(b, a) for a, b in got}
    want = [tuple(line.split()) for line in open(expected, encoding="utf-8") if line.strip() and not line.startswith("#")]
    miss = [f"{a}={b}" for a, b in want if (a, b) not in got]
    say("I->II", not miss, f"{len(want) - len(miss)} of {len(want)} expected pairs are 'match'" + (f"; missing {', '.join(miss)}" if miss else ""))


def compare(*args):
    def counts(p):
        d = json.load(open(p, encoding="utf-8"))
        s = d.get("schema", {})
        return len(s.get("entity_types", [])), len(s.get("relation_types", [])), len(d.get("relations", []))
    ok, parts = True, []
    for i in range(0, len(args), 3):
        g, b, a = args[i], counts(args[i + 1]), counts(args[i + 2])
        ok = ok and all(y >= x for x, y in zip(b, a))
        parts.append(f"{g}: " + ", ".join(f"{n} {x} -> {y}" for n, x, y in zip(("entity types", "relation types", "relations"), b, a)))
    say("III->I", ok, "; ".join(parts))


if __name__ == "__main__":
    mode, rest = sys.argv[1], sys.argv[2:]
    if mode == "store":
        asyncio.run(store(rest[0], rest[1], rest[2:]))
    elif mode == "matches":
        matches(*rest)
    elif mode == "compare":
        compare(*rest)
    else:
        sys.exit(f"unknown mode {mode}")
