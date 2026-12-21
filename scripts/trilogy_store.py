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
  reread <meta-ontology export> <check log> <report.json>
      III->II: meta-ontology check read the store's export_ontology document as
      an ontology; every mapping sent to apply_lean_mappings is read back as a
      'same' rule (sub both ways) or a subclass rule, every unread line has a
      reason, and there is no conflict, constraint violation or contradiction.

Every printed line is '<junction> <1|0> <detail>'; scripts/trilogy.sh turns it
into PASS, FAIL, KNOWN or FIXED.
"""
import asyncio
import json
import os
import sys
import tempfile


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

    await verify_trilogy_api(export, docs)


async def verify_trilogy_api(export, docs):
    """Verify the trilogy MCP tools (ingest_ontology_anything + apply_lean_mappings)
    in a fresh temporary store: 2x apply idempotency, verification_layer, and data_verification."""
    from fastmcp import Client
    from auto_ontology_mcp.server import build_server

    m = json.load(open(export, encoding="utf-8"))
    export_text = open(export, encoding="utf-8").read()
    prev_home = os.environ.get("AUTO_ONTOLOGY_HOME")
    with tempfile.TemporaryDirectory(prefix="trilogy-api-") as tmp_home:
        os.environ["AUTO_ONTOLOGY_HOME"] = tmp_home
        try:
            async with Client(build_server()) as c:
                async def call(name, args):
                    try:
                        return True, data(await c.call_tool(name, args))
                    except Exception as e:  # noqa: BLE001
                        return False, f"{type(e).__name__}: {' '.join(str(e).split())[:200]}"

                ingested, bad = 0, []
                for path in docs:
                    raw = open(path, encoding="utf-8").read()
                    good, r = await call("ingest_ontology_anything", {"payload": raw})
                    if good and isinstance(r, dict) and r.get("stage") == "ontology_anything_ingest":
                        ingested += 1
                    else:
                        bad.append(f"ingest_ontology_anything {os.path.basename(path)}: {r}")

                apply_res = None
                applied_ok = 0
                for run_idx in range(2):
                    good, r = await call("apply_lean_mappings", {"mappings": export_text, "datasource": "knowledge"})
                    if good and isinstance(r, dict) and r.get("stage") == "meta_ontology_lean_apply":
                        applied_ok += 1
                        apply_res = r
                    else:
                        bad.append(f"apply_lean_mappings run {run_idx + 1}: {r}")

                want_tr = [(norm(x["name"]), x["relation"], norm(x["target"])) for x in m.get("term_relations", [])]
                want_rel = [(x["source"], x["target"]) for x in m.get("relationships", [])]

                layer_ok = False
                data_ver_ok = False
                checked_joins = 0
                if apply_res is not None:
                    mv = apply_res.get("mapping_verification") or {}
                    dv = apply_res.get("data_verification") or {}
                    rels_applied = mv.get("relations_applied") or []
                    joins_applied = mv.get("joins_applied") or []
                    layer_ok = (
                        mv.get("layer") == "lean_mapping_verified"
                        and len(rels_applied) == len(want_tr)
                        and all(x.get("verification_layer") == "lean_mapping_verified" and x.get("proof_id") for x in rels_applied)
                        and len(joins_applied) == len(want_rel)
                        and all(x.get("verification_layer") == "lean_mapping_verified" and x.get("proof_id") for x in joins_applied)
                    )
                    cj = dv.get("checked_joins") or []
                    checked_joins = len(cj)
                    data_ver_ok = (
                        dv.get("layer") == "runtime_data_check"
                        and checked_joins == len(want_rel)
                    )

                good, r = await call("run_sql", {"datasource": "knowledge", "sql":
                    "SELECT from_term, relation, to_term, COUNT(*) FROM term_relations "
                    "WHERE relation IN ('same_as','is_a','overlaps','disjoint_with') GROUP BY 1,2,3"})
                rows = r.get("rows", []) if good and isinstance(r, dict) else []
                stored = {}
                for a, rel, b, n in rows:
                    k = (norm(a), rel, norm(b))
                    stored[k] = stored.get(k, 0) + n
                missing_tr = [w for w in want_tr if stored.get(w) != 1]

                good, r = await call("export_ontology", {"datasource": "knowledge", "format": "json"})
                jmiss = []
                if good and isinstance(r, dict) and "document" in r:
                    ex = json.loads(r["document"])
                    joins = [(x.get("source"), x.get("target")) for x in ex.get("relationships", [])]
                    jmiss = [j for j in want_rel if joins.count(j) + joins.count((j[1], j[0])) != 1]
                else:
                    bad.append(f"export_ontology: {r}")

                ok = not bad and layer_ok and data_ver_ok and not missing_tr and not jmiss
                detail = (
                    f"ingest_ontology_anything {ingested} of {len(docs)}; "
                    f"apply_lean_mappings {applied_ok} of 2 (idempotent: term_relations "
                    f"{len(want_tr) - len(missing_tr)} of {len(want_tr)}, relationships "
                    f"{len(want_rel) - len(jmiss)} of {len(want_rel)}); "
                    f"verification_layer=lean_mapping_verified ({'ok' if layer_ok else 'mismatch'}); "
                    f"data_verification checked_joins {checked_joins} of {len(want_rel)}"
                )
                if bad:
                    detail += f"; {bad[0]}"
                elif not layer_ok:
                    detail += "; verification_layer or proof_id check failed"
                elif not data_ver_ok:
                    detail += "; data_verification check failed"
                elif missing_tr:
                    detail += f"; term_relation not stored once: {missing_tr[0]}"
                elif jmiss:
                    detail += f"; relationship not stored once: {jmiss[0]}"
                say("II->III-trilogy", ok, detail)
        finally:
            if prev_home is None:
                os.environ.pop("AUTO_ONTOLOGY_HOME", None)
            else:
                os.environ["AUTO_ONTOLOGY_HOME"] = prev_home


def matches(report, expected):
    r = json.load(open(report, encoding="utf-8"))
    got = {(x["source"], x["target"]) for x in r.get("mappings", []) if x.get("status") == "match"}
    got |= {(b, a) for a, b in got}
    want = [tuple(line.split()) for line in open(expected, encoding="utf-8") if line.strip() and not line.startswith("#")]
    miss = [f"{a}={b}" for a, b in want if (a, b) not in got]
    say("I->II", not miss, f"{len(want) - len(miss)} of {len(want)} expected pairs are 'match'" + (f"; missing {', '.join(miss)}" if miss else ""))


def compare(*args):
    from collections import Counter

    def snapshot(p, side):
        with open(p, encoding="utf-8") as fh:
            d = json.load(fh)
        s = d.get("schema", {})
        ets = s.get("entity_types", [])
        rts_raw = s.get("relation_types", [])
        rels_raw = d.get("relations", [])
        counts = (len(ets), len(rts_raw), len(rels_raw))
        rts = {(rt.get("name"), rt.get("source"), rt.get("target")) for rt in rts_raw}
        type_keys = {}
        for et in ets:
            ks = (
                et.get("keys")
                or et.get("key_attributes")
                or [a["name"] for a in et.get("attributes", []) if isinstance(a, dict) and a.get("is_key")]
            )
            type_keys[et.get("name")] = list(ks)
        ents = {}
        for e in d.get("entities", []):
            etype = e.get("type")
            props = e.get("properties") or {}
            ks = type_keys.get(etype)
            if ks:
                kv = tuple((k, json.dumps(props.get(k), sort_keys=True, ensure_ascii=False)) for k in ks)
            elif props:
                kv = tuple((k, json.dumps(props[k], sort_keys=True, ensure_ascii=False)) for k in sorted(props))
            else:
                kv = (("_id", json.dumps(e.get("id"), sort_keys=True, ensure_ascii=False)),)
            ents[e.get("id")] = (etype, kv)
        rels = Counter()
        for r in rels_raw:
            sid, tid = r.get("source_id"), r.get("target_id")
            src = ents.get(sid, (f"<missing-{side}>", sid))
            tgt = ents.get(tid, (f"<missing-{side}>", tid))
            rels[(r.get("type"), src, tgt)] += 1
        return counts, rts, rels

    ok, parts = True, []
    for i in range(0, len(args), 3):
        g = args[i]
        b_cnt, b_rts, b_rels = snapshot(args[i + 1], "before")
        a_cnt, a_rts, a_rels = snapshot(args[i + 2], "after")
        miss_rts = sorted(b_rts - a_rts, key=str)
        miss_rels = list((b_rels - a_rels).elements())
        g_ok = all(y >= x for x, y in zip(b_cnt, a_cnt)) and not miss_rts and not miss_rels
        ok = ok and g_ok
        part = f"{g}: " + ", ".join(
            f"{n} {x} -> {y}" for n, x, y in zip(("entity types", "relation types", "relations"), b_cnt, a_cnt)
        )
        if miss_rts:
            part += f" (missing relation_type {miss_rts[0]})"
        if miss_rels:
            part += f" (missing relation {miss_rels[0]})"
        parts.append(part)
    say("III->I", ok, "; ".join(parts))


def reread(export, log, report):
    sent = json.load(open(export, encoding="utf-8")).get("term_relations", [])
    want = {"same_as": "sub both ways", "is_a": "sub"}
    lines = [x for x in open(log, encoding="utf-8").read().splitlines() if ": term relation " in x]
    # the store keeps a name as it likes ('StaffMember' as 'Staff Member'): compare as II->III does
    got = set()
    for x in lines:
        body, _, rules = x.split(": term relation ", 1)[1].rpartition(" as ")
        for rel in want:
            if f" {rel} " in body:
                a, _, b = body.partition(f" {rel} ")
                got.add((norm(a), rel, norm(b), rules))
    miss = [f"{m['name']} {m['relation']} {m['target']}" for m in sent
            if (norm(m["name"]), m["relation"], norm(m["target"]), want.get(m["relation"], "?")) not in got]
    r = json.load(open(report, encoding="utf-8"))
    ontos = r.get("ontologies", [])
    unread = [u for o in ontos for u in o.get("unread", [])]
    bare = [u for u in unread if ": " not in u]
    conflicts = r.get("summary", {}).get("status", {}).get("conflict", 0)
    cv = r.get("summary", {}).get("constraint_violations", 0)
    broken = [o["name"] for o in ontos if o.get("contradicts_itself")]
    rules = sum(o.get("rules", 0) for o in ontos)
    ok = bool(ontos) and all(o.get("style") == "auto-ontology-mcp" for o in ontos) and not miss and not bare \
        and conflicts == 0 and cv == 0 and not broken
    detail = (f"mappings read back {len(sent) - len(miss)} of {len(sent)}; {rules} rules; "
              f"unread {len(unread)} ({len(unread) - len(bare)} with a reason); conflicts {conflicts}; "
              f"constraint_violations {cv}; contradicts itself {len(broken)}")
    if miss:
        detail += f"; missing {', '.join(miss)}"
    say("III->II", ok, detail)


if __name__ == "__main__":
    mode, rest = sys.argv[1], sys.argv[2:]
    if mode == "store":
        asyncio.run(store(rest[0], rest[1], rest[2:]))
    elif mode == "matches":
        matches(*rest)
    elif mode == "compare":
        compare(*rest)
    elif mode == "reread":
        reread(*rest)
    else:
        sys.exit(f"unknown mode {mode}")
