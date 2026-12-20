"""Unit tests for scripts/trilogy_loop.py (no external binaries required)."""

from __future__ import annotations

import json
import sys
import tempfile
import unittest
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence

sys.path.insert(0, str(Path(__file__).resolve().parent))

import trilogy_loop as tl


def _arg_value(cmd: Sequence[str], flag: str) -> Optional[str]:
    for i, tok in enumerate(cmd):
        if tok == flag and i + 1 < len(cmd):
            return cmd[i + 1]
    return None


class MockTrilogyRunner:
    """In-memory stand-in for `ontology-anything` and `meta-ontology` binaries."""

    def __init__(
        self,
        revise_rounds: int = 0,
        revise_onto: str = "med",
        report_payload: Optional[Dict[str, Any]] = None,
        check_exit_code: int = 0,
    ) -> None:
        self.revise_rounds = revise_rounds
        self.revise_onto = revise_onto
        self.report_payload = report_payload
        self.check_exit_code = check_exit_code
        self.commands: List[List[str]] = []
        self.check_calls = 0

    def __call__(
        self,
        cmd: Sequence[str],
        cwd: Optional[Path] = None,
        env: Optional[Dict[str, str]] = None,
    ) -> tl.CommandResult:
        cmd_list = list(cmd)
        self.commands.append(cmd_list)
        exe = cmd_list[0]
        sub = cmd_list[1] if len(cmd_list) > 1 else ""

        if exe == "ontology-anything" and sub == "extract":
            out_path = Path(_arg_value(cmd_list, "-o") or "")
            out_path.parent.mkdir(parents=True, exist_ok=True)
            fmt = _arg_value(cmd_list, "-f")
            mode = _arg_value(cmd_list, "-m")
            schema = _arg_value(cmd_list, "--schema")
            doc = {
                "format": fmt,
                "mode": mode,
                "source_file": cmd_list[2],
                "schema_used": schema,
            }
            out_path.write_text(json.dumps(doc), encoding="utf-8")
            return tl.CommandResult(0)

        if exe == "meta-ontology" and sub == "check":
            self.check_calls += 1
            out_dir = Path(_arg_value(cmd_list, "--out") or "")
            out_dir.mkdir(parents=True, exist_ok=True)
            schema_dir = out_dir / "schema"
            rev_file = schema_dir / f"{self.revise_onto}.json"

            schema_files: List[str] = []
            if self.check_calls <= self.revise_rounds:
                schema_dir.mkdir(parents=True, exist_ok=True)
                rev_file.write_text(
                    json.dumps(
                        {
                            "revision": self.check_calls,
                            "relation_types": [
                                {
                                    "name": "PRESCRIBED",
                                    "source": "Clinician",
                                    "target": "Medication",
                                }
                            ],
                        }
                    ),
                    encoding="utf-8",
                )
                schema_files = [f"schema/{self.revise_onto}.json"]
            elif rev_file.is_file():
                rev_file.unlink()

            report = (
                json.loads(json.dumps(self.report_payload))
                if self.report_payload is not None
                else {
                    "tool": {"name": "meta-ontology", "version": "1.0.0"},
                    "mappings": [],
                    "items": [],
                    "fact_conflicts": [],
                    "schema_review": {},
                }
            )
            report.setdefault("schema_review", {})["schema_files"] = schema_files
            (out_dir / "report.json").write_text(json.dumps(report), encoding="utf-8")
            (out_dir / "evidence.json").write_text(json.dumps({"mappings": []}), encoding="utf-8")
            return tl.CommandResult(self.check_exit_code)

        if exe == "meta-ontology" and sub == "export":
            out_path = Path(_arg_value(cmd_list, "-o") or "")
            out_path.parent.mkdir(parents=True, exist_ok=True)
            out_path.write_text(
                json.dumps({"save_concept": [], "set_relationship": [], "skipped": [], "fact_conflicts": []}),
                encoding="utf-8",
            )
            return tl.CommandResult(0)

        return tl.CommandResult(2, stderr=f"unexpected command: {cmd_list}")


class TrilogyLoopTest(unittest.TestCase):
    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory()
        self.root = Path(self._tmp.name)
        self.sources = self.root / "sources"
        self.work = self.root / "work"
        (self.sources / "group-a").mkdir(parents=True)
        (self.sources / "group-b").mkdir(parents=True)
        (self.sources / "group-a" / "doc1.csv").write_text("name\nAlice\n", encoding="utf-8")
        (self.sources / "group-b" / "doc1.csv").write_text("name\nBob\n", encoding="utf-8")

    def tearDown(self) -> None:
        self._tmp.cleanup()

    def test_incremental_change_detection_and_baseline(self) -> None:
        runner = MockTrilogyRunner()
        cfg = tl.TrilogyConfig(
            sources_dir=self.sources,
            work_dir=self.work,
            runner=runner,
        )

        # 1. Initial run extracts both sources and has no previous baseline
        r1 = tl.run_trilogy_loop(cfg)
        self.assertEqual(r1["status"], "ok")
        self.assertEqual(sorted(r1["extracted"]), ["group-a/doc1.csv", "group-b/doc1.csv"])
        self.assertIsNone(r1["baseline_used"])
        self.assertIsNotNone(r1["new_baseline"])
        self.assertTrue((self.work / "state.json").is_file())

        # 2. Second run with no changes skips extraction and check
        prev_cmd_count = len(runner.commands)
        r2 = tl.run_trilogy_loop(cfg)
        self.assertEqual(r2["status"], "no_changes")
        self.assertEqual(r2["extracted"], [])
        self.assertEqual(len(runner.commands), prev_cmd_count)

        # 3. Adding a new file extracts only the new file and passes --baseline
        (self.sources / "group-a" / "doc2.csv").write_text("name\nCarol\n", encoding="utf-8")
        runner.commands.clear()
        r3 = tl.run_trilogy_loop(cfg)
        self.assertEqual(r3["status"], "ok")
        self.assertEqual(r3["extracted"], ["group-a/doc2.csv"])
        self.assertEqual(r3["baseline_used"], r1["new_baseline"])
        check_cmds = [c for c in runner.commands if c[:2] == ["meta-ontology", "check"]]
        self.assertEqual(len(check_cmds), 1)
        self.assertEqual(_arg_value(check_cmds[0], "--baseline"), r1["new_baseline"])

        # 4. Modifying one source and deleting another cleans up stale outputs
        (self.sources / "group-b" / "doc1.csv").write_text("name\nBob Jr\n", encoding="utf-8")
        (self.sources / "group-a" / "doc2.csv").unlink()
        stale_pg = self.work / "ontologies" / "group-a" / "doc2_csv.property_graph.json"
        self.assertTrue(stale_pg.is_file())
        r4 = tl.run_trilogy_loop(cfg)
        self.assertEqual(r4["extracted"], ["group-b/doc1.csv"])
        self.assertEqual(r4["removed"], ["group-a/doc2.csv"])
        self.assertFalse(stale_pg.is_file())

        # 5. Adding a decision file triggers a re-check without re-extracting raw sources
        (self.work / "decisions").mkdir(parents=True, exist_ok=True)
        (self.work / "decisions" / "case1.json").write_text(
            json.dumps({"by": "ai", "cases": []}), encoding="utf-8"
        )
        r5 = tl.run_trilogy_loop(cfg)
        self.assertEqual(r5["status"], "ok")
        self.assertEqual(r5["extracted"], [])

    def test_schema_convergence_loop_and_shadow(self) -> None:
        med_src = self.root / "med_sources"
        (med_src / "med").mkdir(parents=True)
        (med_src / "med" / "notes.txt").write_text("Dr. Castell prescribed aspirin.", encoding="utf-8")
        (med_src / "med" / "schema.yaml").write_text("version: 1\n", encoding="utf-8")

        runner = MockTrilogyRunner(revise_rounds=2, revise_onto="med")
        cfg = tl.TrilogyConfig(
            sources_dir=med_src,
            work_dir=self.root / "med_work",
            enable_shadow=True,
            max_schema_iters=3,
            runner=runner,
        )
        res = tl.run_trilogy_loop(cfg)
        self.assertEqual(res["status"], "ok")
        self.assertEqual(res["schema_iterations"], 2)
        self.assertTrue(res["converged"])
        self.assertEqual(res["revised_ontologies"], ["med"])

        # Shadow extraction and --shadow flag were both used
        shadow_extracts = [
            c for c in runner.commands if c[:2] == ["ontology-anything", "extract"] and _arg_value(c, "-m") == "open"
        ]
        self.assertEqual(len(shadow_extracts), 1)
        check_cmds = [c for c in runner.commands if c[:2] == ["meta-ontology", "check"]]
        self.assertEqual(len(check_cmds), 3)
        self.assertIsNotNone(_arg_value(check_cmds[0], "--shadow"))

        # Re-extraction used the promoted revised schema
        promoted = (self.root / "med_work" / "schemas" / "med.json").resolve()
        self.assertTrue(promoted.is_file())
        re_extracts = [
            c
            for c in runner.commands
            if c[:2] == ["ontology-anything", "extract"] and _arg_value(c, "--schema") == str(promoted)
        ]
        # 2 rounds * (property_graph + auto_ontology_mcp) = 4 commands
        self.assertEqual(len(re_extracts), 4)

    def test_schema_convergence_respects_max_iters(self) -> None:
        med_src = self.root / "cap_sources"
        (med_src / "med").mkdir(parents=True)
        (med_src / "med" / "notes.txt").write_text("text", encoding="utf-8")

        runner = MockTrilogyRunner(revise_rounds=10, revise_onto="med")
        cfg = tl.TrilogyConfig(
            sources_dir=med_src,
            work_dir=self.root / "cap_work",
            max_schema_iters=3,
            runner=runner,
        )
        res = tl.run_trilogy_loop(cfg)
        self.assertEqual(res["schema_iterations"], 3)
        self.assertFalse(res["converged"])

    def test_ai_tasks_json_generation(self) -> None:
        report_payload = {
            "tool": {"name": "meta-ontology", "version": "1.0.0"},
            "mappings": [
                {
                    "id": "m_resid",
                    "source": "a:Buyer",
                    "target": "b:SideOne",
                    "proposed_relation": "same",
                    "relation": None,
                    "status": "unconfirmed",
                    "residual": True,
                    "reason": "symmetric",
                    "twin": "b:SideTwo",
                    "sentence": "Buyer (a) is the same as SideOne (b)",
                    "evidence": {"from": ["ai"], "confidence": 0.9},
                },
                {
                    "id": "m_conf",
                    "source": "a:Order",
                    "target": "b:Invoice",
                    "proposed_relation": "same",
                    "relation": None,
                    "status": "conflict",
                    "residual": False,
                    "reason": "data_disagrees",
                    "twin": None,
                    "sentence": "Order (a) is the same as Invoice (b)",
                    "evidence": {"from": ["declared"], "confidence": None},
                },
                {
                    "id": "m_ok",
                    "source": "a:Person",
                    "target": "b:Employee",
                    "proposed_relation": "same",
                    "relation": "same",
                    "status": "match",
                    "residual": False,
                    "reason": "",
                },
            ],
            "items": [
                {
                    "id": "it_self",
                    "kind": "self_contradiction",
                    "status": "conflict",
                    "title": "a contradicts itself",
                    "claim": "inconsistent",
                    "ontologies": ["a"],
                    "concepts": ["a:X"],
                    "mapping": None,
                    "action": "fix rule",
                }
            ],
            "fact_conflicts": [
                {
                    "id": "fc_1",
                    "kind": "attribute",
                    "entity_key": "Alex Chen",
                    "property": "title",
                    "cardinality": "functional",
                    "left": {"source": "group-a", "value": "CTO"},
                    "right": {"source": "group-b", "value": "VP"},
                }
            ],
            "schema_review": {},
        }
        runner = MockTrilogyRunner(report_payload=report_payload, check_exit_code=1)
        cfg = tl.TrilogyConfig(
            sources_dir=self.sources,
            work_dir=self.work,
            runner=runner,
        )
        res = tl.run_trilogy_loop(cfg)
        self.assertEqual(res["check_exit_code"], 1)
        self.assertEqual(
            res["ai_tasks_summary"],
            {"total": 4, "residual": 1, "conflict": 2, "fact_conflict": 1},
        )
        tasks_doc = json.loads(Path(res["ai_tasks_path"]).read_text(encoding="utf-8"))
        kinds = [t["kind"] for t in tasks_doc["tasks"]]
        self.assertEqual(
            kinds,
            [
                "resolve_residual",
                "resolve_conflict",
                "resolve_ontology_conflict",
                "resolve_fact_conflict",
            ],
        )
        resid_task = tasks_doc["tasks"][0]
        self.assertEqual(resid_task["twin"], "b:SideTwo")
        self.assertEqual(resid_task["decision_template"]["by"], "ai")
        self.assertIn("quote", resid_task["decision_template"]["cases"][0])
        self.assertIn("source", resid_task["decision_template"]["cases"][0])

    def test_dry_run_skips_store_and_state_mutation(self) -> None:
        events: List[str] = []
        runner = MockTrilogyRunner()
        cfg = tl.TrilogyConfig(
            sources_dir=self.sources,
            work_dir=self.work,
            dry_run=True,
            runner=runner,
            stage_hook=lambda _ctx: events.append("stage"),
            apply_hook=lambda _ctx: events.append("apply"),
            rollback_hook=lambda _ctx: events.append("rollback"),
        )
        res = tl.run_trilogy_loop(cfg)
        self.assertTrue(res["dry_run"])
        self.assertEqual(res["store_status"], "dry_run")
        self.assertEqual(events, [])
        self.assertFalse((self.work / "state.json").exists())
        self.assertTrue(Path(res["export_path"]).is_file())
        self.assertTrue(Path(res["ai_tasks_path"]).is_file())

    def test_staging_apply_and_rollback_hooks(self) -> None:
        events: List[str] = []
        runner = MockTrilogyRunner()
        cfg_ok = tl.TrilogyConfig(
            sources_dir=self.sources,
            work_dir=self.work,
            runner=runner,
            stage_hook=lambda _ctx: events.append("stage"),
            apply_hook=lambda _ctx: events.append("apply"),
            rollback_hook=lambda _ctx: events.append("rollback"),
        )
        res_ok = tl.run_trilogy_loop(cfg_ok)
        self.assertEqual(res_ok["store_status"], "applied")
        self.assertEqual(events, ["stage", "apply"])
        self.assertTrue((self.work / "state.json").is_file())

        # Trigger apply failure -> rollback hook runs and state is not updated
        rollback_events: List[str] = []
        (self.sources / "group-a" / "doc3.csv").write_text("name\nDave\n", encoding="utf-8")
        state_before = (self.work / "state.json").read_text(encoding="utf-8")

        def failing_apply(_ctx: Dict[str, Any]) -> None:
            rollback_events.append("apply_fail")
            raise RuntimeError("store connection lost")

        cfg_fail = tl.TrilogyConfig(
            sources_dir=self.sources,
            work_dir=self.work,
            runner=runner,
            stage_hook=lambda _ctx: rollback_events.append("stage"),
            apply_hook=failing_apply,
            rollback_hook=lambda ctx: rollback_events.append(f"rollback:{ctx.get('error')}"),
        )
        res_fail = tl.run_trilogy_loop(cfg_fail)
        self.assertEqual(res_fail["status"], "rolled_back")
        self.assertEqual(res_fail["store_status"], "rolled_back")
        self.assertEqual(rollback_events[0], "stage")
        self.assertEqual(rollback_events[1], "apply_fail")
        self.assertIn("store connection lost", rollback_events[2])
        self.assertEqual((self.work / "state.json").read_text(encoding="utf-8"), state_before)


class TestTrilogyStoreCompare(unittest.TestCase):
    def setUp(self) -> None:
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name)

    def tearDown(self) -> None:
        self.tmp.cleanup()

    def _run_compare(self, before_doc: Dict[str, Any], after_doc: Dict[str, Any]) -> str:
        import contextlib
        import io
        import trilogy_store

        bp = self.root / "before.json"
        ap = self.root / "after.json"
        bp.write_text(json.dumps(before_doc), encoding="utf-8")
        ap.write_text(json.dumps(after_doc), encoding="utf-8")
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            trilogy_store.compare("group-a", str(bp), str(ap))
        return buf.getvalue().strip()

    def _base_doc(self) -> Dict[str, Any]:
        return {
            "schema": {
                "entity_types": [
                    {"name": "Person", "keys": ["name"]},
                    {"name": "Project", "keys": ["name"]},
                ],
                "relation_types": [
                    {"name": "LEADS", "source": "Person", "target": "Project"},
                ],
            },
            "entities": [
                {"id": "e1", "type": "Person", "properties": {"name": "Alex Chen"}},
                {"id": "e2", "type": "Project", "properties": {"name": "Ontology Engine"}},
            ],
            "relations": [
                {"id": "r1", "type": "LEADS", "source_id": "e1", "target_id": "e2"},
            ],
        }

    def test_compare_preserves_reindexed_entities_and_extra_schema(self) -> None:
        before = self._base_doc()
        after = {
            "schema": {
                "entity_types": before["schema"]["entity_types"] + [{"name": "Team", "keys": ["name"]}],
                "relation_types": before["schema"]["relation_types"]
                + [{"name": "MEMBER_OF", "source": "Person", "target": "Team"}],
            },
            "entities": [
                {"id": "new_p", "type": "Person", "properties": {"name": "Alex Chen"}},
                {"id": "new_proj", "type": "Project", "properties": {"name": "Ontology Engine"}},
            ],
            "relations": [
                {"id": "r99", "type": "LEADS", "source_id": "new_p", "target_id": "new_proj"},
            ],
        }
        line = self._run_compare(before, after)
        self.assertTrue(line.startswith("III->I 1 "), line)

    def test_compare_rejects_changed_relation_type_endpoints(self) -> None:
        before = self._base_doc()
        after = json.loads(json.dumps(before))
        after["schema"]["relation_types"][0]["target"] = "Person"
        line = self._run_compare(before, after)
        self.assertTrue(line.startswith("III->I 0 "), line)

    def test_compare_rejects_changed_relation_endpoint_key_or_type(self) -> None:
        before = self._base_doc()
        after_key = json.loads(json.dumps(before))
        after_key["entities"][1]["properties"]["name"] = "Different Project"
        self.assertTrue(self._run_compare(before, after_key).startswith("III->I 0 "))

        after_type = json.loads(json.dumps(before))
        after_type["entities"][1]["type"] = "Person"
        self.assertTrue(self._run_compare(before, after_type).startswith("III->I 0 "))

        after_rel = json.loads(json.dumps(before))
        after_rel["relations"][0]["type"] = "WORKS_ON"
        self.assertTrue(self._run_compare(before, after_rel).startswith("III->I 0 "))


if __name__ == "__main__":
    unittest.main()
