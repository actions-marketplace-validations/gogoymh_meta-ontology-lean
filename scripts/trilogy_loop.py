#!/usr/bin/env python3
"""Incremental autonomous Ontology Trilogy orchestrator.

Keeps track of source file hashes and the previous `--baseline` check output in a
state file (`state.json`) so only added or modified sources are re-extracted.

Loop stages:
  1. Incremental extraction (Stage I): invoke `ontology-anything` on changed
     sources (strict `property_graph`, `auto_ontology_mcp`, and optional open
     shadow `property_graph` for blind-spot detection).
  2. Formal check (Stage II): invoke `meta-ontology check --baseline <prev>`.
  3. Schema convergence: when `out/schema/<ontology>.json` is produced, promote
     the revised schema and re-extract/re-check affected ontologies up to N
     iterations (default 3) until convergence.
  4. Export & store reflection (Stage III): invoke
     `meta-ontology export --to auto-ontology-mcp`, then run optional
     staging/apply/rollback hooks (or skip mutations in `--dry-run` mode).
  5. AI task queue: emit remaining `residual`, `conflict`, and `fact_conflict`
     items to `out/ai_tasks.json` with evidence-backed `decisions/` templates.
"""

from __future__ import annotations

import argparse
import dataclasses
import datetime
import hashlib
import json
import os
import shlex
import shutil
import subprocess
import sys
from pathlib import Path
from typing import Any, Callable, Dict, List, Optional, Sequence, Tuple

SCHEMA_FILENAMES = ("schema.yaml", "schema.yml", "schema.json")
AUX_DIRS = ("decisions", "mappings", "layers")


@dataclasses.dataclass
class CommandResult:
    returncode: int
    stdout: str = ""
    stderr: str = ""


RunnerFn = Callable[[Sequence[str], Optional[Path], Optional[Dict[str, str]]], CommandResult]
HookFn = Callable[[Dict[str, Any]], None]


def default_runner(
    cmd: Sequence[str],
    cwd: Optional[Path] = None,
    env: Optional[Dict[str, str]] = None,
) -> CommandResult:
    merged_env = os.environ.copy()
    if env:
        merged_env.update(env)
    proc = subprocess.run(
        list(cmd),
        cwd=str(cwd) if cwd else None,
        env=merged_env,
        capture_output=True,
        text=True,
        check=False,
    )
    return CommandResult(proc.returncode, proc.stdout, proc.stderr)


@dataclasses.dataclass
class TrilogyConfig:
    sources_dir: Path
    work_dir: Path
    out_dir: Optional[Path] = None
    state_file: Optional[Path] = None
    oa_bin: str = "ontology-anything"
    mo_bin: str = "meta-ontology"
    aom_python: Optional[str] = None
    enable_shadow: bool = False
    offline: bool = True
    lang: str = "en"
    no_kernel: bool = False
    max_schema_iters: int = 3
    dry_run: bool = False
    force: bool = False
    stage_cmd: Optional[str] = None
    apply_cmd: Optional[str] = None
    rollback_cmd: Optional[str] = None
    runner: RunnerFn = default_runner
    stage_hook: Optional[HookFn] = None
    apply_hook: Optional[HookFn] = None
    rollback_hook: Optional[HookFn] = None

    def resolved_out_dir(self) -> Path:
        return (self.out_dir or (self.work_dir / "out")).resolve()

    def resolved_state_file(self) -> Path:
        return (self.state_file or (self.work_dir / "state.json")).resolve()


@dataclasses.dataclass
class SourceEntry:
    rel_key: str
    ontology: str
    path: Path
    sha256: str
    schema_path: Optional[Path]
    schema_sha256: str


@dataclasses.dataclass
class ChangeSet:
    added: List[SourceEntry]
    modified: List[SourceEntry]
    removed: List[str]
    unchanged: List[SourceEntry]
    aux_changed: bool

    @property
    def changed(self) -> List[SourceEntry]:
        return self.added + self.modified

    @property
    def has_changes(self) -> bool:
        return bool(self.added or self.modified or self.removed or self.aux_changed)


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def compute_aux_hash(work_dir: Path) -> str:
    h = hashlib.sha256()
    for sub in AUX_DIRS:
        base = work_dir / sub
        if not base.is_dir():
            continue
        for p in sorted(base.rglob("*")):
            if p.is_file() and not p.name.startswith("."):
                rel = p.relative_to(work_dir).as_posix()
                h.update(rel.encode("utf-8"))
                h.update(b"\0")
                h.update(sha256_file(p).encode("ascii"))
                h.update(b"\n")
    return h.hexdigest()


def load_state(state_file: Path) -> Dict[str, Any]:
    if not state_file.is_file():
        return {
            "version": 1,
            "last_run_id": None,
            "last_baseline": None,
            "aux_hash": "",
            "sources": {},
            "schemas": {},
        }
    with state_file.open("r", encoding="utf-8") as fh:
        data = json.load(fh)
    data.setdefault("version", 1)
    data.setdefault("last_run_id", None)
    data.setdefault("last_baseline", None)
    data.setdefault("aux_hash", "")
    data.setdefault("sources", {})
    data.setdefault("schemas", {})
    return data


def save_state(state_file: Path, state: Dict[str, Any]) -> None:
    state_file.parent.mkdir(parents=True, exist_ok=True)
    tmp = state_file.with_suffix(state_file.suffix + ".tmp")
    with tmp.open("w", encoding="utf-8") as fh:
        json.dump(state, fh, indent=2, sort_keys=True)
        fh.write("\n")
    os.replace(tmp, state_file)


def find_source_schema(onto_dir: Path, state_schemas: Dict[str, str], onto_name: str) -> Optional[Path]:
    promoted = state_schemas.get(onto_name)
    if promoted:
        p = Path(promoted)
        if p.is_file():
            return p
    for name in SCHEMA_FILENAMES:
        cand = onto_dir / name
        if cand.is_file():
            return cand
    return None


def safe_stem(rel_inside_onto: str) -> str:
    cleaned = rel_inside_onto.replace("/", "__").replace("\\", "__")
    return cleaned.replace(".", "_")


def expected_outputs(work_dir: Path, onto_name: str, rel_inside_onto: str) -> Dict[str, Path]:
    stem = safe_stem(rel_inside_onto)
    return {
        "property_graph": work_dir / "ontologies" / onto_name / f"{stem}.property_graph.json",
        "aom": work_dir / "aom" / onto_name / f"{stem}.aom.json",
        "shadow": work_dir / "shadow" / onto_name / f"{stem}.shadow.json",
    }


def discover_sources(
    sources_dir: Path,
    state_schemas: Dict[str, str],
) -> Dict[str, SourceEntry]:
    entries: Dict[str, SourceEntry] = {}
    if not sources_dir.is_dir():
        return entries
    for onto_dir in sorted(p for p in sources_dir.iterdir() if p.is_dir() and not p.name.startswith(".")):
        onto_name = onto_dir.name
        schema_path = find_source_schema(onto_dir, state_schemas, onto_name)
        schema_hash = sha256_file(schema_path) if schema_path else ""
        for p in sorted(onto_dir.rglob("*")):
            if not p.is_file():
                continue
            if any(part.startswith(".") for part in p.relative_to(onto_dir).parts):
                continue
            if p.parent == onto_dir and p.name in SCHEMA_FILENAMES:
                continue
            rel_inside = p.relative_to(onto_dir).as_posix()
            rel_key = f"{onto_name}/{rel_inside}"
            entries[rel_key] = SourceEntry(
                rel_key=rel_key,
                ontology=onto_name,
                path=p.resolve(),
                sha256=sha256_file(p),
                schema_path=schema_path.resolve() if schema_path else None,
                schema_sha256=schema_hash,
            )
    return entries


def detect_changes(
    cfg: TrilogyConfig,
    state: Dict[str, Any],
) -> ChangeSet:
    current = discover_sources(cfg.sources_dir, state.get("schemas", {}))
    prev_sources: Dict[str, Dict[str, Any]] = state.get("sources", {})
    added: List[SourceEntry] = []
    modified: List[SourceEntry] = []
    unchanged: List[SourceEntry] = []
    removed: List[str] = [k for k in sorted(prev_sources.keys()) if k not in current]

    for key, entry in current.items():
        prev = prev_sources.get(key)
        rel_inside = key.split("/", 1)[1]
        outs = expected_outputs(cfg.work_dir, entry.ontology, rel_inside)
        missing_out = not outs["property_graph"].is_file() or not outs["aom"].is_file()
        if cfg.enable_shadow and not outs["shadow"].is_file():
            missing_out = True
        if prev is None:
            added.append(entry)
        elif (
            cfg.force
            or prev.get("sha256") != entry.sha256
            or prev.get("schema_sha256") != entry.schema_sha256
            or missing_out
        ):
            modified.append(entry)
        else:
            unchanged.append(entry)

    aux_hash = compute_aux_hash(cfg.work_dir)
    aux_changed = bool(aux_hash != state.get("aux_hash", ""))
    return ChangeSet(
        added=added,
        modified=modified,
        removed=removed,
        unchanged=unchanged,
        aux_changed=aux_changed,
    )


def _run_checked(
    cfg: TrilogyConfig,
    cmd: Sequence[str],
    label: str,
    allowed_codes: Tuple[int, ...] = (0,),
    env: Optional[Dict[str, str]] = None,
) -> CommandResult:
    res = cfg.runner(cmd, cfg.work_dir, env)
    if res.returncode not in allowed_codes:
        detail = (res.stderr or res.stdout).strip()
        raise RuntimeError(f"{label} failed (exit {res.returncode}): {detail}")
    return res


def extract_entry(
    cfg: TrilogyConfig,
    entry: SourceEntry,
    schema_override: Optional[Path] = None,
    include_shadow: Optional[bool] = None,
) -> Dict[str, str]:
    rel_inside = entry.rel_key.split("/", 1)[1]
    outs = expected_outputs(cfg.work_dir, entry.ontology, rel_inside)
    for p in outs.values():
        p.parent.mkdir(parents=True, exist_ok=True)

    schema_path = schema_override or entry.schema_path
    common_flags: List[str] = []
    if cfg.offline:
        common_flags.append("--offline")

    def build_cmd(mode: str, fmt: str, out_path: Path, use_schema: bool) -> List[str]:
        cmd = [cfg.oa_bin, "extract", str(entry.path)]
        if use_schema and schema_path is not None:
            cmd.extend(["--schema", str(schema_path)])
        cmd.extend(common_flags)
        cmd.extend(["-m", mode, "-f", fmt, "-o", str(out_path)])
        return cmd

    _run_checked(
        cfg,
        build_cmd("strict", "property_graph", outs["property_graph"], use_schema=True),
        f"extract property_graph ({entry.rel_key})",
    )
    _run_checked(
        cfg,
        build_cmd("strict", "auto_ontology_mcp", outs["aom"], use_schema=True),
        f"extract auto_ontology_mcp ({entry.rel_key})",
    )

    do_shadow = cfg.enable_shadow if include_shadow is None else include_shadow
    record: Dict[str, str] = {
        "property_graph": str(outs["property_graph"].resolve()),
        "aom": str(outs["aom"].resolve()),
    }
    if do_shadow:
        _run_checked(
            cfg,
            build_cmd("open", "property_graph", outs["shadow"], use_schema=False),
            f"extract shadow ({entry.rel_key})",
        )
        record["shadow"] = str(outs["shadow"].resolve())
    return record


def run_meta_check(
    cfg: TrilogyConfig,
    out_dir: Path,
    baseline_dir: Optional[Path],
) -> Tuple[CommandResult, Dict[str, Any]]:
    out_dir.mkdir(parents=True, exist_ok=True)
    cmd = [cfg.mo_bin, "check", str(cfg.work_dir), "--out", str(out_dir), "--lang", cfg.lang]
    if baseline_dir and (baseline_dir / "report.json").is_file():
        cmd.extend(["--baseline", str(baseline_dir)])
    shadow_dir = cfg.work_dir / "shadow"
    if cfg.enable_shadow and shadow_dir.is_dir():
        cmd.extend(["--shadow", str(shadow_dir)])
    if cfg.no_kernel:
        cmd.append("--no-kernel")

    res = _run_checked(cfg, cmd, "meta-ontology check", allowed_codes=(0, 1))
    report_path = out_dir / "report.json"
    if not report_path.is_file():
        raise RuntimeError(f"meta-ontology check produced no report at {report_path}")
    with report_path.open("r", encoding="utf-8") as fh:
        report = json.load(fh)
    return res, report


def find_revised_schemas(out_dir: Path, report: Dict[str, Any]) -> Dict[str, Path]:
    revised: Dict[str, Path] = {}
    schema_dir = out_dir / "schema"
    if schema_dir.is_dir():
        for p in sorted(schema_dir.glob("*.json")):
            if p.is_file():
                revised[p.stem] = p.resolve()
    for rel in report.get("schema_review", {}).get("schema_files", []):
        p = (out_dir / rel).resolve()
        if p.is_file():
            revised[p.stem] = p
    return revised


def run_meta_export(cfg: TrilogyConfig, out_dir: Path) -> Path:
    export_path = out_dir / "export.json"
    cmd = [
        cfg.mo_bin,
        "export",
        "--to",
        "auto-ontology-mcp",
        "--report",
        str(out_dir / "report.json"),
        "-o",
        str(export_path),
    ]
    _run_checked(cfg, cmd, "meta-ontology export")
    return export_path


def _run_hook(
    cfg: TrilogyConfig,
    hook_name: str,
    hook_fn: Optional[HookFn],
    hook_cmd: Optional[str],
    ctx: Dict[str, Any],
) -> None:
    if hook_fn is not None:
        hook_fn(ctx)
    if hook_cmd:
        env = {
            "TRILOGY_WORK_DIR": str(cfg.work_dir),
            "TRILOGY_OUT_DIR": str(ctx["out_dir"]),
            "TRILOGY_EXPORT_JSON": str(ctx["export_path"]),
            "TRILOGY_AOM_FILES": os.pathsep.join(ctx.get("aom_files", [])),
        }
        _run_checked(cfg, shlex.split(hook_cmd), f"store {hook_name} hook", env=env)


def reflect_to_store(
    cfg: TrilogyConfig,
    out_dir: Path,
    export_path: Path,
    aom_files: List[str],
) -> str:
    if cfg.dry_run:
        return "dry_run"

    has_store_target = bool(
        cfg.stage_hook
        or cfg.stage_cmd
        or cfg.apply_hook
        or cfg.apply_cmd
        or cfg.aom_python
    )
    if not has_store_target:
        return "exported_only"

    ctx: Dict[str, Any] = {
        "work_dir": str(cfg.work_dir),
        "out_dir": str(out_dir),
        "export_path": str(export_path),
        "aom_files": list(aom_files),
    }

    _run_hook(cfg, "stage", cfg.stage_hook, cfg.stage_cmd, ctx)

    try:
        if cfg.apply_hook is not None or cfg.apply_cmd:
            _run_hook(cfg, "apply", cfg.apply_hook, cfg.apply_cmd, ctx)
        elif cfg.aom_python:
            store_script = Path(__file__).resolve().parent / "trilogy_store.py"
            store_export = out_dir / "store-export.json"
            cmd = [cfg.aom_python, str(store_script), "store", str(store_export), str(export_path), *aom_files]
            _run_checked(cfg, cmd, "auto-ontology-mcp store apply")
    except Exception as exc:
        if cfg.rollback_hook is not None or cfg.rollback_cmd:
            ctx["error"] = str(exc)
            _run_hook(cfg, "rollback", cfg.rollback_hook, cfg.rollback_cmd, ctx)
            return "rolled_back"
        raise

    return "applied"


def build_ai_tasks(
    report: Dict[str, Any],
    report_path: Path,
    decisions_dir: Path,
) -> Dict[str, Any]:
    tasks: List[Dict[str, Any]] = []
    residual_count = 0
    conflict_count = 0
    fact_conflict_count = 0

    for m in report.get("mappings", []):
        is_residual = bool(m.get("residual"))
        is_conflict = m.get("status") == "conflict"
        if not is_residual and not is_conflict:
            continue

        src = m.get("source", "")
        tgt = m.get("target", "")
        mid = m.get("id", "")
        if is_conflict:
            conflict_count += 1
            kind = "resolve_conflict"
            priority = "high"
            action = (
                "Re-investigate source documents or database records for this conflicting "
                "mapping, verify class membership with a concrete quote or record_key, and "
                "submit an evidence-backed case JSON to decisions/."
            )
        else:
            residual_count += 1
            kind = "resolve_residual"
            priority = "medium"
            action = (
                "Re-investigate source documents or database records to distinguish this "
                "residual candidate (e.g. symmetric twin or data/definition disagreement) "
                "and submit an evidence-backed case JSON to decisions/."
            )

        tasks.append(
            {
                "task_id": f"{kind}:{mid or f'{src}|{tgt}'}",
                "kind": kind,
                "priority": priority,
                "mapping_id": mid,
                "source": src,
                "target": tgt,
                "proposed_relation": m.get("proposed_relation"),
                "relation": m.get("relation"),
                "status": m.get("status"),
                "reason": m.get("reason", ""),
                "twin": m.get("twin"),
                "sentence": m.get("sentence", ""),
                "evidence": m.get("evidence", {}),
                "recommended_action": action,
                "decision_template": {
                    "by": "ai",
                    "cases": [
                        {
                            "id": "<entity_or_record_key>",
                            "in": [src] if src else [],
                            "not_in": [tgt] if tgt else [],
                            "quote": "<exact supporting quote from source document>",
                            "source": "<source document path or URI>",
                        }
                    ],
                },
            }
        )

    for it in report.get("items", []):
        if it.get("status") == "conflict" and it.get("mapping") is None:
            conflict_count += 1
            tasks.append(
                {
                    "task_id": f"resolve_ontology_conflict:{it.get('id', '')}",
                    "kind": "resolve_ontology_conflict",
                    "priority": "high",
                    "item_id": it.get("id", ""),
                    "item_kind": it.get("kind", ""),
                    "title": it.get("title", ""),
                    "claim": it.get("claim", ""),
                    "ontologies": it.get("ontologies", []),
                    "concepts": it.get("concepts", []),
                    "action": it.get("action", ""),
                    "recommended_action": (
                        "Inspect the minimal conflicting rules in the ontology source files "
                        "and resolve the contradiction before re-running the loop."
                    ),
                }
            )

    for fc in report.get("fact_conflicts", []):
        fact_conflict_count += 1
        tasks.append(
            {
                "task_id": f"resolve_fact_conflict:{fc.get('id', '')}",
                "kind": "resolve_fact_conflict",
                "priority": "high",
                "fact_conflict_id": fc.get("id", ""),
                "entity_key": fc.get("entity_key", ""),
                "property": fc.get("property", ""),
                "cardinality": fc.get("cardinality", ""),
                "left": fc.get("left", {}),
                "right": fc.get("right", {}),
                "recommended_action": (
                    "Check authoritative source records or temporal validity windows for "
                    "this conflicting attribute/relation value and submit a verified case "
                    "or updated source extract."
                ),
            }
        )

    return {
        "version": 1,
        "generated_at": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "report_path": str(report_path),
        "decisions_dir": str(decisions_dir),
        "summary": {
            "total": len(tasks),
            "residual": residual_count,
            "conflict": conflict_count,
            "fact_conflict": fact_conflict_count,
        },
        "tasks": tasks,
    }


def write_ai_tasks(out_dir: Path, decisions_dir: Path, report: Dict[str, Any]) -> Tuple[Path, Dict[str, Any]]:
    payload = build_ai_tasks(report, out_dir / "report.json", decisions_dir)
    out_path = out_dir / "ai_tasks.json"
    out_dir.mkdir(parents=True, exist_ok=True)
    with out_path.open("w", encoding="utf-8") as fh:
        json.dump(payload, fh, indent=2, ensure_ascii=False)
        fh.write("\n")
    return out_path, payload


def snapshot_baseline(work_dir: Path, out_dir: Path, run_id: str) -> Path:
    dest = work_dir / "baselines" / run_id
    dest.mkdir(parents=True, exist_ok=True)
    for name in ("report.json", "evidence.json"):
        src = out_dir / name
        if src.is_file():
            shutil.copy2(src, dest / name)
    return dest.resolve()


def run_trilogy_loop(cfg: TrilogyConfig) -> Dict[str, Any]:
    cfg.work_dir = cfg.work_dir.resolve()
    cfg.sources_dir = cfg.sources_dir.resolve()
    out_dir = cfg.resolved_out_dir()
    state_file = cfg.resolved_state_file()

    cfg.work_dir.mkdir(parents=True, exist_ok=True)
    state = load_state(state_file)
    changes = detect_changes(cfg, state)

    prev_baseline_str = state.get("last_baseline")
    prev_baseline = Path(prev_baseline_str) if prev_baseline_str else None
    run_id = datetime.datetime.now(datetime.timezone.utc).strftime("%Y%m%dT%H%M%S%fZ")

    if not changes.has_changes and not cfg.force and (out_dir / "report.json").is_file():
        return {
            "run_id": run_id,
            "status": "no_changes",
            "dry_run": cfg.dry_run,
            "extracted": [],
            "removed": [],
            "baseline_used": str(prev_baseline) if prev_baseline else None,
            "schema_iterations": 0,
            "converged": True,
            "revised_ontologies": [],
            "store_status": "skipped",
            "ai_tasks_path": str(out_dir / "ai_tasks.json"),
        }

    # Clean up outputs for removed sources (skipped in dry-run)
    new_sources_state: Dict[str, Dict[str, Any]] = dict(state.get("sources", {}))
    for removed_key in changes.removed:
        old_rec = new_sources_state.pop(removed_key, {})
        if not cfg.dry_run:
            for field in ("property_graph", "aom", "shadow"):
                p = old_rec.get(field)
                if p and Path(p).is_file():
                    Path(p).unlink()

    # Stage I: incremental extraction of added/modified sources
    extracted_keys: List[str] = []
    for entry in changes.changed:
        outs = extract_entry(cfg, entry)
        extracted_keys.append(entry.rel_key)
        new_sources_state[entry.rel_key] = {
            "ontology": entry.ontology,
            "sha256": entry.sha256,
            "schema_sha256": entry.schema_sha256,
            **outs,
        }

    # Stage II: check with --baseline <prev> + schema convergence loop
    check_res, report = run_meta_check(cfg, out_dir, prev_baseline)
    schema_iterations = 0
    revised_ontologies: List[str] = []
    new_schemas_state: Dict[str, str] = dict(state.get("schemas", {}))
    all_entries = discover_sources(cfg.sources_dir, new_schemas_state)

    while schema_iterations < cfg.max_schema_iters:
        revised = find_revised_schemas(out_dir, report)
        if not revised:
            break
        schema_iterations += 1
        promoted_dir = cfg.work_dir / "schemas"
        promoted_dir.mkdir(parents=True, exist_ok=True)
        for onto_name, rev_path in sorted(revised.items()):
            dest_schema = promoted_dir / f"{onto_name}.json"
            shutil.copy2(rev_path, dest_schema)
            new_schemas_state[onto_name] = str(dest_schema.resolve())
            if onto_name not in revised_ontologies:
                revised_ontologies.append(onto_name)
            schema_hash = sha256_file(dest_schema)
            for entry in all_entries.values():
                if entry.ontology != onto_name:
                    continue
                outs = extract_entry(cfg, entry, schema_override=dest_schema, include_shadow=False)
                prev_shadow = new_sources_state.get(entry.rel_key, {}).get("shadow")
                rec = {
                    "ontology": entry.ontology,
                    "sha256": entry.sha256,
                    "schema_sha256": schema_hash,
                    **outs,
                }
                if prev_shadow:
                    rec["shadow"] = prev_shadow
                new_sources_state[entry.rel_key] = rec
        check_res, report = run_meta_check(cfg, out_dir, prev_baseline)

    converged = not bool(find_revised_schemas(out_dir, report))

    # Stage III: export & store reflection
    export_path = run_meta_export(cfg, out_dir)
    aom_files = [
        rec["aom"]
        for _, rec in sorted(new_sources_state.items())
        if rec.get("aom") and Path(rec["aom"]).is_file()
    ]
    store_status = reflect_to_store(cfg, out_dir, export_path, aom_files)

    # Stage IV: AI task queue for remaining residual and conflict items
    ai_tasks_path, ai_tasks_payload = write_ai_tasks(out_dir, cfg.work_dir / "decisions", report)

    # Persist baseline and state only on non-dry-run successful reflection
    new_baseline: Optional[Path] = prev_baseline
    if not cfg.dry_run and store_status != "rolled_back":
        new_baseline = snapshot_baseline(cfg.work_dir, out_dir, run_id)
        updated_state = {
            "version": 1,
            "last_run_id": run_id,
            "last_baseline": str(new_baseline),
            "aux_hash": compute_aux_hash(cfg.work_dir),
            "sources": new_sources_state,
            "schemas": new_schemas_state,
        }
        save_state(state_file, updated_state)

    return {
        "run_id": run_id,
        "status": "rolled_back" if store_status == "rolled_back" else "ok",
        "dry_run": cfg.dry_run,
        "check_exit_code": check_res.returncode,
        "extracted": extracted_keys,
        "removed": changes.removed,
        "baseline_used": str(prev_baseline) if prev_baseline else None,
        "new_baseline": str(new_baseline) if new_baseline else None,
        "schema_iterations": schema_iterations,
        "converged": converged,
        "revised_ontologies": revised_ontologies,
        "export_path": str(export_path),
        "store_status": store_status,
        "ai_tasks_path": str(ai_tasks_path),
        "ai_tasks_summary": ai_tasks_payload["summary"],
    }


def parse_args(argv: Optional[Sequence[str]] = None) -> argparse.Namespace:
    p = argparse.ArgumentParser(
        description="Incremental autonomous Ontology Trilogy orchestrator."
    )
    p.add_argument("--sources", required=True, type=Path, help="Folder of <ontology>/<source files>")
    p.add_argument("--work", required=True, type=Path, help="Workspace and state folder")
    p.add_argument("--out", type=Path, default=None, help="Output folder (default: <work>/out)")
    p.add_argument("--state", type=Path, default=None, help="State JSON file (default: <work>/state.json)")
    p.add_argument("--oa", default="ontology-anything", help="Path to ontology-anything binary")
    p.add_argument("--mo", default="meta-ontology", help="Path to meta-ontology binary")
    p.add_argument("--aom-python", default=None, help="Python executable for auto-ontology-mcp store")
    p.add_argument("--shadow", action="store_true", help="Also run open/shadow extraction for blind-spot review")
    p.add_argument("--online", action="store_true", help="Do not pass --offline to ontology-anything")
    p.add_argument("--lang", choices=("en", "ko"), default="en", help="Report language")
    p.add_argument("--no-kernel", action="store_true", help="Pass --no-kernel to meta-ontology check")
    p.add_argument("--max-schema-iters", type=int, default=3, help="Max schema revision convergence iterations")
    p.add_argument("--dry-run", action="store_true", help="Run check/export without mutating store or state")
    p.add_argument("--force", action="store_true", help="Force re-extraction of all sources")
    p.add_argument("--stage-cmd", default=None, help="Shell command for store staging hook")
    p.add_argument("--apply-cmd", default=None, help="Shell command for store apply hook")
    p.add_argument("--rollback-cmd", default=None, help="Shell command for store rollback hook")
    return p.parse_args(argv)


def main(argv: Optional[Sequence[str]] = None) -> int:
    ns = parse_args(argv)
    cfg = TrilogyConfig(
        sources_dir=ns.sources,
        work_dir=ns.work,
        out_dir=ns.out,
        state_file=ns.state,
        oa_bin=ns.oa,
        mo_bin=ns.mo,
        aom_python=ns.aom_python,
        enable_shadow=ns.shadow,
        offline=not ns.online,
        lang=ns.lang,
        no_kernel=ns.no_kernel,
        max_schema_iters=ns.max_schema_iters,
        dry_run=ns.dry_run,
        force=ns.force,
        stage_cmd=ns.stage_cmd,
        apply_cmd=ns.apply_cmd,
        rollback_cmd=ns.rollback_cmd,
    )
    summary = run_trilogy_loop(cfg)
    print(json.dumps(summary, indent=2, ensure_ascii=False))
    return 1 if summary.get("status") == "rolled_back" else 0


if __name__ == "__main__":
    sys.exit(main())
