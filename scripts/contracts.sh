#!/bin/sh
# Refreshes contracts/auto-ontology-mcp/tool_schemas.json from an auto-ontology-mcp checkout.
# Usage: sh scripts/contracts.sh <auto-ontology-mcp checkout>
set -eu
AOM="$1"
OUT="$(cd "$(dirname "$0")/.." && pwd)/contracts/auto-ontology-mcp/tool_schemas.json"
H="$(mktemp -d)"
AUTO_ONTOLOGY_HOME="$H" PYTHONDONTWRITEBYTECODE=1 "$AOM/.venv/bin/python" -I -c '
import asyncio, json
from auto_ontology_mcp.server import build_server
async def main():
    s = build_server()
    tools = {t.name: t.parameters for t in await s.list_tools() if t.name in ("save_concept", "set_relationship", "apply_lean_mappings")}
    print(json.dumps(tools, indent=2, sort_keys=True))
asyncio.run(main())' > "$OUT"
rm -rf "$H"
echo "contracts: wrote $OUT from $(git -C "$AOM" rev-parse HEAD)"
