#!/usr/bin/env bash
# Usage: check-trilogy-time.sh extract|verify|query|integration [OA checkout] [AOM checkout]
set -euo pipefail
export PATH="$HOME/.elan/bin:$HOME/.cargo/bin:/opt/homebrew/bin:$PATH"
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root"
mode=${1:?expected extract, verify, query or integration}
common=$(git rev-parse --path-format=absolute --git-common-dir)
projects=$(dirname "$(dirname "$common")")
oa_rev=d6dd1256ad2c2513a0e14930ddf693c39e681e58
aom_rev=14866316e23e0966f68996fb8a5fbb7d16aed9ef
checkout() {
    local repo=$1 revision=$2 selected=$3
    if [[ -z "$selected" ]]; then
        selected=$(git -C "$projects/$repo" worktree list --porcelain | awk -v want="$revision" '
            /^worktree / { path=substr($0,10) }
            $1=="HEAD" && $2==want && !found {print path; found=1}')
    fi
    if [[ -z "$selected" || "$(git -C "$selected" rev-parse HEAD)" != "$revision" ]]; then
        echo "$repo requires checkout $revision, got '$selected'" >&2
        return 1
    fi
    if [[ -n "$(git -C "$selected" status --porcelain --untracked-files=normal)" ]]; then
        echo "$repo checkout has uncommitted changes" >&2
        return 1
    fi
    (cd "$selected" && pwd)
}
case "$mode" in extract|verify|query|integration) ;; *) exit 2 ;; esac
if [[ "$mode" == extract || "$mode" == integration ]]; then
    oa=$(checkout ontology-anything "$oa_rev" "${2:-${OA_REPO:-}}")
    export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-${XDG_CACHE_HOME:-$HOME/.cache}/oa-record-time}"
    if [[ "$mode" == extract ]]; then
        (cd "$oa" && cargo test --locked --test record_time)
        exit
    fi
    (cd "$oa" && cargo build --locked --bin ontology-anything)
fi
if [[ "$mode" == verify || "$mode" == integration ]]; then
    lake build meta-ontology
    if [[ "$mode" == verify ]]; then
        exec python3 "$root/scripts/check_trilogy_time.py" verify
    fi
fi
aom=$(checkout auto-ontology-mcp "$aom_rev" "${3:-${AOM_REPO:-}}")
aom_git=$(git -C "$aom" rev-parse --path-format=absolute --git-common-dir)
py="${AOM_PYTHON:-$(dirname "$aom_git")/.venv/bin/python}"
if [[ ! -x "$py" ]]; then
    (cd "$aom" && uv sync --frozen --group dev)
    py="$aom/.venv/bin/python"
fi
export PYTHONPATH="$aom/src" PYTHONNOUSERSITE=1 PYTHONOPTIMIZE=0
if [[ "$mode" == query ]]; then
    cd "$aom"
    exec "$py" -m pytest -q tests/test_bitemporal_facts.py
fi
echo "Testing OA $oa_rev, MOL $(git rev-parse HEAD), AOM $aom_rev"
exec "$py" "$root/scripts/check_trilogy_time.py" integration "$CARGO_TARGET_DIR/debug/ontology-anything" "$oa/tests/fixtures/record_time/schema.yaml"
