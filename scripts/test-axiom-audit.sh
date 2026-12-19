#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
export PATH="/opt/homebrew/bin:$HOME/.elan/bin:$PATH"
audit="$(pwd)/scripts/AxiomAudit.lean"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LEAN_PATH="$tmp"
export ELAN_TOOLCHAIN="$(cat lean-toolchain)"
cd "$tmp"
echo Probe.lean > manifest
cat > Probe.lean <<'LEAN'
theorem newResult (p q : Prop) (h : p ↔ q) : p = q := propext h
private theorem hiddenResult : True := True.intro
LEAN
compile() { lean -o Probe.olean Probe.lean; }
check() { lean --run "$audit" --list Probe manifest >result 2>&1; }
reject() {
  if check; then echo "unexpected pass: $1"; exit 1; fi
  grep -F "$1" result
}
compile
check || { cat result; exit 1; }
grep -F 'Probe newResult #[propext]' result
grep -E '^Probe _private\..*\.hiddenResult ' result
echo Probe/Missing.lean >> manifest
reject 'missing module: Probe.Missing'
echo Probe.lean > manifest
cat >> Probe.lean <<'LEAN'
axiom custom : False
private theorem bridge : False := custom
theorem indirect : True := False.elim bridge
LEAN
compile
reject 'disallowed axiom: Probe indirect custom'
echo 'def value : Nat := 1' > Probe.lean
compile
reject 'no compiled theorem declarations'
