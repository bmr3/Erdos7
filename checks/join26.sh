#!/usr/bin/env bash
# Invoked with the compiled totals25 directory still available.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
totals=$(cd "${1:?Supply the built totals directory}" && pwd)
initial=$(cd "${INITIAL25:?Supply the initial25 build}" && pwd)
bash "$root/checks/join25.sh" "$totals"
later=$(mktemp -d)
trap 'rm -rf "$later"' EXIT
LATER26_BUILD="$later" bash "$root/later26/check26.sh" "$initial" "$totals"
bash "$root/checks/billing26.sh" "$initial" "$totals" "$later"
cp "$root/Lean/Stage26.lean" "$later/"
export LEAN_PATH="$later:$initial:$totals:${COMMON26:?}:${FEW26:?}:${LEAN_PATH:-}" LEAN_NUM_THREADS=1
ulimit -s 262144
cd "$later"
lean -s 131072 -o Stage26.olean Stage26.lean
echo 'PASS Stage26'
if [[ ${REPLAY:-0} = 1 ]]; then leanchecker --verbose Stage26; fi
