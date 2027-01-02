#!/usr/bin/env bash
# Invoked with the compiled later directory by verify_totals25.sh.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
totals=$(cd "$1" && pwd)
initial=$(cd "${INITIAL25:?Give the initial build directory}" && pwd)
export LEAN_NUM_THREADS=1
ulimit -s 262144
(
  cd "$initial"
  export LEAN_PATH="$initial:$totals:${LEAN_PATH:-}"
  cp "$root"/Lean/{LaterGeo25,LaterChecked25}.lean .
  for n in LaterGeo25 LaterChecked25; do
    lean -s 131072 -o "$n.olean" "$n.lean"
    echo "PASS $n"
  done
)
SHARED25="$initial" GRID25=1 bash "$root/direct/check_direct25.sh" "$totals"
