#!/usr/bin/env bash
# Arguments: combined initial and integration build, totals, later build.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
initial=$(cd "${1:?initial and integration oleans}" && pwd)
totals=$(cd "${2:?totals oleans}" && pwd)
later=$(cd "${3:?later26 oleans}" && pwd)
cd "$later"
export LEAN_PATH="$later:$initial:$totals:${LEAN_PATH:-}" LEAN_NUM_THREADS=1
ulimit -s 262144
for n in Billing26 LaterWeights26 LaterBills26 LeafKey26 LeafMarks26 LeafBills26 Pairing26 ChargesAt26; do
  cp "$root/Lean/$n.lean" .
  lean -s 131072 -o "$n.olean" "$n.lean"
  echo "PASS $n"
done
