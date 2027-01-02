#!/usr/bin/env bash
# Initial comparisons and common-mark reduction, after the initial25 build.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
initial=$(cd "${1:?Supply the initial25 directory}" && pwd)
common=${2:?Supply an empty common directory}
bash "$root/checks/integration26.sh" "$initial"
bash "$root/independent26/check26.sh" "$initial"
bash "$root/common26/reproduce_common26.sh" "$initial" "$common"
few=${3:?Supply an empty directory for the last common-mark step}
bash "$root/few26/reproduce_few26.sh" "$initial" "$common" "$few"
if [[ ${GENERATE_ONLY:-0} = 1 ]]; then exit 0; fi
common=$(cd "$common" && pwd)
few=$(cd "$few" && pwd)
export LEAN_PATH="$initial:$common:$few:${LEAN_PATH:-}" LEAN_NUM_THREADS=1
ulimit -s 262144
cd "$initial"
for n in Joined26 Indices26 Numeric26 First26; do
  lean -s 131072 -o "$n.olean" "$n.lean"
  echo "PASS $n"
done
if [[ ${REPLAY:-0} = 1 ]]; then leanchecker --verbose Numeric26; fi
