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
work=${WORK27:?missing workspace}
bash "$root/independent27/check27.sh" "$work/geometry"
bash "$root/checks/historical27.sh" "$later" "$work/history"
export LEAN_PATH="$work/history:$work/geometry:$LEAN_PATH"
LATER27_BUILD="$work/rates" bash "$root/later27/check27.sh" "$initial" "$totals" "$later"
bash "$root/columnsh27/check_columns27.sh" "$work/history" "$work/geometry" "$work/columns"
export LEAN_PATH="$work/columns:$work/rates:$LEAN_PATH"
cp "$root/Lean"/{Zipped27,Stage27,SpatialRows27,SpatialTests27,LowPaid27,Last27}.lean .
lean -s 131072 -o Zipped27.olean Zipped27.lean
lean -s 131072 -o Stage27.olean Stage27.lean
for n in SpatialRows27 SpatialTests27 LowPaid27 Last27; do
  lean -s 131072 -o "$n.olean" "$n.lean"
  echo "PASS $n"
done
if [[ ${REPLAY:-0} = 1 ]]; then
  for n in Stage27 LowPaid27 Last27; do leanchecker --verbose "$n"; done
fi
echo 'PASS Stage27. Initial23 proved. The rank theorem still has hypotheses.'
