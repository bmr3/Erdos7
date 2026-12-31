#!/usr/bin/env bash
# Run from Lean/ with lake env bash ../checks/edges23.sh [isolated|full].
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
src=$(cd "$here/../Lean" && pwd)
mode=${1:-isolated}
case "$mode" in isolated|full) ;; *) echo "expected isolated or full" >&2; exit 2 ;; esac
export LEAN_NUM_THREADS=1
ulimit -s 262144
lean --version
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$src"
# Make existing relative Lake search directories absolute before changing cwd.
abs=$(python3 -c 'import os; print(os.pathsep.join(os.path.abspath(s) for s in os.environ.get("LEAN_PATH","").split(os.pathsep) if s))')
export LEAN_PATH="$tmp:$abs"
cp EdgeCore23.lean EdgeBlock??x23.lean EdgePass23.lean EdgeFinal23.lean "$tmp/"
if [[ $mode == isolated ]]; then
  cp AxisMax17.lean Cache17.lean Packed17.lean CornerData21.lean "$tmp/"
  python3 "$here/edge_defs23.py" > "$tmp/EdgeDefs23.lean"
  sed 's/^import LowEdges21$/import EdgeDefs23/' EdgeBound23.lean > "$tmp/EdgeBound23.lean"
  grep -qx 'import EdgeDefs23' "$tmp/EdgeBound23.lean"
else
  export LEAN_PATH="$tmp:$src:$abs"
  cp EdgeBound23.lean Closure23.lean "$tmp/"
fi
cd "$tmp"
build_module() {
  local m=$1
  lean -s 196608 -o "$m.olean" "$m.lean"
  if [[ ${REPLAY:-0} == 1 ]]; then leanchecker --verbose "$m"; fi
  echo "PASS $m"
}
if [[ $mode == isolated ]]; then
  for m in AxisMax17 Cache17 Packed17 CornerData21 EdgeDefs23; do build_module "$m"; done
fi
build_module EdgeCore23
build_module EdgeBound23
for file in EdgeBlock??x23.lean; do build_module "${file%.lean}"; done
build_module EdgePass23
build_module EdgeFinal23
if [[ $mode == full ]]; then build_module Closure23; fi
echo "PASS edges23 $mode"
