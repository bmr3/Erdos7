#!/usr/bin/env bash
# Run after checks/initial25.sh and checks/integration26.sh. Reuse that build.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(dirname "$here")
initial=$(cd "${1:?Provide the initial build directory}" && pwd)
if [[ ${GENERATE_ONLY:-0} != 1 ]]; then
  for n in Initial26 LocalLink25 Complete24; do test -s "$initial/$n.olean"; done
fi
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 LEAN_NUM_THREADS=1
cp "$here"/*.lean "$initial/"
python3 "$here/emit.py" "$root/Lean" "$initial"
python3 "$here/edge.py" "$root/Lean" "$initial" "$root/certificates/columns.npz"
python3 "$here/gather.py" "$initial"
python3 "$here/assembly.py" "$initial"
cd "$initial"
sha256sum -c --quiet "$here/GENERATED.sha256"
echo "PASS 85 independent generated modules"
if [[ ${GENERATE_ONLY:-0} = 1 ]]; then exit 0; fi
export LEAN_PATH="$initial:${LEAN_PATH:-}"
ulimit -s 262144
buildIndependent() {
  lean -s 131072 -o "$1.olean" "$1.lean" || return 1
  echo "PASS $1"
}
export -f buildIndependent
many() { printf '%s\n' "$@" | xargs -n1 -P "${JOBS:-1}" bash -c 'buildIndependent "$1"' _; }
for n in Wide26 EdgeWide26 Panel26 PanelProof26 Border26 BorderProof26 Book26 ZeroDomain26 Gather26 Components26 PanelAny26 Fiber26; do buildIndependent "$n"; done
many Table26x{0..11}
many Test26X0B{0,1}U{0..11} Test26X{1..4}B{0,1}U0
many Edge26x{00,03,04,07,08,10,11,12,56,59,60,63,64,66,67,68,84,87,88,91,92,94,95,96}
for n in RowsCheck26x{0,1} EdgeCheck26x{0,1} MoveCheck26x{0,1} Readings26 Vertical26x{0,1} Horizontal26x{0..3} AllZero26 PaidZero26; do buildIndependent "$n"; done
if [[ ${REPLAY:-0} = 1 ]]; then
  for n in AllZero26 Fiber26 PaidZero26; do leanchecker --verbose "$n"; done
fi
