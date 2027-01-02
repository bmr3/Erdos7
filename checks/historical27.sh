#!/usr/bin/env bash
# Lean 4.28.0, Mathlib, Stage26 and all its dependencies in LEAN_PATH.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
stage=$(cd "${1:?directory with Stage26.olean}" && pwd)
if [[ ${GENERATE_ONLY:-0} != 1 ]]; then test -f "$stage/Stage26.olean"; fi
if [[ $# = 1 ]]; then
  work=$stage
else
  mkdir -p "$2"
  work=$(cd "$2" && pwd)
  [[ -z $(ls -A "$work") ]] || { echo "Expected an empty output directory." >&2; exit 1; }
fi
export PYTHONDONTWRITEBYTECODE=1 LEAN_NUM_THREADS=1
unset PYTHONOPTIMIZE
C="$root/certificates"
L="$root/Lean"
(cd "$L"; sha256sum -c --quiet "$C/Original27.sha256")
echo 'PASS 78 historical files'
cp "$L"/{ToInitial27,Mass27,BillN27,Cases27,ToLater27,MiddleGap27,Rank27}.lean "$L"/lean-toolchain "$work/"
python3 "$root/exact/historical27.py" "$L" "$work"
cd "$work"
sha256sum -c --quiet "$C/Historical27.sha256"
echo 'PASS 25 modules and historical input list'
if [[ ${GENERATE_ONLY:-0} = 1 ]]; then exit 0; fi
export LEAN_PATH="$work:$stage:${LEAN_PATH:-}"
ulimit -s 262144
lean --version
for n in Historical27 Chunk27x{0..3} Interior27 ColumnsDefs27 ToInitial27          Reserve27x{0..6} InvoicesDefs27 Mass27 BillN27 Cases27 ToLater27          DirectTransport27 CostsDefs27 MiddleDefs27 MiddleGap27 Rank27; do
  lean -s 131072 -o "$n.olean" "$n.lean"
  echo "PASS $n"
done
if [[ ${REPLAY:-0} = 1 ]]; then leanchecker --verbose Rank27; fi
