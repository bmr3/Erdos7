#!/usr/bin/env bash
# Run after Stage26, with the same Mathlib and common/few search paths.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "${LATER27_SOURCE:-$here/..}" && pwd)
initial=$(cd "${1:?Supply initial build}" && pwd)
totals=$(cd "${2:?Supply totals build}" && pwd)
later=$(cd "${3:?Supply Stage26 build}" && pwd)
build=${LATER27_BUILD:-"$later"}
mkdir -p "$build"
build=$(cd "$build" && pwd)
if [[ ${GENERATE_ONLY:-0} != 1 ]]; then test -s "$later/Stage26.olean"; fi
export LEAN_NUM_THREADS=1 LEAN_PATH="$build:$later:$initial:$totals:${LEAN_PATH:-}"
ulimit -s 262144
python3 -B "$here/routes27.py" "$root/Lean" "$build"
cp "$here"/*.lean "$build/"
cd "$build"
sha256sum -c "$here/GENERATED.sha256"
if [[ ${GENERATE_ONLY:-0} == 1 ]]; then exit 0; fi
lean --version
compile27() {
  local n=$1
  shift
  lean -s 131072 "$@" -o "$n.olean" "$n.lean"
  echo "PASS $n"
}
for n in DiscountGap27 Swap27 RowTerms27 Transfer27 Routes27 Plan27 \
    PlanMid27 PlanMain27 PlanLeaf27 CountRoute27; do
  compile27 "$n"
done
compile27 Fast134 -c Fast134.c
for n in Directional27 Marked27 Frontier27 All134Basis27 FastLink27 \
    MiddleUniform27 OrdinaryBasis27 OrdinaryCheck27; do
  compile27 "$n"
done
if [[ ${KERNEL_ONLY:-0} == 1 ]]; then exit 0; fi
leanc -O3 -DLEAN_EXPORTING -shared -fPIC -o libFast134.so Fast134.c
compile27 GapNative27
compile27 AllNumbers27 --load-dynlib=./libFast134.so
compile27 All13427
compile27 Ordinary13427 --load-dynlib=./libFast134.so
