#!/usr/bin/env bash
# Run from a source checkout. Certificates and binary libraries are temporary.
set -euo pipefail
original_lean_path=${LEAN_PATH:-.}
if [[ -n ${DIRECT25:-} ]]; then DIRECT25=$(realpath "$DIRECT25"); fi
root=$(cd "$(dirname "$0")" && pwd)
[[ -d "$root/Lean" ]] || root=$(dirname "$root")
L="$root/Lean"
E="$root/exact"
cd "$root"
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
export LEAN_PATH=. LEAN_NUM_THREADS=1
ulimit -s 262144
if [[ ${REGENERATE25:-0} == 1 ]]; then
  cp -R "$E" "$scratch/exact"
  E="$scratch/exact"
  bash "$E/compile.sh"
  if [[ $(uname -m) == x86_64 && "${CXX:-g++}" == g++ ]]; then
    g++ -std=c++17 -O3 -march=native -mprefer-vector-width=512 -fPIC -shared "$E/coarse16.cpp" -o "$E/coarse16.so"
  fi
  python3 "$E/export25.py" "$L" "$E" "$scratch" --jobs "${JOBS:-2}"
  python3 "$E/emit25.py" "$L" "$E" "$scratch"
else
  cat "$root"/certificates/Totals25.tar.xz.part* | tar -xJf - -C "$scratch"
fi
(cd "$scratch" && sha256sum -c --quiet "$root/certificates/Totals25.sha256")
echo 'PASS 48 binaries, 48 Lean readers and three links'
cp "$L"/{Packed17,Vector17,AllVectors17,Totals25,ReadTotals25,Majorize25,PriceRoute25,AllTotals25}.lean "$L"/Vector?17.lean "$L/lean-toolchain" "$scratch/"
cd "$scratch"
if [[ ${GENERATE_ONLY:-0} = 1 ]]; then exit 0; fi
lean --version
compileTotal() {
    lean -s 131072 -o "$1.olean" "$1.lean" && echo "PASS $1" || return 1
}
export -f compileTotal
for n in Packed17 Vector17 Totals25 ReadTotals25 Majorize25; do compileTotal "$n"; done
printf '%s\n' Vector{A..L}17 | xargs -n1 -P "${JOBS:-2}" bash -c 'compileTotal "$1"' _
compileTotal AllVectors17
for family in Middle Leaf Main; do
    printf '%s\n' Charges25"${family}"*.lean | sed 's/\.lean$//' | xargs -n1 -P "${JOBS:-2}" bash -c 'compileTotal "$1"' _
    compileTotal "Link${family}25"
done
compileTotal PriceRoute25
compileTotal AllTotals25
if [[ "${REPLAY:-0}" == 1 ]]; then
    leanchecker --verbose --fresh AllTotals25
fi
if [[ -n ${DIRECT25:-} ]]; then
    LEAN_PATH="$original_lean_path" bash "$DIRECT25" "$scratch"
fi
echo 'PASS all 505540 upper-charge comparisons. Spatial bounds on the individual tariffs remain separate.'
