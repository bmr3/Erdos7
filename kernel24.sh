#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
root=$PWD
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
python3 exact/emit24.py certificates/columns.npz certificates/common24.npz "$scratch"
cp Lean/{BankData21,Packed24,Counts24,Selection20,Index24,Sparse24,Discount24,DiscountData24,Routes24,AllVertices24}.lean Lean/RouteBlock?.lean Lean/lean-toolchain "$scratch/"
cd "$scratch"
sha256sum -c --quiet "$root/certificates/SOURCES.sha256"
echo "PASS source hashes of 119 modules and Complete24"
export LEAN_PATH=. LEAN_NUM_THREADS=1
ulimit -s 262144
lean --version
build24module() {
  lean -s 131072 -o "$1.olean" "$1.lean" && echo "PASS $1" || return 1
}
export -f build24module
for m in BankData21 Packed24 Sparse24 Discount24 DiscountData24; do build24module "$m"; done
printf '%s\n' Split24x{000..094} Joint24x{000..023} | xargs -P "${JOBS:-4}" -n 1 bash -c 'build24module "$1"' _
build24module Complete24
build24module Counts24
build24module Routes24
printf '%s\n' RouteBlock{0..4} | xargs -P "${JOBS:-4}" -n 1 bash -c 'build24module "$1"' _
build24module AllVertices24
build24module Selection20
build24module Index24
if [[ "${REPLAY:-1}" == 1 ]]; then
  leanchecker --verbose --fresh Complete24
  echo "PASS fresh kernel replay of Complete24"
fi
echo "PASS supplied sums and arithmetic lemmas"
