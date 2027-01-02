#!/usr/bin/env bash
# Argument: checks/initial25.sh build. A second path selects a separate empty output directory.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
base=$(cd "${1:?directory containing InitialParts25.olean}" && pwd)
if [[ ${GENERATE_ONLY:-0} != 1 ]]; then test -f "$base/InitialParts25.olean"; fi
if [[ $# = 1 ]]; then
  work=$base
else
mkdir -p "$2"
work=$(cd "$2" && pwd)
[[ -z $(ls -A "$work") ]] || { echo "Please provide an empty output directory." >&2; exit 1; }
fi
cd "$root"
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 LEAN_NUM_THREADS=1
unset PYTHONOPTIMIZE
L="$root/Lean"
C="$root/certificates"
cp "$L"/{Packed17,Profile26,Normalizer26,Select26,Core26,Cuts26,InitialJobs26,Initial26}.lean "$L"/lean-toolchain "$work/"
python3 exact/integration_defs26.py "$L" "$work"
python3 exact/integration_choices26.py "$L" "$C/columns.npz" "$work"
cd "$work"
sha256sum -c --quiet "$C/Integration26.sha256"
echo 'PASS generated definitions and selection sources'
if [[ ${GENERATE_ONLY:-0} == 1 ]]; then exit 0; fi
export LEAN_PATH="$work:$base:${LEAN_PATH:-}"
ulimit -s 262144
lean --version
for n in Packed17 ProfileDefs26 Profile26 OrbitDefs26 Normalizer26 BudgetDefs26 Select26 \
  Stream26x{0..4} AllSelected26 Core26 SliceDefs26 Cuts26 JobDefs26 InitialJobs26 PriceDefs26 PriceCheck26 Initial26; do
  lean -s 131072 -o "$n.olean" "$n.lean"
  echo "PASS $n"
done
if [[ ${REPLAY:-0} == 1 ]]; then
  leanchecker --verbose --fresh Initial26
fi
