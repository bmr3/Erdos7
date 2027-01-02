#!/usr/bin/env bash
# Invoke with the directory of compiled initial25 and independent26 modules as the first argument.
# Absolute Mathlib paths have to be on LEAN_PATH.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(dirname "$here")
if [[ ${GENERATE_ONLY:-0} = 1 ]]; then
  initial="$root"
else
  initial=$(cd "${1:?Supply the compiled initial25 and independent26 directory}" && pwd)
  for n in Finish25 PartOrigins25 EdgeWide26 PanelProof26; do test -s "$initial/$n.olean"; done
fi
if [[ $# -gt 1 ]]; then
  mkdir -p "$2"
  scratch=$(cd "$2" && pwd)
  [[ -z $(ls -A "$scratch") ]] || { echo 'Use an empty output directory'; exit 1; }
else
  scratch=$(mktemp -d)
  trap 'rm -rf "$scratch"' EXIT
fi
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
export LEAN_PATH="$scratch:$initial:${LEAN_PATH:-}" LEAN_NUM_THREADS=1
ulimit -s 262144
cp "$here"/*.lean "$root/Lean/lean-toolchain" "$scratch/"
python3 "$here/corner26.py" "$scratch"
python3 "$here/prune26.py" "$root/certificates" "$scratch"
python3 "$here/more26.py" "$root/certificates" "$root/Lean" "$scratch"
cd "$scratch"
sha256sum -c --quiet "$here/GENERATED.sha256"
echo 'PASS all 17 generated modules'
if [[ ${GENERATE_ONLY:-0} = 1 ]]; then exit 0; fi
lean --version
for n in Patterns26 Corner26 Word26 Mask26 CornerProof26 CornerMax26 Prune26 Room26 Across26 Drop26 Jobs26 CCBatch26x{0..5} PruneBlock26x{0..5} AllCorners26 Pruned26 SparseInitial26 ShadowDef26 ShadowProof26 MaskedExtra26 ShadowBook26 Shadow26x1719 Shadow26x1775 ExtraRoutes26 Reduced26; do
  lean -s 131072 -o "$n.olean" "$n.lean"
  echo "PASS $n"
done
if [[ ${REPLAY:-0} = 1 ]]; then
  leanchecker --verbose AllCorners26
  leanchecker --verbose Pruned26
  leanchecker --verbose SparseInitial26
  leanchecker --verbose Reduced26
fi
