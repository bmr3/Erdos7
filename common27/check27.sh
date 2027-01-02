#!/usr/bin/env bash
# Supply the three revision 26 object directories, then an optional empty
# output directory. GENERATE_ONLY=1 needs none of the compiled objects.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(dirname "$here")
if [[ ${GENERATE_ONLY:-0} != 1 ]]; then
  initial=$(cd "${1:?initial and independent build}" && pwd)
  common=$(cd "${2:?common26 build}" && pwd)
  few=$(cd "${3:?few26 build}" && pwd)
  test -s "$initial/PanelProof26.olean"
  test -s "$common/Reduced26.olean"
  test -s "$few/Fewer26.olean"
fi
if [[ $# -gt 3 ]]; then
  mkdir -p "$4"
  work=$(cd "$4" && pwd)
  [[ -z $(ls -A "$work") ]] || { echo 'Please provide an empty output directory'; exit 1; }
else
  work=$(mktemp -d)
  trap 'rm -rf "$work"' EXIT
fi
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
cp "$here"/*.lean "$root/Lean/lean-toolchain" "$work/"
python3 "$here/emit27.py" "$root/certificates" "$root/Lean" "$work"
cd "$work"
sha256sum -c --quiet "$here/GENERATED.sha256"
echo 'PASS generated common27 sources'
if [[ ${GENERATE_ONLY:-0} = 1 ]]; then exit 0; fi
export LEAN_PATH="$work:$few:$common:$initial:${LEAN_PATH:-}" LEAN_NUM_THREADS=1
ulimit -s 262144
lean --version
for n in Schedule27 Projected27 Fixed27x{01..15} Pool27 \
  VerticalDef27 VerticalProof27 VerticalBound27 VerticalCredit27 VerticalBook27 CreditList27 \
  VTest27x00 RowTests27 Picks27 Common27; do
  lean -s 131072 -o "$n.olean" "$n.lean"
  echo "PASS $n"
done
if [[ ${REPLAY:-0} = 1 ]]; then
  for n in Pool27 VerticalBound27 VerticalCredit27 Common27; do
    leanchecker --verbose "$n"
  done
fi
