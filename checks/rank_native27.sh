#!/usr/bin/env bash
# Usage: rank_native27.sh historical-build empty-output [native-stage-build]
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
native=$(cd "${1:?directory containing the original Closure23.olean}" && pwd)
mkdir -p "${2:?empty output directory}"
out=$(cd "$2" && pwd)
[[ -z $(ls -A "$out") ]] || { echo "Expected an empty output directory." >&2; exit 1; }
cp "$here/rank_from_invoices27.lean.in" "$out/RankFromInvoices27.lean"
cp "$here/rank_from_stage27.lean.in" "$out/RankFromStage27.lean"
if [[ -f "$here/../Lean/lean-toolchain" ]]; then cp "$here/../Lean/lean-toolchain" "$out/"; fi
if [[ ${GENERATE_ONLY:-0} = 1 ]]; then exit 0; fi
test -f "$native/Closure23.olean" || { echo "Missing $native/Closure23.olean" >&2; exit 1; }
if [[ $# -ge 3 ]]; then stage=$(cd "$3" && pwd); fi
cd "$out"
export LEAN_PATH="$out:$native:${LEAN_PATH:-}" LEAN_NUM_THREADS=1
ulimit -s 262144
lean --version
lean -s 131072 -o RankFromInvoices27.olean RankFromInvoices27.lean
echo 'PASS RankFromInvoices27'
if [[ $# -ge 3 ]]; then
  test -f "$stage/Stage27.olean" || { echo "Missing $stage/Stage27.olean" >&2; exit 1; }
  export LEAN_PATH="$out:$native:$stage:$LEAN_PATH"
  lean -s 131072 -o RankFromStage27.olean RankFromStage27.lean
  echo 'PASS RankFromStage27'
fi
