#!/usr/bin/env bash
# Build after initial25, independent26 and common26.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(dirname "$here")
if [[ ${GENERATE_ONLY:-0} = 1 ]]; then
  initial="$root"
  common="$root"
else
  initial=$(cd "${1:?Supply the compiled initial25 and independent26 directory}" && pwd)
  common=$(cd "${2:?Supply the compiled common26 directory}" && pwd)
  test -s "$initial/EdgeWide26.olean"
  test -s "$common/Reduced26.olean"
fi
if [[ $# -gt 2 ]]; then
  mkdir -p "$3"
  scratch=$(cd "$3" && pwd)
  [[ -z $(ls -A "$scratch") ]] || { echo 'Use an empty output directory'; exit 1; }
else
  scratch=$(mktemp -d)
  trap 'rm -rf "$scratch"' EXIT
fi
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
export LEAN_PATH="$scratch:$common:$initial:${LEAN_PATH:-}" LEAN_NUM_THREADS=1
ulimit -s 262144
cp "$here"/*.lean "$root/Lean/lean-toolchain" "$scratch/"
python3 "$here/few26.py" "$root/certificates" "$root/Lean" "$scratch"
cd "$scratch"
sha256sum -c --quiet "$here/GENERATED.sha256"
echo 'PASS both generated modules'
if [[ ${GENERATE_ONLY:-0} = 1 ]]; then exit 0; fi
lean --version
for n in Single26 One26 Choice26 Cut26 Fewer26; do
  lean -s 131072 -o "$n.olean" "$n.lean"
  echo "PASS $n"
done
if [[ ${REPLAY:-0} = 1 ]]; then
  leanchecker --verbose Fewer26
fi
