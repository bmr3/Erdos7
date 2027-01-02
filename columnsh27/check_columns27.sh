#!/usr/bin/env bash
# Build after Rank27 and Independent27, with their transitive dependencies
# and Mathlib on LEAN_PATH. No new foreign functions are required here.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(dirname "$here")
if [[ ${GENERATE_ONLY:-0} != 1 ]]; then
  historical=$(cd "${1:?path containing Rank27.olean}" && pwd)
  independent=$(cd "${2:?path containing Independent27.olean}" && pwd)
  test -s "$historical/Rank27.olean"
  test -s "$independent/Independent27.olean"
fi
if [[ $# -gt 2 ]]; then
  mkdir -p "$3"
  work=$(cd "$3" && pwd)
  [[ -z $(ls -A "$work") ]] || { echo 'Expected an empty output directory'; exit 1; }
else
  work=$(mktemp -d)
  trap 'rm -rf "$work"' EXIT
fi
cp "$here"/{HistoryRead27,HistoryColumns27,ColumnsTransfer27}.lean "$root/Lean/lean-toolchain" "$work/"
cd "$work"
sha256sum -c --quiet "$here/SOURCES.sha256"
echo 'PASS historical transfer sources'
if [[ ${GENERATE_ONLY:-0} = 1 ]]; then exit 0; fi
export LEAN_PATH="$work:$historical:$independent:${LEAN_PATH:-}" LEAN_NUM_THREADS=1
ulimit -s 262144
lean --version
for n in HistoryRead27 HistoryColumns27 ColumnsTransfer27; do
  lean -s 131072 -o "$n.olean" "$n.lean"
  echo "PASS $n"
done
if [[ ${REPLAY:-0} = 1 ]]; then leanchecker --verbose ColumnsTransfer27; fi
