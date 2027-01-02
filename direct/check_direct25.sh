#!/usr/bin/env bash
# Standalone Lean 4.28.0. Optional first argument is the compiled totals directory.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
totals=
if [[ $# -gt 0 ]]; then
  totals=$(cd "$1" && pwd)
  for m in Charges25Middle00 Charges25Main17 AllVectors17; do
    test -s "$totals/$m.olean" || { echo "Missing $totals/$m.olean" >&2; exit 1; }
  done
fi
cp "$here"/*.lean "$scratch"/
if [[ -f "$here/../Lean/lean-toolchain" ]]; then cp "$here/../Lean/lean-toolchain" "$scratch/"; fi
cd "$scratch"
export LEAN_NUM_THREADS=1
ulimit -s 262144
export LEAN_PATH=."${totals:+:$totals}${LEAN_PATH:+:$LEAN_PATH}"
lean --version
compileDirect() {
  lean -s 131072 -o "$1.olean" "$1.lean" && echo "PASS $1" || return 1
}
export -f compileDirect
for m in Direct25 Link25 Affine25 Middle25; do compileDirect "$m"; done
if [[ -n "$totals" ]]; then compileDirect AttachMiddle25; fi
if [[ "${GRID25:-0}" == 1 ]]; then
  if [[ -n ${SHARED25:-} ]]; then
    cmp EnvelopeDefs23.lean "$SHARED25/EnvelopeDefs23.lean"
    printf 'import SymmetryDefs25\n' > Reference25.lean
    export LEAN_PATH="$LEAN_PATH:$SHARED25"
  else
    compileDirect EnvelopeDefs23
  fi
  for m in Reference25 GridLink25 Factor25; do compileDirect "$m"; done
  if [[ -n "$totals" ]]; then compileDirect GridMiddle25; fi
fi
if [[ "${MIDDLE_ONLY:-0}" == 1 ]]; then exit 0; fi
python3 "$here/Emit25.py" .
sha256sum -c "$here/GENERATED.sha256"
printf '%s\n' DirectPiece{0..11}x25 | xargs -n1 -P "${JOBS:-2}" bash -c 'compileDirect "$1"' _
compileDirect Tight25
if [[ -n "$totals" ]]; then
  compileDirect AttachTight25
  if [[ "${GRID25:-0}" == 1 ]]; then compileDirect GridTight25; fi
fi

if [[ -n ${SHARED25:-} && -n "$totals" && ${GRID25:-0} == 1 ]]; then
  compileDirect DirectRates25
fi
