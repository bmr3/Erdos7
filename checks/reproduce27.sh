#!/usr/bin/env bash
# Lean 4.28.0, Mathlib in LEAN_PATH, NumPy, GNU sha256sum, leanc.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root"
sha256sum -c --quiet SHA256SUMS
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export WORK27="$work" INITIAL25="$work/initial" COMMON26="$work/common" FEW26="$work/few"
export JOBS=${JOBS:-1}
unset KERNEL_ONLY
bash checks/initial25.sh "$INITIAL25"
bash checks/compare26.sh "$INITIAL25" "$COMMON26" "$FEW26"
if [[ ${COMMON_KERNEL27:-0} = 1 ]]; then
  bash common27/check27.sh "$INITIAL25" "$COMMON26" "$FEW26" "$work/common27"
fi
DIRECT25="$root/checks/join27.sh" bash exact/verify_totals25.sh
if [[ ${GENERATE_ONLY:-0} = 1 ]]; then
  bash later26/check26.sh "$INITIAL25" "$work"
  bash independent27/check27.sh "$work/geometry"
  bash checks/historical27.sh "$work" "$work/history"
  LATER27_BUILD="$work/rates" bash later27/check27.sh "$INITIAL25" "$work" "$work"
  bash columnsh27/check_columns27.sh
  echo 'PASS generation only. No Lean compilation requested.'
fi
