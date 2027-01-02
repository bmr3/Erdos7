#!/usr/bin/env bash
# Requires Lean 4.28.0 and Mathlib with absolute paths in LEAN_PATH.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root"
sha256sum -c --quiet SHA256SUMS
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export INITIAL25="$work/initial"
export COMMON26="$work/common" FEW26="$work/few"
export JOBS=${JOBS:-1}
bash checks/initial25.sh "$INITIAL25"
bash checks/compare26.sh "$INITIAL25" "$COMMON26" "$FEW26"
DIRECT25="$root/checks/join26.sh" bash exact/verify_totals25.sh
if [[ ${GENERATE_ONLY:-0} = 1 ]]; then
  bash later26/check26.sh "$INITIAL25" "$work"
  echo 'PASS source and certificate generation only'
  exit 0
fi
echo 'PASS isolated revision 26 checks. See note/Cierre26.md for open hypotheses.'
