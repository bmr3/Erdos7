#!/usr/bin/env bash
# Lean 4.28.0 and Mathlib on LEAN_PATH as absolute paths.
# Use JOBS=1 on hosts with limited memory. Large stages run sequentially.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root"
sha256sum -c --quiet SHA256SUMS
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export INITIAL25="$work/initial"
export JOBS=${JOBS:-2}
bash checks/initial25.sh "$INITIAL25"
DIRECT25="$root/checks/join25.sh" bash exact/verify_totals25.sh
if [[ ${GENERATE_ONLY:-0} = 1 ]]; then echo 'PASS source generation only'; exit 0; fi
echo 'PASS revision 25. The remaining geometric hypotheses are listed in note/Cierre25.md.'
