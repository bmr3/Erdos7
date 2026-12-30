#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH=".:$LEAN_PATH"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
bash batch.sh
for mod in Fraction12 Price12 Plane12 Word12 FromRows12 Tail12 EarlyRows12 ProjectionRows12 TerminalRows12 Ordinary0Rows12 Ordinary1Rows12 Ordinary2Rows12 Ordinary3Rows12 Ordinary4Rows12 Audit12; do
    echo "Compiling $mod"
    lean -o "$mod.olean" "$mod.lean"
    leanchecker --verbose "$mod"
done
echo "PASS kernel checks, including the conditional theorem. CoversLayouts remains open."
