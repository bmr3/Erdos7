#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH=".:$LEAN_PATH"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
bash batch.sh
for mod in Fraction12 Price12 Plane12 Word12 FromRows12 Tail12 EarlyRows12 ProjectionRows12 TerminalRows12 Ordinary0Rows12 Ordinary1Rows12 Ordinary2Rows12 Ordinary3Rows12 Ordinary4Rows12 Audit12 Geometry13 Forms13 Widths13 Area13 Stage13 Cofactor13 Offset13 Moment13 Base13 Normalize13 Truncate13 Cheap13 Realize13 Triple13 ThreeBound13 PressureBound13 Reserve13 Branch13 ProjectionReserve13 TerminalReserve13 Assign13 Transfer13 Invariance13 Margin13 Finite13 Numeric13 Quarter13 Collision13 Monotone13 Full13 Example13; do
    echo "Compiling $mod"
    lean -o "$mod.olean" "$mod.lean"
    leanchecker --verbose "$mod"
done
echo "PASS kernel checks. The global statements still require CoversLayouts or Goal13."
