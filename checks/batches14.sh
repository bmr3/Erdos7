#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"/../Lean
export LEAN_PATH=".:$LEAN_PATH" LEAN_NUM_THREADS=1
lean --run ../checks/Replay.lean Anchor11 Area13 Assign13 Audit12 Barrier10 Base13 Branch13 Bridge11 Bridge14 Cascade11 Causal11 Cheap13 Clip12 Cofactor13 Collision13 Columns11 Combined12 Coupling7 Digits14 Discount12 EarlyRows12 Example13 Fibres11 Finite13 Fixed11 Forced11 Forms13 Fraction12 Free11 FromRows12 Full13 Geometry13 Heights11 Hinge10 Integral11 Invariance13 Last11 Margin13 Match14 Mixed12 Mixture14 Moment13 Monotone13 Multiplicity12 Necessary11 Nested7 Normalize13 Numeric13 Offset13 Ordinary0Reserve13 Ordinary0Rows12 Ordinary14 Ordinary1Reserve13 Ordinary1Rows12 Ordinary2Reserve13 Ordinary2Rows12 Ordinary3Reserve13 Ordinary3Rows12 Ordinary4Reserve13 Ordinary4Rows12 Packed13 Plane12 Pool14 Pressure12 PressureBound13 Price12 Private12 ProjectionReserve13 ProjectionRows12 Quantitative14 Quarter13 Rank11 Realize13 Reserve13 RowGap14 Scalar14 Spatial10 Spatial11 Split10 Stage13 Support10 Supports11 Tail12 TerminalFast17 TerminalReserve13 TerminalRows12 ThreeBound13 Transfer13 Triple13 Truncate13 Unique14 Widths13 Window14 Word12
bash ../checks/extra14.sh
bash ../checks/last14.sh
