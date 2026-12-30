#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH=".:$LEAN_PATH"
lean --version
for mod in Nested7 Coupling7 Hinge10 Split10 Spatial10 Support10 Barrier10 Bridge11 Free11 Supports11 Heights11 Last11 Causal11 Fibres11 Cascade11 Spatial11 Anchor11 Necessary11 Fixed11 Integral11 Forced11 Rank11 Columns11 Private12 Pressure12 Multiplicity12 Combined12 Mixed12 Clip12 Discount12; do
  echo "Compiling $mod"
  lean -o "$mod.olean" "$mod.lean"
  leanchecker --verbose "$mod"
done
echo "PASS kernel replay"
