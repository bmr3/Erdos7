#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"/../Lean
export LEAN_PATH=".:$LEAN_PATH" LEAN_NUM_THREADS=1
lean --run ../checks/Replay.lean Tail12 Bound14 Prices14 Slots14 Cone14 Linear14 SlotCone14 FirstCone14 Cascade14 NestedBill14 Low14 Vertices14 Fifty14 Direct14
