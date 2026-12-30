#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"/../Lean
export LEAN_PATH=".:$LEAN_PATH" LEAN_NUM_THREADS=1
ulimit -s 262144
lean -s 262144 --run ../checks/ReplayPacked.lean Packed17 Lanes17 Masks17 Broadcast17 BlendSlots17 Conservation17 BaseData17 BlendA17 BlendB17 BlendC17 BlendD17 Fuel17
