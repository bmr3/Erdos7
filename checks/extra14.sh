#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"/../Lean
export LEAN_PATH=".:$LEAN_PATH" LEAN_NUM_THREADS=1
lean --run ../checks/Replay.lean Tail12 EarlyData14 Early14 Hard14 All14 Table14 Attach14 Choose14 Separate14 Marks14 Load14 Power14 Lifting14 Compact14 Conditioned14 Layers14 Rearrange14 Floor14 Interpolate14 First14 Upper14 Tensor14 Cell14
