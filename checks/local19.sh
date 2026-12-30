#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"/../Lean
export LEAN_PATH=".:$LEAN_PATH" LEAN_NUM_THREADS=1
ulimit -s 262144
lean -s 262144 --run ../checks/Replay17.lean Separation19 Increment19 Weight19 Coeff19 Positive19 Central19 Pay19 Column19 Boundary19 Projection19 Frontier19 Transfer19 Paths19 Focus19 PerfectCount19 Restricted19 Compressed19 TransportPeak19 Fewer19 Orbit19 Geometry19 Select19 Count19 Combined19
