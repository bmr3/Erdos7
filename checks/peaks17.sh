#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"/../Lean
export LEAN_PATH=".:$LEAN_PATH" LEAN_NUM_THREADS=1
ulimit -s 262144
lean -s 262144 --run ../checks/Replay17.lean AxisMax17 Cache17 LayerKeys17 PeakCache17 Project17 MargData17 Marginals17 PeakBound17 HingeCache17 ClassPeak17 MaxClass17 HighData17 SliceTest17
