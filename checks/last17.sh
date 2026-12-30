#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"/../Lean
export LEAN_PATH=".:$LEAN_PATH" LEAN_NUM_THREADS=1
ulimit -s 262144
lean -s 262144 --run ../checks/Replay17.lean MiddleFunds17 WordReserves17 LeafFunds17 DirectVectors17 Bands17 HighLink17 Extrema17 Selected17 Inner17 GlobalCap17 PriceCaps17
