#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"/../Lean
export LEAN_PATH=".:$LEAN_PATH" LEAN_NUM_THREADS=1
ulimit -s 262144
lean -s 262144 --run ../checks/Replay.lean MixRates16 Round16 FirstRates16 RestRates16 Rules16 Checks16 Book16 Fixed16 Support16 Nonzero16 Sparse16
