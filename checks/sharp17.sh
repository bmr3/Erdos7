#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"/../Lean
export LEAN_PATH=".:$LEAN_PATH" LEAN_NUM_THREADS=1
ulimit -s 262144
lean -s 262144 --run ../checks/ReplaySharp.lean Lower17 LowerA17 LowerB17 LowerC17 LowerD17 Sharp17
