#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"/../Lean
export LEAN_PATH=".:$LEAN_PATH" LEAN_NUM_THREADS=1
ulimit -s 262144
lean -s 262144 --run ../checks/Replay17.lean Matrix20 MatrixData20 MatrixRun20 Trace20 Toll20 Window20 ColKinds20 DirectMove20
