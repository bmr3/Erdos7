#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"/../Lean
export LEAN_PATH=".:$LEAN_PATH" LEAN_NUM_THREADS=1
ulimit -s 262144
lean -s 262144 --run ../checks/Replay17.lean MiddleCorner21 MiddleCornerData21 MiddlePart0Check21 MiddlePart1Check21 MiddlePart2Check21 MiddlePart3Check21 MiddlePart4Check21 MiddlePart5Check21 MiddleParts21 MiddleCornerProof21
