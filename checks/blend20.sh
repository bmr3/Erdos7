#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"/../Lean
export LEAN_PATH=".:$LEAN_PATH" LEAN_NUM_THREADS=1
ulimit -s 262144
lean -s 262144 --run ../checks/Replay17.lean Ceilings20 CashA20 CashB20 CashC20 CashD20 Selection20 SparseSelection20 Uncoupled20 Flexible20
