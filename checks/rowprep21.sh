#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"/../Lean
export LEAN_PATH=".:$LEAN_PATH" LEAN_NUM_THREADS=1
ulimit -s 262144
lean -s 262144 --run ../checks/Replay17.lean RowData21 RowOffer21 RowValues0Data21 RowValues1Data21 RowValues2Data21 RowValues3Data21 RowResult21 RowEval21 RowTests21 RowMatch21 RowReach21 RowExact21
