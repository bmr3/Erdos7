#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"/../Lean
export LEAN_PATH=".:$LEAN_PATH" LEAN_NUM_THREADS=1
ulimit -s 262144
lean -s 262144 --run ../checks/Replay17.lean TerminalFast17 TerminalReserve13 AxisPacked17 Vector17 Outer17 VectorA17 VectorB17 VectorC17 VectorD17 VectorE17 VectorF17 VectorG17 VectorH17 VectorI17 VectorJ17 VectorK17 VectorL17 AllVectors17 Read17 OrdinaryFunds17
