#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"/../Lean
export LEAN_PATH=".:$LEAN_PATH" LEAN_NUM_THREADS=1
ulimit -s 262144
lean -s 262144 --run ../checks/Replay17.lean Inner01Data21 Inner02Data21 Inner03Data21 Inner04Data21 Inner05Data21 Inner06Data21 Inner07Data21 Inner08Data21 Inner09Data21 Inner10Data21 Inner11Data21 Inner12Data21 Offers21 Result21 Inner21 CheckOffer21 Round21 MaxWord21 MatchInner21
