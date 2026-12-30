#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"/../Lean
export LEAN_PATH=".:$LEAN_PATH" LEAN_NUM_THREADS=1
ulimit -s 262144
lean -s 262144 --run ../checks/Replay17.lean Fraction17 Formula17 Measure17 Terminal17 LightEval17 LightA17 LightB17 LightC17 LightD17 Light17 ResCore17 ResFrac17 ResRule17 ResDP17 ResJoin17 ResEvidence17 ResTestA17 ResTestB17 ResTestC17 ResComplete17 ResCenter17 ResMass17 Rates17
