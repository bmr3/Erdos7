#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"/../Lean
export LEAN_PATH=".:$LEAN_PATH" LEAN_NUM_THREADS=1
lean --run ../checks/Replay.lean Tail12 Axis15 Monotone15 Tracking15 Patterns15 Transport15 Dual15 Rate15 Affine15 Embedding15 Entries15 Groups15 Orbit15 Order15 Grow15 Tariff15 Jensen15 Stabilizer15 OrdersTest15 Collapse15 Positive15 Spatial15 CutSites15 CompactTariff15 Whole15 Profiles15 Width15 CompactProfile15 LoadLink15 Terminal15 CompactRate15 Peaks15 Cutoff15 TailPrice15 Direct15 ShortPeaks15 LastDigit15 Strata15 PrimePeaks15 LastTag15 PartPos15 Grouped15 Fiber15 LightTags15 Six15 Knots15 Expand15 Heavy15 Basis15 Masses15 FortyOne15 Enum15 EnumOps15 EnumPos15 Dynamic15 Completed15 Certificate15 Join15 Primary15
