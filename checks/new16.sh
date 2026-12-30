#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"/../Lean
export LEAN_PATH=".:$LEAN_PATH" LEAN_NUM_THREADS=1
ulimit -s 262144
lean -s 262144 --run ../checks/Replay.lean Inc16 Actions16 Blend16 OffsetCore16 Choices16 Layer16 Peaks16 Perms16 BlendOps16 Offset16 Weighted16 Cost16 Masks16 BlendPrior16 Relabel16 List16 BlendTest16 Canonical16 FastBlend16 Domain16 Funds16 PartitionData16 Scale16 Scan16 Convex16 BaseInteger16 Partition16 Refine16 Edge16 Regimes16 Envelope16 Slope16 LeafData16 SummaryData16 Invoice16 BaseTest16 LeafScan16 SummaryScan16 Gate16 LeafCover16 SummarySound16 Finite16 LeafRule16 SummaryA16 SummaryB16 SummaryC16 SummaryD16 SummarySets16 Hinge16 Window16 LeafGate16 SummaryTests16 Record16 SummaryTransfer16 SummaryBridge16 Spatial16 FiniteRows16
