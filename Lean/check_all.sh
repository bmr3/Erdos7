#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH=".:$LEAN_PATH"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
ulimit -s 262144
bash batch.sh
for mod in AxisMax17 Packed17 EarlyData14 Word12 Fraction17 ResCore17 \
    Cache17 BaseData17 Lanes17 Vector17 Tail12 Dual15 \
    EarlyRows12 Ordinary0Rows12 Ordinary1Rows12 Ordinary2Rows12 Ordinary3Rows12 Ordinary4Rows12 \
    ProjectionRows12 Reserve13 TerminalRows12 Formula17 ResEvidence17 ResFrac17 \
    Fraction12 BlendA17 BlendB17 BlendC17 BlendD17 Fuel17 \
    Lower17 Masks17 VectorA17 VectorB17 VectorC17 VectorD17 \
    VectorE17 VectorF17 VectorG17 VectorH17 VectorI17 VectorJ17 \
    VectorK17 VectorL17 Branch13 Packed13 ProjectionReserve13 ResTestA17 \
    ResTestB17 ResTestC17 LowerA17 LowerB17 LowerC17 LowerD17 \
    Broadcast17 Outer17 AllVectors17 Early14 Digits14 Ordinary0Reserve13 \
    Ordinary1Reserve13 Ordinary2Reserve13 Ordinary3Reserve13 Ordinary4Reserve13 AxisPacked17 BlendSlots17 \
    Read17 Scalar14 Conservation17 MiddleFunds17 Ordinary14 TerminalFast17 \
    Sharp17 Unique14 TerminalReserve13 OrdinaryFunds17 Assign13 Price12 \
    Plane12 FromRows12 Geometry13 Stage13 Audit12 Cheap13 \
    Forms13 Cofactor13 Hard14 RowGap14 Realize13 Widths13 \
    Offset13 All14 Area13 Moment13 Monotone15 Mixture14 \
    Quarter13 Base13 Triple13 MargData17 Window14 Axis15 \
    Normalize13 OffsetCore16 ThreeBound13 HighData17 Layers14 Pool14 \
    Affine15 Truncate13 Offset16 PressureBound13 Interpolate14 Rearrange14 \
    Marks14 Match14 Separate14 Invariance13 Transfer13 Tensor14 \
    Load14 Table14 Margin13 Power14 Attach14 Floor14 \
    Finite13 Monotone13 Cell14 Choose14 Numeric13 Bound14 \
    Cone14 Collision13 Prices14 FirstCone14 Linear14 SlotCone14 \
    Example13 Full13 Slots14 Cascade14 Quantitative14 Embedding15 \
    Bridge14 Grow15 Lifting14 Collapse15 Compact14 Whole15 \
    Conditioned14 First14 Upper14 NestedBill14 Low14 Patterns15 \
    Vertices14 Groups15 Fifty14 Jensen15 Direct14 Spatial15 \
    Rate15 Tracking15 Transport15 Width15 Order15 Entries15 \
    Orbit15 Terminal15 OrdersTest15 Tariff15 Actions16 Stabilizer15 \
    Cutoff15 CompactTariff15 Positive15 Peaks16 CutSites15 Perms16 \
    Profiles15 Masks16 CompactProfile15 LoadLink15 List16 CompactRate15 \
    Peaks15 TailPrice15 Direct15 ShortPeaks15 LastDigit15 Strata15 \
    PrimePeaks15 LastTag15 PartPos15 Grouped15 Fiber15 LightTags15 \
    Measure17 ResRule17 Six15 Knots15 Terminal17 Expand15 \
    Heavy15 Basis15 Masses15 Enum15 FortyOne15 EnumOps15 \
    EnumPos15 Dynamic15 Completed15 Certificate15 ResDP17 Join15 \
    ResJoin17 Primary15 Blend16 Cost16 Inc16 BlendOps16 \
    Relabel16 Choices16 Layer16 BlendPrior16 Canonical16 Weighted16 \
    BlendTest16 Domain16 FastBlend16 PartitionData16 Funds16 Scan16 \
    Scale16 Partition16 BaseInteger16 Convex16 Regimes16 Edge16 \
    QuadMax17 Refine16 LeafData16 SummaryData16 Slope16 Envelope16 \
    LeafScan16 SummaryScan16 BaseTest16 Invoice16 LayerKeys17 LeafCover16 \
    SummarySound16 Gate16 PeakCache17 Project17 LeafFunds17 LeafRule16 \
    SummaryA16 SummaryB16 SummaryC16 SummaryD16 SummarySets16 Finite16 \
    WordReserves17 Marginals17 LeafGate16 SummaryTests16 Record16 SummaryTransfer16 \
    Hinge16 Window16 PeakBound17 DirectVectors17 ScanLink17 SummaryBridge16 \
    FirstRates16 MixRates16 HingeCache17 SliceTest17 Classes17 PeakRows17 \
    SharpRows17 Spatial16 Book16 RestRates16 Round16 ClassPeak17 \
    FiniteRows16 Rules16 ResComplete17 MaxClass17 Checks16 ResCenter17 \
    Bands17 Fixed16 JoinBlend17 HighLink17 Nonzero16 Support16 \
    Extrema17 Least17 LightEval17 ResMass17 Sparse16 Selected17 \
    Worst17 LightA17 LightB17 LightC17 LightD17 Light17 \
    Rates17 Inner17 GlobalCap17 PriceCaps17 \
    Prune18 Six18 BandsCalc18 Cached18 ReadTiles18 Winners18 Match18 \
    TightA18 TightB18 TightC18 TightD18 TightE18 TightF18 Attain18 SharpHigh18 \
    Discount18 Plan18 UsePlan18 Curves18 LeafList18 LeafKeys18 LeafReduce18 Grouped18 Later18 Closure18 \
    Separation19 Increment19 Weight19 Coeff19 Positive19 Central19 \
    Pay19 Column19 Boundary19 Projection19 Frontier19 Transfer19 \
    Paths19 Focus19 PerfectCount19 Restricted19 Compressed19 TransportPeak19 \
    Fewer19 Orbit19 Geometry19 Select19 Count19 Combined19 \
    Matrix20 MatrixData20 MatrixRun20 Trace20 Toll20 ColKinds20 Window20 DirectMove20 \
    Ceilings20 CashA20 CashB20 CashC20 CashD20 Selection20 SparseSelection20 Uncoupled20 Flexible20 \
    DirectRows20 DirectCount20 Low20 Join20 Local20 Routes20 ColOrbit20 ColTables20 \
    ColCount20 Reduced20 Closure20 Common20 Compare20 Charges20 Tasks20 \
    BankData21 Wide21 Inner01Data21 Inner02Data21 Inner03Data21 Inner04Data21 \
    Inner05Data21 Inner06Data21 Inner07Data21 Inner08Data21 Inner09Data21 Inner10Data21 \
    Inner11Data21 Inner12Data21 Offers21 Result21 Inner21 PriceData21 \
    PriceBasis21 Price21 CheckOffer21 LedgerTest21 FinalSum21 HighSum21 \
    TailData21 TailCalc21 CornerData21 Interior21 CornerScan21 InteriorProof21 \
    CornerGeometry21 CornerFields21 LowEdges21 InteriorData21 TailChecks21 TailBound21 \
    TailClose21 MiddleCorner21 MiddleCornerData21 MiddlePart0Check21 MiddlePart1Check21 MiddlePart2Check21 \
    MiddlePart3Check21 MiddlePart4Check21 MiddlePart5Check21 MiddleParts21 HighInteriorData21 MiddlePrefix21 \
    HighInterior21 MiddleCornerProof21 RowData21 Round21 MaxWord21 MatchInner21 \
    Run0Inner21 Run1Inner21 Run2Inner21 Run3Inner21 RunInner21 FreeData21 \
    FreeRun21 Free21 TailInner21 RowEval21 RowValues0Data21 RowValues1Data21 \
    RowValues2Data21 RowValues3Data21 RowResult21 RowTests21 RowOffer21 RowMatch21 \
    RowReach21 RowExact21 RowRun0Step21 RowRun1Step21 RowRun2Step21 RowRun3Step21 \
    RowRun4Step21 RowRun5Step21 RowRunStep21 RowClose21 Closure21 FreeCount21 \
    ColumnSize21 NeedCommon21 PriceTag21; do
    echo "Compiling $mod"
    lean -s 196608 -o "$mod.olean" "$mod.lean"
    leanchecker --verbose "$mod"
done
bash ../checks/audit17.sh
bash ../checks/audit18.sh
bash ../checks/audit19.sh
bash ../checks/audit20.sh
bash ../checks/audit21.sh
echo "PASS kernel checks. Rank ten still requires Initial21 and Later21."
