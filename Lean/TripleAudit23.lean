import TripleLocal23

/-! Collect every finite arithmetic check. This theorem contains no statement
about probability or covering systems. See note/Triple23.md for the argument. -/
namespace OddCoverTriple23
set_option maxRecDepth 15000
set_option maxHeartbeats 5000000

theorem arithmetic :
    (tranche 2 8 = true) ∧
    (tranche 10 8 = true) ∧
    (tranche 18 8 = true) ∧
    (tranche 26 8 = true) ∧
    (tranche 34 8 = true) ∧
    (tranche 42 8 = true) ∧
    (tranche 50 8 = true) ∧
    (tranche 58 6 = true) ∧
    ((List.range 7).all baseOK = true) ∧
    (blockOK 0 = true) ∧
    (blockOK 1 = true) ∧
    (blockOK 2 = true) ∧
    (blockOK 3 = true) ∧
    (blockOK 4 = true) ∧
    (blockOK 5 = true) ∧
    (blockOK 6 = true) ∧
    (blockOK 7 = true) ∧
    (blockOK 8 = true) ∧
    (globalOK = true) ∧
    (profiles 0 10 = true) ∧
    (profiles 10 10 = true) ∧
    (profiles 20 10 = true) ∧
    (profiles 30 10 = true) ∧
    (profiles 40 10 = true) ∧
    (profiles 50 10 = true) ∧
    (profiles 60 10 = true) ∧
    (profiles 70 10 = true) ∧
    (profiles 80 10 = true) ∧
    (profiles 90 10 = true) ∧
    (profiles 100 10 = true) ∧
    (profiles 110 10 = true) ∧
    (profiles 120 10 = true) ∧
    (profiles 130 10 = true) ∧
    (profiles 140 10 = true) ∧
    (profiles 150 10 = true) ∧
    (profiles 160 10 = true) ∧
    (profiles 170 10 = true) ∧
    (profiles 180 10 = true) ∧
    (profiles 190 10 = true) ∧
    (profiles 200 10 = true) ∧
    (profiles 210 10 = true) ∧
    (profiles 220 10 = true) ∧
    (profiles 230 10 = true) ∧
    (profiles 240 10 = true) ∧
    (profiles 250 10 = true) ∧
    (profiles 260 10 = true) ∧
    (profiles 270 10 = true) ∧
    (profiles 280 10 = true) ∧
    (profiles 290 10 = true) ∧
    (profiles 300 10 = true) ∧
    (profiles 310 10 = true) ∧
    (profiles 320 10 = true) ∧
    (profiles 330 10 = true) ∧
    (profiles 340 9 = true) ∧
    (((List.range 20).all fun i =>
    let d := i+7
    let s := pair d
    s.1 < s.2 && s.2 < 7 && p s.1 * p s.2 == special d) = true) ∧
    (((List.range 29).all fun d =>
    let a := fp d % 1000000
    let b := fp d / 1000000
    terms d == ([(a/10000,a%10000),(b/10000,b%10000)].filter fun x => x.2 != 0)
    && (d < 7 || d > 26 || (detail d % 1000 == special d &&
        (detail d / 10000, detail d / 1000 % 10) == pair d))) = true) ∧
    (batchOK 2 0 0 6 cases2_0 = true) ∧
    (batchOK 2 0 6 6 cases2_0 = true) ∧
    (batchOK 2 0 12 6 cases2_0 = true) ∧
    (batchOK 2 0 18 6 cases2_0 = true) ∧
    (batchOK 2 0 24 6 cases2_0 = true) ∧
    (batchOK 2 1 0 6 cases2_1 = true) ∧
    (batchOK 2 1 6 6 cases2_1 = true) ∧
    (batchOK 2 1 12 6 cases2_1 = true) ∧
    (batchOK 2 1 18 6 cases2_1 = true) ∧
    (batchOK 2 1 24 6 cases2_1 = true) ∧
    (batchOK 2 2 0 6 cases2_2 = true) ∧
    (batchOK 2 2 6 6 cases2_2 = true) ∧
    (batchOK 2 2 12 6 cases2_2 = true) ∧
    (batchOK 2 2 18 6 cases2_2 = true) ∧
    (batchOK 2 2 24 6 cases2_2 = true) ∧
    (batchOK 2 3 0 6 cases2_3 = true) ∧
    (batchOK 2 3 6 6 cases2_3 = true) ∧
    (batchOK 2 3 12 6 cases2_3 = true) ∧
    (batchOK 2 3 18 6 cases2_3 = true) ∧
    (batchOK 2 3 24 6 cases2_3 = true) ∧
    (batchOK 2 4 0 6 cases2_4 = true) ∧
    (batchOK 2 4 6 6 cases2_4 = true) ∧
    (batchOK 2 4 12 6 cases2_4 = true) ∧
    (batchOK 2 4 18 6 cases2_4 = true) ∧
    (batchOK 2 5 0 6 cases2_5 = true) ∧
    (batchOK 2 5 6 6 cases2_5 = true) ∧
    (batchOK 2 5 12 6 cases2_5 = true) ∧
    (batchOK 2 5 18 6 cases2_5 = true) ∧
    (batchOK 2 6 0 6 cases2_6 = true) ∧
    (batchOK 2 6 6 6 cases2_6 = true) ∧
    (batchOK 2 6 12 6 cases2_6 = true) ∧
    (batchOK 2 6 18 6 cases2_6 = true) ∧
    (batchOK 2 7 0 6 cases2_7 = true) ∧
    (batchOK 2 7 6 6 cases2_7 = true) ∧
    (batchOK 2 7 12 6 cases2_7 = true) ∧
    (batchOK 2 7 18 6 cases2_7 = true) ∧
    (batchOK 2 8 0 6 cases2_8 = true) ∧
    (batchOK 2 8 6 6 cases2_8 = true) ∧
    (batchOK 2 8 12 6 cases2_8 = true) ∧
    (batchOK 2 8 18 6 cases2_8 = true) ∧
    (batchOK 2 9 0 6 cases2_9 = true) ∧
    (batchOK 2 9 6 6 cases2_9 = true) ∧
    (batchOK 2 9 12 6 cases2_9 = true) ∧
    (batchOK 2 9 18 6 cases2_9 = true) ∧
    (batchOK 2 10 0 6 cases2_10 = true) ∧
    (batchOK 2 10 6 6 cases2_10 = true) ∧
    (batchOK 2 10 12 6 cases2_10 = true) ∧
    (batchOK 2 11 0 6 cases2_11 = true) ∧
    (batchOK 2 11 6 6 cases2_11 = true) ∧
    (batchOK 2 11 12 6 cases2_11 = true) ∧
    (batchOK 2 12 0 6 cases2_12 = true) ∧
    (batchOK 2 12 6 6 cases2_12 = true) ∧
    (batchOK 2 12 12 6 cases2_12 = true) ∧
    (batchOK 2 13 0 6 cases2_13 = true) ∧
    (batchOK 2 13 6 6 cases2_13 = true) ∧
    (batchOK 2 13 12 6 cases2_13 = true) ∧
    (batchOK 2 14 0 6 cases2_14 = true) ∧
    (batchOK 2 14 6 6 cases2_14 = true) ∧
    (batchOK 2 14 12 6 cases2_14 = true) ∧
    (batchOK 2 15 0 6 cases2_15 = true) ∧
    (batchOK 2 15 6 6 cases2_15 = true) ∧
    (batchOK 2 15 12 6 cases2_15 = true) ∧
    (batchOK 2 16 0 6 cases2_16 = true) ∧
    (batchOK 2 16 6 6 cases2_16 = true) ∧
    (batchOK 2 17 0 6 cases2_17 = true) ∧
    (batchOK 2 17 6 6 cases2_17 = true) ∧
    (batchOK 2 18 0 6 cases2_18 = true) ∧
    (batchOK 2 18 6 6 cases2_18 = true) ∧
    (batchOK 2 19 0 6 cases2_19 = true) ∧
    (batchOK 2 19 6 6 cases2_19 = true) ∧
    (batchOK 2 20 0 6 cases2_20 = true) ∧
    (batchOK 2 20 6 6 cases2_20 = true) ∧
    (batchOK 2 21 0 6 cases2_21 = true) ∧
    (batchOK 2 21 6 6 cases2_21 = true) ∧
    (batchOK 2 22 0 6 cases2_22 = true) ∧
    (batchOK 2 23 0 6 cases2_23 = true) ∧
    (batchOK 2 24 0 6 cases2_24 = true) ∧
    (batchOK 2 25 0 6 cases2_25 = true) ∧
    (batchOK 2 26 0 6 cases2_26 = true) ∧
    (batchOK 2 27 0 6 cases2_27 = true) ∧
    (batchOK 3 0 0 6 cases3_0 = true) ∧
    (batchOK 3 0 6 6 cases3_0 = true) ∧
    (batchOK 3 0 12 6 cases3_0 = true) ∧
    (batchOK 3 0 18 6 cases3_0 = true) ∧
    (batchOK 3 0 24 6 cases3_0 = true) ∧
    (batchOK 3 1 0 6 cases3_1 = true) ∧
    (batchOK 3 1 6 6 cases3_1 = true) ∧
    (batchOK 3 1 12 6 cases3_1 = true) ∧
    (batchOK 3 1 18 6 cases3_1 = true) ∧
    (batchOK 3 1 24 6 cases3_1 = true) ∧
    (batchOK 3 2 0 6 cases3_2 = true) ∧
    (batchOK 3 2 6 6 cases3_2 = true) ∧
    (batchOK 3 2 12 6 cases3_2 = true) ∧
    (batchOK 3 2 18 6 cases3_2 = true) ∧
    (batchOK 3 2 24 6 cases3_2 = true) ∧
    (batchOK 3 3 0 6 cases3_3 = true) ∧
    (batchOK 3 3 6 6 cases3_3 = true) ∧
    (batchOK 3 3 12 6 cases3_3 = true) ∧
    (batchOK 3 3 18 6 cases3_3 = true) ∧
    (batchOK 3 3 24 6 cases3_3 = true) ∧
    (batchOK 3 4 0 6 cases3_4 = true) ∧
    (batchOK 3 4 6 6 cases3_4 = true) ∧
    (batchOK 3 4 12 6 cases3_4 = true) ∧
    (batchOK 3 4 18 6 cases3_4 = true) ∧
    (batchOK 3 5 0 6 cases3_5 = true) ∧
    (batchOK 3 5 6 6 cases3_5 = true) ∧
    (batchOK 3 5 12 6 cases3_5 = true) ∧
    (batchOK 3 5 18 6 cases3_5 = true) ∧
    (batchOK 3 6 0 6 cases3_6 = true) ∧
    (batchOK 3 6 6 6 cases3_6 = true) ∧
    (batchOK 3 6 12 6 cases3_6 = true) ∧
    (batchOK 3 6 18 6 cases3_6 = true) ∧
    (batchOK 3 7 0 6 cases3_7 = true) ∧
    (batchOK 3 7 6 6 cases3_7 = true) ∧
    (batchOK 3 7 12 6 cases3_7 = true) ∧
    (batchOK 3 7 18 6 cases3_7 = true) ∧
    (batchOK 3 8 0 6 cases3_8 = true) ∧
    (batchOK 3 8 6 6 cases3_8 = true) ∧
    (batchOK 3 8 12 6 cases3_8 = true) ∧
    (batchOK 3 8 18 6 cases3_8 = true) ∧
    (batchOK 3 9 0 6 cases3_9 = true) ∧
    (batchOK 3 9 6 6 cases3_9 = true) ∧
    (batchOK 3 9 12 6 cases3_9 = true) ∧
    (batchOK 3 9 18 6 cases3_9 = true) ∧
    (batchOK 3 10 0 6 cases3_10 = true) ∧
    (batchOK 3 10 6 6 cases3_10 = true) ∧
    (batchOK 3 10 12 6 cases3_10 = true) ∧
    (batchOK 3 11 0 6 cases3_11 = true) ∧
    (batchOK 3 11 6 6 cases3_11 = true) ∧
    (batchOK 3 11 12 6 cases3_11 = true) ∧
    (batchOK 3 12 0 6 cases3_12 = true) ∧
    (batchOK 3 12 6 6 cases3_12 = true) ∧
    (batchOK 3 12 12 6 cases3_12 = true) ∧
    (batchOK 3 13 0 6 cases3_13 = true) ∧
    (batchOK 3 13 6 6 cases3_13 = true) ∧
    (batchOK 3 13 12 6 cases3_13 = true) ∧
    (batchOK 3 14 0 6 cases3_14 = true) ∧
    (batchOK 3 14 6 6 cases3_14 = true) ∧
    (batchOK 3 14 12 6 cases3_14 = true) ∧
    (batchOK 3 15 0 6 cases3_15 = true) ∧
    (batchOK 3 15 6 6 cases3_15 = true) ∧
    (batchOK 3 15 12 6 cases3_15 = true) ∧
    (batchOK 3 16 0 6 cases3_16 = true) ∧
    (batchOK 3 16 6 6 cases3_16 = true) ∧
    (batchOK 3 17 0 6 cases3_17 = true) ∧
    (batchOK 3 17 6 6 cases3_17 = true) ∧
    (batchOK 3 18 0 6 cases3_18 = true) ∧
    (batchOK 3 18 6 6 cases3_18 = true) ∧
    (batchOK 3 19 0 6 cases3_19 = true) ∧
    (batchOK 3 19 6 6 cases3_19 = true) ∧
    (batchOK 3 20 0 6 cases3_20 = true) ∧
    (batchOK 3 20 6 6 cases3_20 = true) ∧
    (batchOK 3 21 0 6 cases3_21 = true) ∧
    (batchOK 3 21 6 6 cases3_21 = true) ∧
    (batchOK 3 22 0 6 cases3_22 = true) ∧
    (batchOK 3 23 0 6 cases3_23 = true) ∧
    (batchOK 3 24 0 6 cases3_24 = true) ∧
    (batchOK 3 25 0 6 cases3_25 = true) ∧
    (batchOK 3 26 0 6 cases3_26 = true) ∧
    (batchOK 3 27 0 6 cases3_27 = true) ∧
    (batchOK 4 0 0 6 cases4_0 = true) ∧
    (batchOK 4 1 0 6 cases4_1 = true) ∧
    (batchOK 4 2 0 6 cases4_2 = true) ∧
    (batchOK 4 3 0 6 cases4_3 = true) ∧
    (batchOK 4 4 0 6 cases4_4 = true) ∧
    (batchOK 4 5 0 6 cases4_5 = true) ∧
    (batchOK 4 6 0 6 cases4_6 = true) ∧
    (batchOK 4 7 0 6 cases4_7 = true) ∧
    (batchOK 4 8 0 6 cases4_8 = true) ∧
    (batchOK 4 9 0 6 cases4_9 = true) ∧
    (batchOK 4 10 0 6 cases4_10 = true) ∧
    (batchOK 4 11 0 6 cases4_11 = true) ∧
    (batchOK 4 12 0 6 cases4_12 = true) ∧
    (batchOK 4 13 0 6 cases4_13 = true) ∧
    (batchOK 4 14 0 6 cases4_14 = true) ∧
    (batchOK 4 15 0 6 cases4_15 = true) ∧
    (batchOK 4 16 0 6 cases4_16 = true) ∧
    (batchOK 4 17 0 6 cases4_17 = true) ∧
    (batchOK 4 18 0 6 cases4_18 = true) ∧
    (batchOK 4 19 0 6 cases4_19 = true) ∧
    (batchOK 4 20 0 6 cases4_20 = true) ∧
    (batchOK 4 21 0 6 cases4_21 = true) ∧
    (batchOK 4 22 0 6 cases4_22 = true) ∧
    (batchOK 4 23 0 6 cases4_23 = true) ∧
    (batchOK 4 24 0 6 cases4_24 = true) ∧
    (batchOK 4 25 0 6 cases4_25 = true) ∧
    (batchOK 4 26 0 6 cases4_26 = true) ∧
    (batchOK 4 27 0 6 cases4_27 = true) :=
  ⟨moments2,
   moments10,
   moments18,
   moments26,
   moments34,
   moments42,
   moments50,
   moments58,
   base_table,
   block0,
   block1,
   block2,
   block3,
   block4,
   block5,
   block6,
   block7,
   block8,
   global_bound,
   profiles0,
   profiles10,
   profiles20,
   profiles30,
   profiles40,
   profiles50,
   profiles60,
   profiles70,
   profiles80,
   profiles90,
   profiles100,
   profiles110,
   profiles120,
   profiles130,
   profiles140,
   profiles150,
   profiles160,
   profiles170,
   profiles180,
   profiles190,
   profiles200,
   profiles210,
   profiles220,
   profiles230,
   profiles240,
   profiles250,
   profiles260,
   profiles270,
   profiles280,
   profiles290,
   profiles300,
   profiles310,
   profiles320,
   profiles330,
   profiles340,
   pair_support,
   maps,
   row2_0_0,
   row2_0_6,
   row2_0_12,
   row2_0_18,
   row2_0_24,
   row2_1_0,
   row2_1_6,
   row2_1_12,
   row2_1_18,
   row2_1_24,
   row2_2_0,
   row2_2_6,
   row2_2_12,
   row2_2_18,
   row2_2_24,
   row2_3_0,
   row2_3_6,
   row2_3_12,
   row2_3_18,
   row2_3_24,
   row2_4_0,
   row2_4_6,
   row2_4_12,
   row2_4_18,
   row2_5_0,
   row2_5_6,
   row2_5_12,
   row2_5_18,
   row2_6_0,
   row2_6_6,
   row2_6_12,
   row2_6_18,
   row2_7_0,
   row2_7_6,
   row2_7_12,
   row2_7_18,
   row2_8_0,
   row2_8_6,
   row2_8_12,
   row2_8_18,
   row2_9_0,
   row2_9_6,
   row2_9_12,
   row2_9_18,
   row2_10_0,
   row2_10_6,
   row2_10_12,
   row2_11_0,
   row2_11_6,
   row2_11_12,
   row2_12_0,
   row2_12_6,
   row2_12_12,
   row2_13_0,
   row2_13_6,
   row2_13_12,
   row2_14_0,
   row2_14_6,
   row2_14_12,
   row2_15_0,
   row2_15_6,
   row2_15_12,
   row2_16_0,
   row2_16_6,
   row2_17_0,
   row2_17_6,
   row2_18_0,
   row2_18_6,
   row2_19_0,
   row2_19_6,
   row2_20_0,
   row2_20_6,
   row2_21_0,
   row2_21_6,
   row2_22_0,
   row2_23_0,
   row2_24_0,
   row2_25_0,
   row2_26_0,
   row2_27_0,
   row3_0_0,
   row3_0_6,
   row3_0_12,
   row3_0_18,
   row3_0_24,
   row3_1_0,
   row3_1_6,
   row3_1_12,
   row3_1_18,
   row3_1_24,
   row3_2_0,
   row3_2_6,
   row3_2_12,
   row3_2_18,
   row3_2_24,
   row3_3_0,
   row3_3_6,
   row3_3_12,
   row3_3_18,
   row3_3_24,
   row3_4_0,
   row3_4_6,
   row3_4_12,
   row3_4_18,
   row3_5_0,
   row3_5_6,
   row3_5_12,
   row3_5_18,
   row3_6_0,
   row3_6_6,
   row3_6_12,
   row3_6_18,
   row3_7_0,
   row3_7_6,
   row3_7_12,
   row3_7_18,
   row3_8_0,
   row3_8_6,
   row3_8_12,
   row3_8_18,
   row3_9_0,
   row3_9_6,
   row3_9_12,
   row3_9_18,
   row3_10_0,
   row3_10_6,
   row3_10_12,
   row3_11_0,
   row3_11_6,
   row3_11_12,
   row3_12_0,
   row3_12_6,
   row3_12_12,
   row3_13_0,
   row3_13_6,
   row3_13_12,
   row3_14_0,
   row3_14_6,
   row3_14_12,
   row3_15_0,
   row3_15_6,
   row3_15_12,
   row3_16_0,
   row3_16_6,
   row3_17_0,
   row3_17_6,
   row3_18_0,
   row3_18_6,
   row3_19_0,
   row3_19_6,
   row3_20_0,
   row3_20_6,
   row3_21_0,
   row3_21_6,
   row3_22_0,
   row3_23_0,
   row3_24_0,
   row3_25_0,
   row3_26_0,
   row3_27_0,
   row4_0_0,
   row4_1_0,
   row4_2_0,
   row4_3_0,
   row4_4_0,
   row4_5_0,
   row4_6_0,
   row4_7_0,
   row4_8_0,
   row4_9_0,
   row4_10_0,
   row4_11_0,
   row4_12_0,
   row4_13_0,
   row4_14_0,
   row4_15_0,
   row4_16_0,
   row4_17_0,
   row4_18_0,
   row4_19_0,
   row4_20_0,
   row4_21_0,
   row4_22_0,
   row4_23_0,
   row4_24_0,
   row4_25_0,
   row4_26_0,
   row4_27_0⟩

#print axioms arithmetic
end OddCoverTriple23
