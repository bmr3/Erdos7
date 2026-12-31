import InteriorData21

/-! The high tariff uses a shape-wide ceiling or one of 81 sharper
estimates. Which entries to sharpen affects only the strength of the
bound. Every comparison is recomputed in Lean. -/
namespace OddCoverPrefix21.High
open OddCoverShape OddCoverGroups
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000
set_option Elab.async false
noncomputable section

def checkHigh (item : ℕ × ℕ) :=
  cost (grid (item.1/280)) (decodeQ16 (item.1%280)) 36032716 == item.2
def chunk0 : List (ℕ × ℕ) :=
  [(507,73386416),(535,73386416),(767,70277945),(768,70277945),(769,70277945),(774,70277945),(775,70277945),(776,70277945)]
private theorem chunk0_ok : chunk0.all checkHigh = true := by decide +kernel

def chunk1 : List (ℕ × ℕ) :=
  [(781,70277945),(782,70277945),(783,70277945),(795,70277945),(796,70277945),(797,70277945),(802,70277945),(803,70277945)]
private theorem chunk1_ok : chunk1.all checkHigh = true := by decide +kernel

def chunk2 : List (ℕ × ℕ) :=
  [(804,70277945),(809,70277945),(810,70277945),(811,70277945),(823,70277945),(824,70277945),(825,70277945),(830,70277945)]
private theorem chunk2_ok : chunk2.all checkHigh = true := by decide +kernel

def chunk3 : List (ℕ × ℕ) :=
  [(831,70277945),(832,70277945),(837,70277945),(838,70277945),(839,70277945),(859,71162625),(867,71162625),(879,69893358)]
private theorem chunk3_ok : chunk3.all checkHigh = true := by decide +kernel

def chunk4 : List (ℕ × ℕ) :=
  [(1047,68987673),(1048,68987673),(1049,68987673),(1054,70277945),(1055,70277945),(1056,70277945),(1061,70277945),(1062,70277945)]
private theorem chunk4_ok : chunk4.all checkHigh = true := by decide +kernel

def chunk5 : List (ℕ × ℕ) :=
  [(1063,70277945),(1075,68987673),(1076,68987673),(1077,68987673),(1082,70277945),(1083,70277945),(1084,70277945),(1089,70277945)]
private theorem chunk5_ok : chunk5.all checkHigh = true := by decide +kernel

def chunk6 : List (ℕ × ℕ) :=
  [(1090,70277945),(1091,70277945),(1103,68987673),(1104,68987673),(1105,68987673),(1110,70277945),(1111,70277945),(1112,70277945)]
private theorem chunk6_ok : chunk6.all checkHigh = true := by decide +kernel

def chunk7 : List (ℕ × ℕ) :=
  [(1117,70277945),(1118,70277945),(1119,70277945),(1363,70277945),(1364,70277945),(1370,70277945),(1371,70277945),(1391,70277945)]
private theorem chunk7_ok : chunk7.all checkHigh = true := by decide +kernel

def chunk8 : List (ℕ × ℕ) :=
  [(1392,70277945),(1398,70277945),(1399,70277945),(1599,73386416),(1600,73386416),(1606,74676682),(1607,74676682),(1608,74676682)]
private theorem chunk8_ok : chunk8.all checkHigh = true := by decide +kernel

def chunk9 : List (ℕ × ℕ) :=
  [(1627,73386416),(1628,73386416),(1634,74676682),(1635,74676682),(1655,73386416),(1656,73386416),(1662,74676682),(1663,74676682)]
private theorem chunk9_ok : chunk9.all checkHigh = true := by decide +kernel

def chunk10 : List (ℕ × ℕ) :=
  [(1664,74676682)]
private theorem chunk10_ok : chunk10.all checkHigh = true := by decide +kernel

def entries : List (ℕ × ℕ) := chunk0 ++ chunk1 ++ chunk2 ++ chunk3 ++ chunk4 ++ chunk5 ++ chunk6 ++ chunk7 ++ chunk8 ++ chunk9 ++ chunk10
theorem entries_ok : entries.all checkHigh = true := by
  simp only [entries,List.all_append,Bool.and_self,
    chunk0_ok,chunk1_ok,chunk2_ok,chunk3_ok,chunk4_ok,chunk5_ok,chunk6_ok,chunk7_ok,chunk8_ok,chunk9_ok,chunk10_ok]

theorem entries_size : entries.length = 81 := by decide +kernel

end
end OddCoverPrefix21.High
#print axioms OddCoverPrefix21.High.entries_ok
