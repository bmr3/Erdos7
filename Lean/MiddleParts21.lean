import MiddlePart0Check21
import MiddlePart1Check21
import MiddlePart2Check21
import MiddlePart3Check21
import MiddlePart4Check21
import MiddlePart5Check21
namespace OddCoverPrefix21.Corner
set_option maxRecDepth 24000
set_option maxHeartbeats 14000000
set_option Elab.async false
noncomputable section

def words := g0 ++ g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6 ++ g7 ++ g8 ++ g9 ++ g10 ++ g11 ++ g12 ++ g13 ++ g14 ++ g15 ++ g16 ++ g17 ++ g18 ++ g19 ++ g20 ++ g21 ++ g22 ++ g23 ++ g24 ++ g25 ++ g26 ++ g27 ++ g28 ++ g29 ++ g30 ++ g31 ++ g32 ++ g33 ++ g34 ++ g35 ++ g36 ++ g37 ++ g38 ++ g39 ++ g40 ++ g41
theorem words_ok : words.all (fun p => test p.1 p.2) = true := by
  simp only [words,List.all_append,Bool.and_self, g0_ok,g1_ok,g2_ok,g3_ok,g4_ok,g5_ok,g6_ok,g7_ok,g8_ok,g9_ok,g10_ok,g11_ok,g12_ok,g13_ok,g14_ok,g15_ok,g16_ok,g17_ok,g18_ok,g19_ok,g20_ok,g21_ok,g22_ok,g23_ok,g24_ok,g25_ok,g26_ok,g27_ok,g28_ok,g29_ok,g30_ok,g31_ok,g32_ok,g33_ok,g34_ok,g35_ok,g36_ok,g37_ok,g38_ok,g39_ok,g40_ok,g41_ok]
end
end OddCoverPrefix21.Corner
#print axioms OddCoverPrefix21.Corner.words_ok
