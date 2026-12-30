import Winners18
import TightA18
import TightB18
import TightC18
import TightD18
import TightE18
import TightF18

namespace OddCoverAxes.Scan18
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option Elab.async false

theorem won0 : Sharp sharp0 := by
  apply sharp_of_won checked0 [q0x23] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl
  · exact ⟨(1,1,2,1),t0x23⟩

theorem won1 : Sharp sharp1 := by
  apply sharp_of_won checked1 [q1x19,q1x23] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact ⟨(1,1,0,1),t1x19⟩
  · exact ⟨(1,1,2,1),t1x23⟩

theorem won2 : Sharp sharp2 := by
  apply sharp_of_won checked2 [q2x5,q2x23] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact ⟨(0,0,2,1),t2x5⟩
  · exact ⟨(1,1,2,1),t2x23⟩

theorem won3 : Sharp sharp3 := by
  apply sharp_of_won checked3 [q3x4,q3x5,q3x21,q3x23] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact ⟨(0,0,2,0),t3x4⟩
  · exact ⟨(0,0,2,1),t3x5⟩
  · exact ⟨(1,1,1,1),t3x21⟩
  · exact ⟨(1,1,2,1),t3x23⟩

theorem won4 : Sharp sharp4 := by
  apply sharp_of_won checked4 [q4x4,q4x5,q4x23] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact ⟨(0,0,2,0),t4x4⟩
  · exact ⟨(0,0,2,1),t4x5⟩
  · exact ⟨(1,1,2,1),t4x23⟩

theorem won5 : Sharp sharp5 := by
  apply sharp_of_won checked5 [q5x21,q5x23] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl
  · exact ⟨(1,1,1,1),t5x21⟩
  · exact ⟨(1,1,2,1),t5x23⟩

end
end OddCoverAxes.Scan18
#print axioms OddCoverAxes.Scan18.won5
