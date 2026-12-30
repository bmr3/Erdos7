import LightA17
import LightB17
import LightC17
import LightD17
import Sparse16
import Terminal17

/-! Direct kernel evaluation at all nonzero entries of the light book.
The list and its mask interpretation come from Nonzero16. No external
rational evaluator is used in the proof. -/
namespace OddCoverLight
open Finset OddCoverSlots OddCoverShape OddCoverInteger
noncomputable section
set_option maxHeartbeats 10000000
set_option maxRecDepth 23000

theorem result_eq (x : Index16) :
    ev (result x) = lastMass (lightVec x.1) *
      part (lightVec x.1) x.2.1 (atom (x.2.2.val+1)) := by
  have hp : 1 ≤ primeAt (lastIdx (lightVec x.1)) := by
    generalize lastIdx (lightVec x.1) = k
    fin_cases k <;> decide
  simp only [result,ev_times,ev_make,ev_part,Nat.cast_sub hp,Nat.cast_one,lastMass]

theorem all_light : (indices16.filter present16).all accepted = true := by
  refine List.all_eq_true.mpr ?_
  intro x hx
  by_cases hA : x.1.2.val ≤ 4
  · exact List.all_eq_true.mp groupA x (List.mem_filter.mpr ⟨hx,decide_eq_true_iff.mpr hA⟩)
  by_cases hB : x.1.2.val = 5
  · exact List.all_eq_true.mp groupB x (List.mem_filter.mpr ⟨hx,decide_eq_true_iff.mpr hB⟩)
  by_cases hC : x.1.2.val = 6 ∧ x.1.1.val < 4
  · exact List.all_eq_true.mp groupC x (List.mem_filter.mpr ⟨hx,decide_eq_true_iff.mpr hC⟩)
  by_cases hD : x.1.2.val = 6 ∧ 4 ≤ x.1.1.val
  · exact List.all_eq_true.mp groupD x (List.mem_filter.mpr ⟨hx,decide_eq_true_iff.mpr hD⟩)
  have := x.1.2.isLt
  omega

theorem light17 (x : Index16) (hx : x ∈ indices16.filter present16) :
    lightBound x := by
  have h : check (result x) (lightBook (pairMask x.1) x.2.1 x.2.2) = true :=
    List.all_eq_true.mp all_light x hx
  have he := ev_check h
  rw [result_eq] at he
  exact he

end
end OddCoverLight
#print axioms OddCoverLight.all_light
#print axioms OddCoverLight.light17
#check OddCoverLight.light17
