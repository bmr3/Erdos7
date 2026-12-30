import Enum15

/-! Positivity is needed only for lists that arise from seven exponents.
Replacing the integrand by its positive part changes neither side. -/
namespace OddCoverSlots
open Finset OddCoverLive OddCoverAnalytic OddCoverGroups OddCoverShape OddCoverMixed OddCoverMargin
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500

theorem box_le_enum' (G : ℕ → List Digit → ℝ)
    (hg : ∀ v : Tail7, 0 ≤ G (v 0) (tailDigits v)) :
    ∑ v ∈ tailBox, G (v 0) (tailDigits v) ≤
      ∑ e ∈ range (12+1), enumPrice 12 fixedQ (G e) := by
  let P (e : ℕ) (qs : List Digit) := max (G e qs) 0
  refine le_trans (sum_le_sum fun v _ => le_max_left _ _)
    ((box_le_enum P (fun _ _ => le_max_right _ _)).trans ?_)
  simp only [fixedQ,enumPrice,P]
  refine sum_le_sum fun e0 _ => sum_le_sum fun e1 _ =>
    sum_le_sum fun e2 _ => sum_le_sum fun e3 _ => sum_le_sum fun e4 _ =>
    sum_le_sum fun e5 _ => sum_le_sum fun e6 _ => ?_
  exact max_le le_rfl (hg ![e0,e1,e2,e3,e4,e5,e6])

end
end OddCoverSlots
#print axioms OddCoverSlots.box_le_enum'
