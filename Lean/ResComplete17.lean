import Book16
import Round16
import ResJoin17
import ResTestA17
import ResTestB17
import ResTestC17

/-! The two values at each of the six hinges coincide exactly with
the rational entries of the residual book. -/
namespace OddCoverInteger
open OddCoverSlots OddCoverResidual
set_option maxHeartbeats 2200000
set_option maxRecDepth 9500

theorem residual17_eq (t : Residual) :
    completedResidual t = evalPair (residualBook t) := by
  obtain ⟨b,j⟩ := t
  fin_cases j
  · cases b <;> exact transfer 0 batch1 check1 _
  · cases b <;> exact transfer 1 batch2 check2 _
  · cases b <;> exact transfer 2 batch3 check3 _
  · cases b <;> exact transfer 3 batch4 check4 _
  · cases b <;> exact transfer 4 batch5 check5 _
  · cases b <;> exact transfer 5 batch6 check6 _

theorem residual17 (t : Residual) :
    completedResidual t ≤ evalPair (residualBook t) :=
  (residual17_eq t).le

end OddCoverInteger
#print axioms OddCoverInteger.residual17_eq
#print axioms OddCoverInteger.residual17
#check OddCoverInteger.residual17
