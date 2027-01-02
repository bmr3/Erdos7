import Pruned26
import AllCorners26
import Finish25

/-! All common corners are checked independently. With the independent
split bounds in hand, proof of 21,357 additional mark charges suffices
for all 786,240 common-mark comparisons against the original budgets. -/
namespace CommonCorner26
open OddCoverReplay24 OddCoverReplay25
set_option maxRecDepth 50000
set_option maxHeartbeats 4000000
set_option Elab.async false

def Residual : Prop := ∀ p ∈ outstanding, Due p.1 p.2

theorem initial_sparse (hs : Splits IndependentData) (hr : Residual) : InitialBills :=
  via_jobs allPlans allIndependent allCommon checked all_corners certs hs hr

theorem outside_jobs (hs : Splits IndependentData)
    {xs : List Entry} (hx : xs ∈ CommonData) {e : Entry} (he : e ∈ xs)
    (q : OddCoverShape.Quad) (hq : (e,q) ∉ outstanding) :
    OddCoverSymmetry25.markedBill e.g (primary e.tag e.g e.key) q ≤ allowance e.tag e.g e.aux :=
  payable (all_corners xs hx e he) q (outside hs certs hx he (allCommon xs hx e he) q hq)
end CommonCorner26
#print axioms CommonCorner26.outside_jobs
#print axioms CommonCorner26.initial_sparse
