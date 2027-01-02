import SparseInitial26
import MaskedExtra26
import Shadow26x1719
import Shadow26x1775
import ExtraRoutes26
namespace CommonCorner26
open OddCoverReplay24 OddCoverReplay25 Masked26
noncomputable section
set_option maxRecDepth 70000
set_option maxHeartbeats 90000000
set_option Elab.async false
attribute [local irreducible] OddCoverBatch21.price OddCoverGroups.frame16

def verifiedCaps : Caps := fun g b =>
  if g == 1719 then (if b.val == 0 then capX1719B0 else capX1719B1) else
    (if b.val == 0 then capX1775B0 else capX1775B1)

theorem caps_paid : Paid verifiedCaps := by
  intro g hg b i u hu h0
  rcases hg with rfl|rfl <;> rcases (show b = 0 ∨ b = 1 by omega) with rfl|rfl
  · exact edge_ok valid1719 table paidX1719B0 i hu h0
  · exact edge_ok valid1719 table paidX1719B1 i hu h0
  · exact edge_ok valid1775 table paidX1775B0 i hu h0
  · exact edge_ok valid1775 table paidX1775B1 i hu h0

def remainingJobs := leftJobs verifiedCaps extraWitness IndependentData CommonData routes
theorem remaining_count : remainingJobs.length = 16369 := by decide +kernel

def Reduced : Prop := ∀ p ∈ remainingJobs, Due p.1 p.2

theorem initial_reduced (hs : Splits IndependentData) (hr : Reduced) : InitialBills :=
  viaLeft caps_paid allPlans allIndependent allCommon checked all_corners certs hs hr

theorem outside_remaining (hs : Splits IndependentData)
    {xs : List Entry} (hx : xs ∈ CommonData) {e : Entry} (he : e ∈ xs)
    (q : OddCoverShape.Quad) (hq : (e,q) ∉ remainingJobs) :
    OddCoverSymmetry25.markedBill e.g (primary e.tag e.g e.key) q ≤ allowance e.tag e.g e.aux :=
  payable (all_corners xs hx e he) q
    (outsideLeft caps_paid hs certs hx he (allCommon xs hx e he) q hq)
end
end CommonCorner26
#print axioms CommonCorner26.caps_paid
#print axioms CommonCorner26.remaining_count
#print axioms CommonCorner26.initial_reduced
#print axioms CommonCorner26.outside_remaining
