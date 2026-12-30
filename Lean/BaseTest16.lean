import Slope16

/-! A sufficient integer test for the unconditioned branch. The arrays
and their scalar slope bound are independent of the initial vertex. -/
namespace OddCoverCoarse
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverGroups OddCoverSlots OddCoverInteger
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 6000

def baseCostN (F : Frame) (A : PriceArrays) (M : ℕ) (j : Quad) (r : Places) :=
  rawPrior F 12 9 A j r (tailBill F.active.card 12 9 M)

def baseGate (F : Frame) (v : Places) (j : Quad) (A : PriceArrays) (M : ℕ) :=
  ∀ w, fastCheck v w (baseCostN F A M j) (reserveN F) = true

theorem base_le {F : Frame} {W : Rule} {A : PriceArrays} {M : ℕ}
    (ha : GoodArrays F W A 1000000000) (hc : ArrayCaps F A M) (j : Quad) (r : Places) :
    basePrior F 12 9 W j r ≤ (baseCostN F A M j r:ℝ)/1000000000 := by
  have h := raw_prior_le ha 12 9 j r _ (tailBill_le (ha.slope_le hc) 12 9)
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 1000000000),mul_comm]
  simpa only [Nat.cast_ofNat,baseCostN] using h

theorem prior_of_gate {F : Frame} {v : Places} {j : Quad} {W : Rule} {A : PriceArrays} {M : ℕ}
    (hw : ∀ z ∈ F.active, (W.x z).val ≤ j.score F z ∧ (W.y z).val = 0)
    (hm : ∀ z ∈ F.active, W.mass z = 1)
    (ha : GoodArrays F W A 1000000000) (hc : ArrayCaps F A M)
    (hg : baseGate F v j A M) : Prior15 F v j :=
  prior_of_costs F v j W hw hm (baseCostN F A M j) (base_le ha hc j) hg

theorem primary_of_gate {F : Frame} {v : Places} {j : Quad} {W : Rule} {A : PriceArrays} {M : ℕ}
    (hw : ∀ z ∈ F.active, (W.x z).val ≤ j.score F z ∧ (W.y z).val = 0)
    (hm : ∀ z ∈ F.active, W.mass z = 1)
    (ha : GoodArrays F W A 1000000000) (hc : ArrayCaps F A M)
    (hg : baseGate F v j A M) : PrimaryKey15 F v j :=
  Or.inl (prior_of_gate hw hm ha hc hg)

end
end OddCoverCoarse
#print axioms OddCoverCoarse.base_le
#print axioms OddCoverCoarse.primary_of_gate
