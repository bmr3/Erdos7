import Least17
import PeakRows17

/-! The thresholds are attained for the proposed upper tables.
The actual unconditioned costs still have to be compared to those tables. -/
namespace OddCoverPacked
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverGroups OddCoverSlots
  OddCoverInteger OddCoverCoarse OddCoverSummary
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
attribute [local irreducible] coarseRows costWord fuelWord

def MixedCap (x u : ℕ) := ∀ t : Places,
    120000 * fastBlend (decodeV16 (idx x).2.2) t (ceilingCost (tableKey x)) ≤
      u * fastBlend (decodeV16 (idx x).2.2) t (reserveN (frame16 (idx x).1))

theorem mixedCap_iff {x u : ℕ} (hx : x ∈ coarseRows) :
    MixedCap x u ↔ ceiling x ≤ u := by
  constructor
  · exact fun h => (least_ceiling x hx).2 h
  intro h t
  exact (blends17 x hx t).trans (Nat.mul_le_mul_right _ h)

theorem branch_threshold (d : ℕ) (hd : d < 2) :
    IsLeast {u : ℕ | ∀ x ∈ coarseRows, OddCoverSummary.discount x = d → MixedCap x u} (top17 d) := by
  constructor
  · intro x hx he
    rw [mixedCap_iff hx,← he]
    exact below_all x hx
  intro u hu
  obtain ⟨x,hx,hb,ht⟩ := attained_top hd
  rw [← ht]
  exact (mixedCap_iff hx).mp (hu x hx hb)

theorem initial_threshold :
    IsLeast {u : ℕ | ∀ x ∈ coarseRows, MixedCap x u} 999991505 := by
  constructor
  · intro x hx
    apply (mixedCap_iff hx).mpr
    refine (below_all _ hx).trans ?_
    unfold top17
    split <;> decide
  intro u hu
  exact (branch_threshold 1 (by decide)).2 (fun x hx _ => hu x hx)

end
end OddCoverPacked
#print axioms OddCoverPacked.branch_threshold
#print axioms OddCoverPacked.initial_threshold
