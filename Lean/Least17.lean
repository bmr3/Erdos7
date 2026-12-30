import JoinBlend17
import SharpRows17

/-! Optimality of the integer ceilings for the proposed cost tables.
The comparison with baseCostN remains an independent obligation. -/
namespace OddCoverPacked
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverGroups OddCoverSlots
  OddCoverInteger OddCoverCoarse OddCoverSummary
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
attribute [local irreducible] coarseRows costWord fuelWord

theorem predecessor_fails (x : ℕ) (hx : x ∈ coarseRows) :
    ∃ t : Places,
      (ceiling x-1) * fastBlend (decodeV16 (idx x).2.2) t (reserveN (frame16 (idx x).1)) <
      120000 * fastBlend (decodeV16 (idx x).2.2) t (ceilingCost (tableKey x)) := by
  obtain ⟨r,c,b,h⟩ := residual_strict x hx
  refine ⟨(r,c,b),?_⟩
  have he : reserveN (frame16 (idx x).1) =
      fun p => slot (fuelWord (idx x).1) (index p) := funext fun p => (reserves17 _ p).symm
  unfold ceilingCost
  rw [he,fast_word,fast_word]
  exact h

theorem least_ceiling (x : ℕ) (hx : x ∈ coarseRows) :
    IsLeast {u : ℕ | ∀ t : Places,
      120000 * fastBlend (decodeV16 (idx x).2.2) t (ceilingCost (tableKey x)) ≤
        u * fastBlend (decodeV16 (idx x).2.2) t (reserveN (frame16 (idx x).1))}
      (ceiling x) := by
  refine ⟨blends17 _ hx,?_⟩
  intro u hu
  obtain ⟨t,ht⟩ := predecessor_fails _ hx
  by_contra! h
  have he := Nat.mul_le_mul_right
    (fastBlend (decodeV16 (idx x).2.2) t (reserveN (frame16 (idx x).1)))
    (show u ≤ ceiling x-1 by omega)
  exact (not_lt_of_ge ((hu t).trans he)) ht

end
end OddCoverPacked
#print axioms OddCoverPacked.predecessor_fails
#print axioms OddCoverPacked.least_ceiling
