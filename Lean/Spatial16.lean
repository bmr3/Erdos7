import Record16
import SummaryBridge16
import LeafGate16

/-! End-to-end implication from the remaining tariff and maximum calculations.
The index coverage, integer cutoff checks and symmetry reductions are theorems.
The actual upper estimates for the records are still hypotheses. -/
namespace OddCoverSummary
open Finset OddCoverGroups OddCoverShape OddCoverMixed OddCoverMargin OddCoverSecondary
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 7500
attribute [local irreducible] coarseRows middleRows ordinaryRows

structure Spatial16 : Prop where
  initial : ∀ x ∈ coarseRows, UpperRow 0 x
  middle : ∀ x ∈ middleRows, UpperRow 1 x
  ordinary : ∀ x ∈ ordinaryRows, UpperRow 2 x
  secondary : LeafGate16

theorem primary_of_spatial (h : Spatial16) : Primary15 :=
  primary_partition16.mpr
    ⟨regime_of_rows coarse_ok coarse_keys h.initial,
     regime_of_rows middle_ok middle_keys h.middle,
     regime_of_rows ordinary_ok ordinary_keys h.ordinary,
     special_of_leaf_gate h.secondary⟩

theorem direct_of_spatial (h : Spatial16) : Direct14 :=
  direct_of_primary (primary_of_spatial h)

theorem goal_of_spatial (h : Spatial16) : Goal13 :=
  goal_of_direct (direct_of_spatial h)

theorem layouts_of_spatial (h : Spatial16) : CoversLayouts OddCoverAudit.rows :=
  layouts_of_certificate (certificate_of_primary (primary_of_spatial h))

theorem rank_ten_of_spatial (h : Spatial16)
    {L : ℕ} {a : Fin L → ℤ} {m : Fin L → ℕ}
    (c : OddCoverBridge.Cover a m) : 10 ≤ (univ.lcm m).primeFactors.card :=
  rank_ten_of_primary (primary_of_spatial h) c

end
end OddCoverSummary
#print axioms OddCoverSummary.primary_of_spatial
#print axioms OddCoverSummary.direct_of_spatial
#print axioms OddCoverSummary.goal_of_spatial
#print axioms OddCoverSummary.layouts_of_spatial
#print axioms OddCoverSummary.rank_ten_of_spatial
#check OddCoverSummary.rank_ten_of_spatial
