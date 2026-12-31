import Later18
import Rates17

/-! The initial regime can use a different threshold for each record
from the original table. The later regimes still use their own bounds. -/
namespace OddCoverVectors
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverGroups OddCoverSlots
  OddCoverCoarse OddCoverInteger OddCoverSummary OddCoverSecondary
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
attribute [local irreducible] vectorMain vectorMiddle vectorLeaf ordinaryRows middleRows
  OddCoverReserve.ordinary OddCoverReserve.rowsOrd

theorem primary_of_later20 (initial : Regime16 OddCoverShape.coarse16) (h : Later18) :
    Primary15 := by
  refine primary_partition16.mpr ⟨initial,regime_of_rows middle_ok middle_keys ?_,
    regime_of_rows ordinary_ok ordinary_keys ?_,special_of_leaf_gate (leaf_sound rates17
    (leaf_paid (leafCaps_of_columns18 (grouped_iff_columns18.mp h.secondary))))⟩
  · intro x hx
    obtain ⟨a,ha,he,hu⟩ := middle_attained hx
    have hs := source_middle ha
    exact price_sound rates17 (price_paid (by decide) he hs hu
      ((directCap18_iff hs).mp (h.middle a ha)))
  · intro x hx
    obtain ⟨a,ha,he,hu⟩ := ordinary_attained hx
    obtain ⟨e,w,hz,hs⟩ := paired_source18 ha
    exact price_sound rates17 (price_paid (by decide) he hs hu
      ((directCap18_iff hs).mp (h.ordinary a e w hz)))

end
end OddCoverVectors
#print axioms OddCoverVectors.primary_of_later20
