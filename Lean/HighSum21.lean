import FinalSum21
import Closure18

/-! Identify the six words of the initial high price with the independently
checked maxima. This discharges the high input to from_tasks. -/
namespace OddCoverSum21
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverGroups OddCoverSlots
  OddCoverCoarse OddCoverInteger OddCoverSummary OddCoverPacked OddCoverClosure20
  OddCoverAxes.Scan18
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 10000

lemma high_code : ∀ i : Fin 6, high32 i.val = (tight i).codeA := by decide +kernel

theorem initial_high (g : ℕ) (hg : g ∈ groups17) (p : Places) :
    rawPeak (frame16 (g/560)) 12 9 (firstPrice true mainW) p ≤ high g p := by
  rw [high_eq g hg p,show high32 (g/560) = (tight (shape18 hg)).codeA from high_code (shape18 hg)]
  exact high_certified (shape18 hg) p

end
end OddCoverSum21
#print axioms OddCoverSum21.initial_high
