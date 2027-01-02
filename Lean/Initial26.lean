import InitialJobs26
import PriceCheck26

/-! From packed amounts to the original continuation price formulas. -/
namespace OddCoverBridge26
open Finset OddCoverShape OddCoverGroups OddCoverRows18 OddCoverCols20 OddCoverSlots
open OddCoverPacked OddCoverReplay24 OddCoverReplay25 OddCoverSymmetry25
open OddCoverInteger OddCoverAxes
noncomputable section
open scoped Classical
set_option maxHeartbeats 3000000
set_option maxRecDepth 60000
set_option Elab.async false
attribute [local irreducible] OddCoverBatch21.price selected20 OddCoverSum21.select frame16

def initialTable : Source := fun r g => rate g (OddCoverRows18.curve r)

theorem lane_eq (r : Profile15) (a : ℕ) (ha : a ∈ choices) (n : ℕ) (hn : n ≤ 140) :
    lane (slotIndex r) a n = OddCoverRows18.curve r a n :=
  OddCoverBatch21.price_eq r a ha n hn

theorem charges_initial : Charges initialTable := by
  intro r g p u _ v _ z hz n hn
  simp only [initialTable,rate,lane_eq r _ (active_mass hz) n hn]

theorem initial_jobs (hi : InitialBills) (hs : SplitOrigins) :
    CommonJobs initialTable ∧ SeparateJobs initialTable :=
  both_jobs hi hs charges_initial

/-- Instantiation for weighted (leadingSite F p) 0 (vertexCode p)
(tariff18 g F r) uses OddCoverRows18.scaled_eq g r p alone. -/
theorem initial_scaled (hi : InitialBills) (hs : SplitOrigins) (P : Source)
    (he : ∀ r g p u v i c, cell (frame16 (g/560)) (P r g p u v) (i,c) =
      fun n => factor (frame16 (g/560)) p u v (i,c) * OddCoverRows18.curve r (mass g i c) n) :
    CommonJobs P ∧ SeparateJobs P :=
  both_jobs hi hs fun r g p =>
    agree_packed g (P r g p) p (slotIndex r) (OddCoverRows18.curve r) (he r g p) (lane_eq r)

end
end OddCoverBridge26
#print axioms OddCoverBridge26.initial_jobs
#print axioms OddCoverBridge26.initial_scaled
