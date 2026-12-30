import Light17
import ResComplete17

/-! Close the two fields of Sparse16, including the normalized last mass.
The conclusions about tables are unconditional. The implications for
covers still require the separate integer spatial comparisons. -/
namespace OddCoverInteger
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverGroups OddCoverSlots OddCoverCoarse
  OddCoverAnalytic OddCoverSummary
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000

theorem sparse17 : Sparse16 :=
  ⟨OddCoverLight.light17, residual17⟩

theorem baseEstimates17 : BaseEstimates16 := sparse17.base

theorem rates17 (r : Profile15) : Accuracy r (rates16 r) :=
  baseEstimates17.accuracy r

theorem arrays17 {F : Frame} {W : Rule} {w : Weights16} {I : Finset (Fin 3)}
    (hw : WeightMatch F W w) (hi : UsesKnobs F w I) :
    GoodArrays F W (priceTable W w rates16) 1000000000 ∧
    ArrayCaps F (priceTable W w rates16) (massTable rates16 I) :=
  hw.table hi rates17

theorem primary_of_checks17 (h : Checks16 rates16) : Primary15 :=
  primary_of_sparse sparse17 h

theorem layouts_of_checks17 (h : Checks16 rates16) :
    CoversLayouts OddCoverAudit.rows :=
  layouts_of_rates baseEstimates17 h

theorem rank_ten_of_checks17 (h : Checks16 rates16)
    {L : ℕ} {a : Fin L → ℤ} {m : Fin L → ℕ}
    (c : OddCoverBridge.Cover a m) : 10 ≤ (univ.lcm m).primeFactors.card :=
  rank_ten_of_sparse sparse17 h c

end
end OddCoverInteger
#print axioms OddCoverInteger.sparse17
#print axioms OddCoverInteger.baseEstimates17
#print axioms OddCoverInteger.rates17
#print axioms OddCoverInteger.arrays17
#print axioms OddCoverInteger.rank_ten_of_checks17
#check OddCoverInteger.sparse17
#check OddCoverInteger.rank_ten_of_checks17
