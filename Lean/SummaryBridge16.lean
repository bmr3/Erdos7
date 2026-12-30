import SummaryTests16
import SummaryTransfer16

/-! The three sets of records checked in the kernel. The final
implications require soundness for these exact records and a separate
proof for the three exceptional keys. -/
namespace OddCoverSummary
open Finset OddCoverShape OddCoverGroups OddCoverReserve
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
attribute [local irreducible] OddCoverShape.coarse16 middle16 ordinary16 special16
  coarseRows middleRows ordinaryRows

theorem coarse_keys : addresses coarseRows = OddCoverShape.coarse16 :=
  coarse_identity coarse_ok hard_flag middle_flag

theorem middle_keys : addresses middleRows = middle16 :=
  middle_identity coarse_ok coarse_keys middle_ok

theorem ordinary_keys : addresses ordinaryRows = ordinary16 :=
  ordinary_identity coarse_ok coarse_keys ordinary_ok

theorem ceilings_ok :
    (∀ w ∈ coarseRows, ceiling w ≤ 999999980) ∧
    (∀ w ∈ middleRows, ceiling w ≤ 999999980) ∧
    (∀ w ∈ ordinaryRows, ceiling w ≤ 999999980) :=
  ⟨fun _ hw => (coarse_ok.info hw).1, fun _ hw => (middle_ok.info hw).1,
    fun _ hw => (ordinary_ok.info hw).1⟩

theorem funds_ok :
    (∀ w ∈ middleRows, 800000 ≤ fund w) ∧
    (∀ w ∈ ordinaryRows, 800000 ≤ fund w) :=
  ⟨fun _ hw => (middle_ok.info hw).2.1.resolve_left (by decide),
    fun _ hw => (ordinary_ok.info hw).2.1.resolve_left (by decide)⟩

theorem coarse_regime (h : ∀ w ∈ coarseRows, Realizes 0 w) :
    Regime16 OddCoverShape.coarse16 := coarse_keys ▸ coarse_ok.regime h

theorem middle_regime (h : ∀ w ∈ middleRows, Realizes 1 w) :
    Regime16 middle16 := middle_keys ▸ middle_ok.regime h

theorem ordinary_regime (h : ∀ w ∈ ordinaryRows, Realizes 2 w) :
    Regime16 ordinary16 := ordinary_keys ▸ ordinary_ok.regime h

theorem direct_of_summaries (hc : ∀ w ∈ coarseRows, Realizes 0 w)
    (hm : ∀ w ∈ middleRows, Realizes 1 w) (ho : ∀ w ∈ ordinaryRows, Realizes 2 w)
    (hs : Regime16 special16) : Direct14 :=
  direct_of_partition16 (coarse_regime hc) (middle_regime hm) (ordinary_regime ho) hs

theorem rank_ten_of_summaries (hc : ∀ w ∈ coarseRows, Realizes 0 w)
    (hm : ∀ w ∈ middleRows, Realizes 1 w) (ho : ∀ w ∈ ordinaryRows, Realizes 2 w)
    (hs : Regime16 special16)
    {L : ℕ} {a : Fin L → ℤ} {m : Fin L → ℕ}
    (c : OddCoverBridge.Cover a m) : 10 ≤ (univ.lcm m).primeFactors.card :=
  rank_ten_of_partition16 (coarse_regime hc) (middle_regime hm) (ordinary_regime ho) hs c

end
end OddCoverSummary
#print axioms OddCoverSummary.coarse_keys
#print axioms OddCoverSummary.middle_keys
#print axioms OddCoverSummary.ordinary_keys
#print axioms OddCoverSummary.ceilings_ok
#print axioms OddCoverSummary.funds_ok
#print axioms OddCoverSummary.direct_of_summaries
#print axioms OddCoverSummary.rank_ten_of_summaries
