import Peaks15
import Direct14

/-! A sufficient test with two marked cofactors and independent
maximization for all remaining cofactors. -/
namespace OddCoverGroups
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverAnalytic OddCoverMargin
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

def PeakTest15 : Prop :=
  ∀ (F : Frame) (D : Site F) (j l : Quad), ∃ (s : ℕ) (W : Rule)
    (K : Finset (Fin (count compact14))), Reps (depths compact14) K ∧ Observes F W j l ∧
    ∀ i c t, 20/3 ≤ D.funds s W i (c,t) ∧
      sumPeaks D s 18 12 (depths compact14) K j l W (vertexCode (i,c,t)) ≤
        (49999999/50000000)*D.funds s W i (c,t)

theorem direct_of_peaks (h : PeakTest15) : Direct14 := by
  intro F D P
  have hi := inj_depths compact14
  obtain ⟨A⟩ := place F _ P hi
  obtain ⟨s,W,K,hk,hw,h⟩ := h F D (A (powerTail 0)).quad (A (powerTail 1)).quad
  refine ⟨s,W,fun i c t => ⟨(h i c t).1,sub_nonneg.mpr ?_⟩⟩
  exact (vertex_peaks D s 18 12 (vertexCode (i,c,t)) W hk hi A hw).trans (h i c t).2

theorem goal_of_peaks (h : PeakTest15) : Goal13 :=
  goal_of_direct (direct_of_peaks h)

theorem layouts_of_peaks (h : PeakTest15) : CoversLayouts OddCoverAudit.rows :=
  layouts_of_full (goal_of_peaks h)

theorem rank_ten_of_peaks (h : PeakTest15)
    {L : ℕ} {a : Fin L → ℤ} {m : Fin L → ℕ}
    (c : OddCoverBridge.Cover a m) : 10 ≤ (univ.lcm m).primeFactors.card :=
  rank_ten_of_direct (direct_of_peaks h) c

end
end OddCoverGroups
#print axioms OddCoverGroups.direct_of_peaks
#print axioms OddCoverGroups.goal_of_peaks
#print axioms OddCoverGroups.layouts_of_peaks
#print axioms OddCoverGroups.rank_ten_of_peaks
