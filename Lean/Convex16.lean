import Weighted16
import Scale16
/-! Switch from a pointwise price bound to an integer layer certificate
without imposing any monotonicity on rounding errors. -/
namespace OddCoverInteger
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverGroups OddCoverCoarse OddCoverFixed
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6500
variable {F : Frame} {L : Tariff} {P : Price} {D : ℕ}

lemma plus (h : Positive L) (x y : ℝ) :
    L (fun j => ramp x j + ramp y j) = L (ramp x) + L (ramp y) := by
  simpa only [one_mul] using h.linear 1 1 (ramp x) (ramp y)

lemma together (h : Positive L) (n t : ℕ) :
    L (ramp (n + (1:ℝ))) - L (ramp n) + (L (ramp (n + (t:ℝ))) - L (ramp n)) ≤
    L (ramp (n + (1+(t:ℝ)))) - L (ramp n) := by
  have hl : L (ramp (n + (1:ℝ))) + L (ramp (n + (t:ℝ))) ≤
      L (ramp (n + (1+(t:ℝ)))) + L (ramp n) := by
    rw [← plus h,← plus h]
    refine h.order fun j => ?_
    unfold ramp
    have ht : 0 ≤ (t:ℝ) := Nat.cast_nonneg _
    simp only [max_def]
    split_ifs <;> linarith
  linarith only [hl]

lemma to_major (T : Grid → Tariff) (hT : ∀ z, Positive (T z))
    (a : ℝ) (ha : 0 ≤ a)
    (h : ∀ z ∈ F.active, ∀ n : ℕ, D * (a * T z (ramp n)) ≤ (P z n : ℝ)) :
    Major F (scaledTariff a T) P D := by
  refine ⟨h,fun z _ n t => ?_⟩
  simp only [scaledTariff,← mul_sub,← mul_add a]
  exact mul_le_mul_of_nonneg_left (together (hT z) _ _) ha

end
end OddCoverInteger
#print axioms OddCoverInteger.to_major
