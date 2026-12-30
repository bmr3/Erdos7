import Blend16

/-! Moving maxima outside the choice of the basic vertex is an upper
bound. The minimum of the coarse and refined formulas is not interpolated. -/
namespace OddCoverCoarse
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverGroups OddCoverClip OddCoverFixed
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500
variable {F : Frame} (D : Site F) (w : Places) {ι : Type}

lemma avg_mono {f g : Places → ℝ} (h : ∀ r, f r ≤ g r) : avg D w f ≤ avg D w g :=
  sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (h r) (weight_nn D w r)

lemma avg_add (f g : Places → ℝ) :
    avg D w (fun r => f r + g r) = avg D w f + avg D w g := by
  simp only [avg,mul_add,sum_add_distrib]

lemma avg_sub (f g : Places → ℝ) :
    avg D w (fun r => f r - g r) = avg D w f - avg D w g := by
  simp only [avg,mul_sub,sum_sub_distrib]

lemma avg_const (a : ℝ) : avg D w (fun _ => a) = a := by
  rw [avg,← sum_mul,weight_sum,one_mul]

lemma avg_mul (a : ℝ) (f : Places → ℝ) :
    avg D w (fun r => a*f r) = a * avg D w f := by
  rw [avg,avg,mul_sum]
  exact sum_congr rfl fun r _ => mul_left_comm _ _ _

lemma avg_mul' (a : ℝ) (f : Places → ℝ) :
    avg D w (fun r => f r*a) = avg D w f * a := by
  simp only [avg,sum_mul,mul_assoc]

lemma avg_sum (S : Finset ι) (f : Places → ι → ℝ) :
    avg D w (fun r => ∑ i ∈ S, f r i) = ∑ i ∈ S, avg D w (fun r => f r i) := by
  simp only [avg,mul_sum]
  rw [sum_comm]

lemma avg_sum_le (S : Finset ι) (f : ι → ℝ) (g : Places → ι → ℝ)
    (h : ∀ i ∈ S, f i ≤ avg D w (fun r => g r i)) :
    ∑ i ∈ S, f i ≤ avg D w (fun r => ∑ i ∈ S, g r i) := by
  rw [avg_sum]
  exact sum_le_sum h

lemma avg_sup (S : Finset ι) (hs : S.Nonempty) (f : ι → ℝ) (g : Places → ι → ℝ)
    (h : ∀ i ∈ S, f i ≤ avg D w (fun r => g r i)) :
    S.sup' hs f ≤ avg D w (fun r => S.sup' hs (g r)) := by
  refine sup'_le hs _ fun i hi => (h i hi).trans ?_
  exact avg_mono D w fun r => le_sup' (g r) hi

lemma avg_mix (n : ℕ) (f : Bool → ℝ) (g : Places → Bool → ℝ)
    (h : ∀ i, f i ≤ avg D w (fun r => g r i)) :
    OddCoverCoupling.mix n f ≤ avg D w (fun r => OddCoverCoupling.mix n (g r)) := by
  unfold OddCoverCoupling.mix
  rw [avg_mul,avg_add,avg_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (h true)
    (mul_le_mul_of_nonneg_left (h false) (by positivity))) (by positivity)

variable {p : Grid → ℝ → ℝ} {g : Places → Grid → ℝ → ℝ}

lemma candidate_le (h : ∀ z ∈ F.active, ∀ x, p z x = avg D w (fun r => g r z x))
    (b : Fin 2) (u v : ℕ) (j : Places) :
    F.candidate p b u v j ≤ avg D w (fun r => F.candidate (g r) b u v j) := by
  simp only [Frame.candidate]
  rw [avg_add]
  refine add_le_add ?_ ?_
  · exact avg_sum_le D w F.active _ (fun r z => g r z (F.vector b u v j z))
      fun z hz => (h z hz _).le
  · unfold Frame.gain
    refine avg_sup D w F.active F.inhabited_active _
      (fun r z => g r z (F.vector b u v j z + (((u+1)*(v+1):ℕ):ℝ)) -
        g r z (F.vector b u v j z)) ?_
    intro z hz
    rw [avg_sub,h z hz,h z hz]

theorem coarse_le (h : ∀ z ∈ F.active, ∀ x, p z x = avg D w (fun r => g r z x))
    (q : Quad) (u v : ℕ) :
    F.coarse p q u v ≤ avg D w (fun r => F.coarse (g r) q u v) := by
  unfold Frame.coarse
  refine avg_mix D w u _ _ fun a => avg_mix D w v _ _ fun b => avg_mix D w v _ _ fun c => ?_
  exact avg_sup D w (allowedPlaces q a b c) (allowed_nonempty q a b c) _
    (fun r => F.candidate (g r) q.1 u v) (fun j _ => candidate_le D w h q.1 u v j)

end
end OddCoverCoarse
#print axioms OddCoverCoarse.coarse_le
