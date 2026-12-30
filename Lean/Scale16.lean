import Funds16

/-! Scaling a single tariff before the coarse maximization. This permits
the coefficients 6/7 and 1/7 to be folded into the two integer price arrays
for the powers of seven, before rounding the individual layers. -/
namespace OddCoverCoarse
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverGroups OddCoverClip OddCoverFixed
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 6000
variable {F : Frame} {a : ℝ} {p p' : Grid → ℝ → ℝ} {ι : Type}

lemma sup_scale (S : Finset ι) (hs : S.Nonempty) (f g : ι → ℝ)
    (h : ∀ i ∈ S, a*f i ≤ g i) :
    a * S.sup' hs f ≤ S.sup' hs g := by
  obtain ⟨i,hi,he⟩ := exists_mem_eq_sup' hs f
  rw [he]
  exact (h i hi).trans (le_sup' g hi)

lemma mix_scale (n : ℕ) (f g : Bool → ℝ)
    (h : ∀ b, a*f b ≤ g b) :
    a * OddCoverCoupling.mix n f ≤ OddCoverCoupling.mix n g := by
  unfold OddCoverCoupling.mix
  rw [mul_left_comm a,mul_add a,mul_left_comm a (n:ℝ)]
  exact mul_le_mul_of_nonneg_left (add_le_add (h true)
    (mul_le_mul_of_nonneg_left (h false) (by positivity))) (by positivity)

lemma candidate_scale (hp : ∀ z ∈ F.active, ∀ x, a*p z x = p' z x)
    (b : Fin 2) (u v : ℕ) (r : Places) :
    a * F.candidate p b u v r ≤ F.candidate p' b u v r := by
  simp only [Frame.candidate,mul_add a]
  refine add_le_add ?_ ?_
  · simp only [OddCoverFixed.val,mul_sum]
    exact sum_le_sum fun z hz => (hp z hz _).le
  · let x := F.vector b u v r
    let m := (((u+1)*(v+1) : ℕ) : ℝ)
    unfold Frame.gain
    obtain ⟨z,hz,he⟩ := exists_mem_eq_sup' F.inhabited_active
      (fun z => p z (x z + m) - p z (x z))
    rw [he,mul_sub,hp z hz,hp z hz]
    exact le_sup' (fun y => p' y (x y + m) - p' y (x y)) hz

lemma coarse_scale (hp : ∀ z ∈ F.active, ∀ x, a*p z x = p' z x)
    (q : Quad) (u v : ℕ) :
    a * F.coarse p q u v ≤ F.coarse p' q u v := by
  unfold Frame.coarse
  refine mix_scale u _ _ fun i => mix_scale v _ _ fun j => mix_scale v _ _ fun k => ?_
  exact sup_scale _ _ _ _ fun r _ => candidate_scale hp q.1 u v r

def scaledTariff (a : ℝ) (L : Grid → Tariff) (z : Grid) (x : ℝ) := a * L z (ramp x)

lemma base_scale (F : Frame) (L : Grid → Tariff)
    (q : Quad) (r : Places) (u v : ℕ) :
    a * F.coarse (basePrice F L r u v) q u v ≤
      F.coarse ((leadingSite F r).shortPrice 0 (vertexCode r) (scaledTariff a L) u v) q u v := by
  refine coarse_scale (fun z _ x => ?_) q u v
  simp only [basePrice,Site.shortPrice,scaledTariff]
  ring

end
end OddCoverCoarse
#print axioms OddCoverCoarse.base_scale
