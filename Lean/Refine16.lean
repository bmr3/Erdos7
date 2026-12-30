import Convex16
/-! Move positive scalar factors inside the layer maxima. There are
two different prices for the first and later powers of seven. -/
namespace OddCoverInteger
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverGroups OddCoverCoarse OddCoverFixed
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000
variable {F : Frame} {a : ℝ} {p g : RealPrice}

lemma gain_scale (hp : ∀ z ∈ F.active, ∀ x, a*p z x = g z x)
    (x : Grid → ℝ) (m : ℝ) :
    a * F.gain p x m ≤ F.gain g x m := by
  unfold Frame.gain
  refine sup_scale _ _ _ _ fun z hz => ?_
  rw [mul_sub,hp z hz,hp z hz]

lemma secondary_scale (ha : 0 ≤ a) (hp : ∀ z ∈ F.active, ∀ x, a*p z x = g z x)
    (q : Quad) (u v : ℕ) (y : Grid) (hy : y ∈ F.active) (r : Places) :
    a * F.secondary p q u v y r ≤ F.secondary g q u v y r := by
  simp only [Frame.secondary,mul_add a,mul_max_of_nonneg _ _ ha,
    mul_sub a,hp y hy]
  refine add_le_add ?_ (max_le_max le_rfl (add_le_add le_rfl (gain_scale hp _ _)))
  simp only [OddCoverFixed.val,mul_sum]
  exact sum_le_sum fun z hz => (hp z hz _).le

lemma refined_scale (ha : 0 ≤ a) (hp : ∀ z ∈ F.active, ∀ x, a*p z x = g z x)
    (q : Quad) (u v : ℕ) (y : Grid) (hy : y ∈ F.active) :
    a * F.refined p q u v y ≤ F.refined g q u v y := by
  unfold Frame.refined
  exact sup_scale _ _ _ _ (fun r _ => secondary_scale ha hp q u v y hy r)

lemma short_scale (S : Site F) (s U V : ℕ) (k : Fin 140) (T : Grid → Tariff)
    (q : Quad) (ha : 0 ≤ a) :
    a * short S s U V k T q ≤ S.shortBound s U V k (scaledTariff a T) q := by
  let p (z : Grid) (x : ℝ) := T z (ramp x)
  have hp (u v : ℕ) (z : Grid) (_hz : z ∈ F.active) (x : ℝ) :
      a * S.shortPrice s k p u v z x =
      S.shortPrice s k (scaledTariff a T) u v z x := by
    simp only [p,Site.shortPrice,scaledTariff]
    ring
  unfold short Site.shortBound
  refine le_min ((mul_le_mul_of_nonneg_left (min_le_left _ _) ha).trans ?_)
    ((mul_le_mul_of_nonneg_left (min_le_right _ _) ha).trans ?_)
  · simp only [mul_sum]
    exact sum_le_sum fun u _ => sum_le_sum fun v _ => coarse_scale (hp u v) _ _ _
  · refine sup_scale _ _ _ _ fun y hy => ?_
    simp only [mul_sum]
    exact sum_le_sum fun u _ => sum_le_sum fun v _ => refined_scale ha (hp u v) _ _ _ _ hy

end
end OddCoverInteger
#print axioms OddCoverInteger.short_scale
