import Mixture14

/-!
# Fractional subweights on the actual surviving products

No divisibility of a length by the number of grid points is required.
The same weight is used at every surviving point on a given axis in
a given cell. Each additional prefix has the clipped mass bound.
-/
namespace OddCoverShape
open Finset OddCoverMixed OddCoverLive
open OddCoverClip (ave layer)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 4500

/-- Fractions are in units of a single axis in the cell. -/
structure Trim (p o N : ℕ) (A : Finset ℕ) (x : ℝ) where
  scale : ℝ
  nn : 0 ≤ scale
  le : scale ≤ 1
  total : (A.card:ℝ) * scale = (1-x)*(p:ℝ)^N
  clip : ∀ u ≤ N, ∀ T : ℕ,
    ((A.filter fun i => i ≡ T [MOD p^(u+o)]).card:ℝ) * scale ≤
      min (1-x) ((1/(p:ℝ))^u) * (p:ℝ)^N

private theorem trim_exists {p o N : ℕ} (hp : 0 < p) {A : Finset ℕ}
    (ha : A ⊆ range (p^(N+o))) {x : ℝ} (hx : x < 1)
    (hm : (1-x)*(p:ℝ)^N ≤ (A.card:ℝ)) : Nonempty (Trim p o N A x) := by
  let w := (1-x)*(p:ℝ)^N / (A.card:ℝ)
  have hx' : 0 < 1-x := sub_pos.mpr hx
  have hr : (0:ℝ) < p := by exact_mod_cast hp
  have hc : (0:ℝ) < A.card := lt_of_lt_of_le (by positivity) hm
  have hw : w ≤ 1 := (div_le_one hc).mpr hm
  have hn : 0 ≤ w := by unfold w; positivity
  have he : (A.card:ℝ) * w = (1-x)*(p:ℝ)^N := mul_div_cancel₀ _ hc.ne'
  refine ⟨⟨w,hn,hw,he,?_⟩⟩
  intro u hu T
  let D := A.filter fun i => i ≡ T [MOD p^(u+o)]
  have hD : D ⊆ stripe p (N+o) (u+o) T := by
    intro i hi
    exact mem_filter.mpr ⟨ha (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩
  have hle := card_le_card hD
  rw [stripe_card hp (by omega),show N+o-(u+o) = N-u by omega] at hle
  have h1 : (D.card:ℝ) * w ≤ (1-x)*(p:ℝ)^N :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (filter_subset _ A))) hn).trans he.le
  have h2 : (D.card:ℝ) * w ≤ (1/(p:ℝ))^u * (p:ℝ)^N := by
    calc
      _ ≤ (D.card:ℝ) := mul_le_of_le_one_right (by positivity) hw
      _ ≤ (p:ℝ)^(N-u) := by exact_mod_cast hle
      _ = _ := by rw [div_pow,one_pow,div_mul_eq_mul_div,one_mul,div_eq_mul_inv,← pow_sub₀ _ hr.ne' hu]
  rw [min_mul_of_nonneg _ _ (by positivity : (0:ℝ) ≤ (p:ℝ)^N)]
  exact le_min h1 h2

variable {n : ℕ} {F : Frame} {d t : Table n} {a b : ℕ}

structure Region (F : Frame) (d t : Table n) (a b : ℕ) extends Mixture F where
  tx : ∀ s z, z ∈ F.active → Trim 3 2 (a+1) (X a s d t F z) (toMixture.dx s z)
  ty : ∀ s z, z ∈ F.active → Trim 5 1 (b+1) (Y b s d t F z) (toMixture.dy s z)

theorem region_exists (F : Frame) (d t : Table n) (a b : ℕ)
    (hi : Function.Injective d) (ha : ∀ k, d k 0 ≤ a+3) (hb : ∀ k, d k 1 ≤ b+2) :
    Nonempty (Region F d t a b) := by
  obtain ⟨D,hD⟩ := mixture_exists F d t a b hi ha hb
  refine ⟨⟨D,?_,?_⟩⟩
  · intro s z hz
    apply Classical.choice
    apply trim_exists (by decide) _ _ (hD s z hz).1
    · exact filter_subset _ _
    · exact (D.dx_bounds s z).2.trans_lt (by norm_num)
  · intro s z hz
    apply Classical.choice
    apply trim_exists (by decide) _ _ (hD s z hz).2
    · exact filter_subset _ _
    · exact (D.dy_bounds s z).2.trans_lt (by norm_num)

/-- One frame, one mixture for all stages, without any covering hypothesis. -/
theorem region_geometry (d t : Table n) (a b : ℕ)
    (hi : Function.Injective d) (hn : ∀ k, d k ≠ 0)
    (ha : ∀ k, d k 0 ≤ a+3) (hb : ∀ k, d k 1 ≤ b+2) :
    ∃ F : Frame, Clean d t F ∧ Nonempty (Region F d t a b) ∧
      ∀ s, Prepared d t a b s (window a b s d t F) := by
  obtain ⟨F,hF⟩ := six_forms d t hi hn
  exact ⟨F,hF,region_exists F d t a b hi ha hb,fun s => prepared_window a b s hF⟩

theorem Mixture.interpolate_area (D : Mixture F) (s : ℕ) (z : Grid) :
    (1-D.dx s z)*(1-D.dy s z) =
      ∑ i, ∑ j, (D.p i * D.q j) * ((1-D.vx s z i)*(1-D.vy s z j)) := by
  have hx : 1 - D.dx s z = ∑ i, D.p i * (1-D.vx s z i) := by
    simp only [Mixture.dx,Site.vx,Site.horizontal,OddCoverClip.horizontal,ave]
    simp only [mul_sub,mul_one,mul_div_assoc',mul_add,sum_sub_distrib,
      sum_add_distrib,← sum_div,← sum_mul,D.p_sum,one_mul]
  have hy : 1 - D.dy s z = ∑ j, D.q j * (1-D.vy s z j) := by
    simp only [Mixture.dy,Site.vy,Site.vertical,OddCoverClip.vertical,ave]
    simp only [mul_sub,mul_one,mul_div_assoc',mul_add,sum_sub_distrib,
      sum_add_distrib,← sum_div,← sum_mul,D.q_sum,one_mul]
  rw [hx,hy,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by ring

end
end OddCoverShape
#print axioms OddCoverShape.region_geometry
#print axioms OddCoverShape.Mixture.interpolate_area
