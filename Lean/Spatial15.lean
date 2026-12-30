import Jensen15

/-! Canonical placements for all layers of one vertex. A single quadruple
and a single site for 45n are used on the whole rectangle. -/
namespace OddCoverShape
open Finset OddCoverLive OddCoverMixed OddCoverCoupling OddCoverFixed OddCoverClip
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 6500
variable {n : ℕ} {F : Frame} {d t : Table n} {w : Tail7}

theorem Site.pair_nn (D : Site F) (s : ℕ) (z : Grid) (a b : ℕ) (k : Fin 140) (u v : ℕ) :
    0 ≤ D.layerPair s z a b k u v := by
  have hx (i : Row) : D.vx s z i ≤ 5/6 :=
    (horizontal_bounds _ _ (xInd_bounds z i).1 (xInd_bounds z i).2).2.1
  have hy (j : VertY) : D.vy s z j ≤ 7/10 :=
    (vertical_bounds _ _ _ (cInd_bounds z j).1 (cInd_bounds z j).2
      (bInd_bounds F z j).1 (bInd_bounds F z j).2).2
  exact mul_nonneg (clipped_nn (by decide) ((hx _).trans (by norm_num)) _ _)
    (clipped_nn (by decide) ((hy _).trans (by norm_num)) _ _)

theorem Site.charge_mono (D : Site F) (s : ℕ) (z : Grid) (a b : ℕ) (k : Fin 140)
    {f g : ℕ → ℕ → ℝ}
    (h : ∀ u < a+2, ∀ v < b+2, f u v ≤ g u v) :
    layerCharge D s z a b f k ≤ layerCharge D s z a b g k :=
  sum_le_sum fun u hu => sum_le_sum fun v hv => mul_le_mul_of_nonneg_left
    (h u (mem_range.mp hu) v (mem_range.mp hv)) (D.pair_nn s z a b k u v)

def Site.price (D : Site F) (s a b : ℕ) (k : Fin 140)
    (p : Grid → ℝ → ℝ) (u v : ℕ) (z : Grid) (x : ℝ) :=
  D.layerPair s z a b k u v * p z x

theorem Site.price_convex (D : Site F) (s a b : ℕ) (k : Fin 140)
    {p : Grid → ℝ → ℝ} (hp : ∀ z ∈ F.active, ConvexOn ℝ Set.univ (p z))
    (u v : ℕ) (z : Grid) (hz : z ∈ F.active) :
    ConvexOn ℝ Set.univ (D.price s a b k p u v z) := by
  have h := (hp z hz).smul (D.pair_nn s z a b k u v)
  simpa only [Pi.smul_def,smul_eq_mul] using h

def Site.bound (D : Site F) (s a b : ℕ) (k : Fin 140)
    (p : Grid → ℝ → ℝ) (q : Quad) :=
  min (∑ u ∈ range (a+2), ∑ v ∈ range (b+2), F.coarse (D.price s a b k p u v) q u v)
    (F.active.sup' F.inhabited_active fun y =>
      ∑ u ∈ range (a+2), ∑ v ∈ range (b+2), F.refined (D.price s a b k p u v) q u v y)

theorem CofactorMarks.spatial (A : CofactorMarks F d t w) (D : Site F) (s a b : ℕ) (k : Fin 140)
    {p : Grid → ℝ → ℝ} (hp : ∀ z ∈ F.active, ConvexOn ℝ Set.univ (p z)) :
    (∑ z ∈ F.active, layerCharge D s z a b (fun u v => p z (A.load u v z)) k) ≤
      D.bound s a b k p A.quad := by
  have h : (∑ z ∈ F.active, layerCharge D s z a b (fun u v => p z (A.load u v z)) k) =
      ∑ u ∈ range (a+2), ∑ v ∈ range (b+2),
        val F.active (D.price s a b k p u v) (A.load u v) := by
    unfold layerCharge
    rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    rw [sum_comm]
    rfl
  rw [h]
  apply le_min
  · exact sum_le_sum fun u _ => sum_le_sum fun v _ =>
      A.coarse_bound _ (D.price_convex s a b k hp u v) u v
  · refine le_trans ?_ (le_sup' (fun y => ∑ u ∈ range (a+2), ∑ v ∈ range (b+2),
      F.refined (D.price s a b k p u v) A.quad u v y) (A.active 2 1))
    exact sum_le_sum fun u _ => sum_le_sum fun v _ =>
      A.refined_bound _ (D.price_convex s a b k hp u v) u v

theorem CofactorMarks.upper_cost (A : CofactorMarks F d t w) (D : Site F)
    (s a b : ℕ) (k : Fin 140) {p : Grid → ℝ → ℝ}
    (hp : ∀ z ∈ F.active, ConvexOn ℝ Set.univ (p z))
    {g : Grid → ℕ → ℕ → ℝ}
    (hg : ∀ z ∈ F.active, ∀ u < a+2, ∀ v < b+2, g z u v ≤ p z (A.load u v z)) :
    (∑ z ∈ F.active, layerCharge D s z a b (g z) k) ≤
      D.bound s a b k p A.quad :=
  (sum_le_sum fun z hz => D.charge_mono s z a b k (hg z hz)).trans (A.spatial D s a b k hp)

theorem CofactorMarks.upper_low {P : LowPositions n} (A : CofactorMarks F d (liftLow P) w)
    (hi : Function.Injective d) (I : Finset (Fin n)) (ht : ∀ i ∈ I, tail7 d i = w)
    (D : Site F) (s a b : ℕ) (k : Fin 140) {p : Grid → ℝ → ℝ}
    (hp : ∀ z ∈ F.active, ConvexOn ℝ Set.univ (p z))
    (hm : ∀ z ∈ F.active, Monotone (p z)) :
    (∑ z ∈ F.active, layerCharge D s z a b
      (fun u v => p z (∑ i ∈ I, layerMask d P F z u v i)) k) ≤
      D.bound s a b k p A.quad :=
  A.upper_cost D s a b k hp fun z hz u _ v _ => hm z hz (A.load_low hi I ht u v hz)

end
end OddCoverShape
#print axioms OddCoverShape.CofactorMarks.spatial
#print axioms OddCoverShape.CofactorMarks.upper_low
