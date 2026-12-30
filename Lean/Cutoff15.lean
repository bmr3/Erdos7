import Terminal15

/-! Truncate the spatial optimization, without leaving out terminal atoms. -/
namespace OddCoverShape
open Finset OddCoverLive OddCoverMixed OddCoverFixed OddCoverTail OddCoverClip
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 6500
variable {n : ℕ} {F : Frame} {d t : Table n} {w : Tail7}

lemma Site.pair_le (D : Site F) (s : ℕ) (z : Grid) (a b : ℕ) (k : Fin 140) (u v : ℕ) :
    D.layerPair s z a b k u v ≤ edge 3 (a+1) u * edge 5 (b+1) v := by
  have hy (j : VertY) : D.vy s z j ≤ 7/10 :=
    (vertical_bounds _ _ _ (cInd_bounds z j).1 (cInd_bounds z j).2
      (bInd_bounds F z j).1 (bInd_bounds F z j).2).2
  exact mul_le_mul (clipped_le_edge (by decide) _ _ _) (clipped_le_edge (by decide) _ _ _)
    (clipped_nn (by decide) ((hy _).trans (by norm_num)) _ _) (edge_nn (by decide) _ _)

private theorem rect_split (U V M N : ℕ) (hU : U ≤ M) (hV : V ≤ N) (f : ℕ → ℕ → ℝ) :
    (∑ u ∈ range M, ∑ v ∈ range N, f u v) =
    (∑ u ∈ range U, ∑ v ∈ range V, f u v) +
      (∑ u ∈ range M, ∑ v ∈ range N, if U ≤ u ∨ V ≤ v then f u v else 0) := by
  have sub (a b : ℕ) (h : a ≤ b) (g : ℕ → ℝ) :
      ∑ j ∈ range a, g j = ∑ j ∈ range b, if j < a then g j else 0 := by
    rw [← sum_filter]
    have he : range a = (range b).filter fun j => j < a := by
      ext j; simp only [mem_filter,mem_range];omega
    rw [← he]
  rw [sub U M hU,← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  by_cases hu : u < U
  · rw [if_pos hu,sub V N hV,← sum_add_distrib]
    exact sum_congr rfl fun v _ => by split_ifs <;> simp <;> omega
  · simp [hu,le_of_not_gt hu]

theorem CofactorMarks.layer_linear (A : CofactorMarks F d t w) (D : Site F)
    (s a b : ℕ) (k : Fin 140) {p : Grid → ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hs : ∀ z ∈ F.active, ∀ x : ℝ, 0 ≤ x → p z x ≤ L*x) (u v : ℕ) :
    val F.active (D.price s a b k p u v) (A.load u v) ≤
    L * (edge 3 (a+1) u * edge 5 (b+1) v * width F.active.card u v) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (A.width_bound u v)
      (mul_nonneg (edge_nn (by decide) _ _) (edge_nn (by decide) _ _))) hL)
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun z hz => ?_
  have hx : 0 ≤ A.load u v z :=
    le_trans (by positivity : (0:ℝ) ≤ 1 + (A.quad.score F z : ℝ)) (A.primary_le u v z)
  calc
    _ ≤ D.layerPair s z a b k u v * (L * A.load u v z) :=
      mul_le_mul_of_nonneg_left (hs z hz _ hx) (D.pair_nn _ _ _ _ _ _ _)
    _ ≤ (edge 3 (a+1) u * edge 5 (b+1) v) * (L*A.load u v z) :=
      mul_le_mul_of_nonneg_right (D.pair_le _ _ _ _ _ _ _) (mul_nonneg hL hx)
    _ = _ := by ring

def Site.shortPrice (D : Site F) (s : ℕ) (k : Fin 140) (p : Grid → ℝ → ℝ)
    (u v : ℕ) (z : Grid) (x : ℝ) :=
  layer 3 (D.vx s z (vertexCode.symm k).1) u *
    layer 5 (D.vy s z (vertexCode.symm k).2) v * p z x

def Site.shortBound (D : Site F) (s U V : ℕ) (k : Fin 140)
    (p : Grid → ℝ → ℝ) (q : Quad) :=
  min (∑ u ∈ range U, ∑ v ∈ range V, F.coarse (D.shortPrice s k p u v) q u v)
    (F.active.sup' F.inhabited_active fun y =>
      ∑ u ∈ range U, ∑ v ∈ range V, F.refined (D.shortPrice s k p u v) q u v y)

theorem CofactorMarks.spatial_cut (A : CofactorMarks F d t w) (D : Site F)
    (s a b U V : ℕ) (k : Fin 140) (hU : U ≤ a+1) (hV : V ≤ b+1)
    {p : Grid → ℝ → ℝ} (hp : ∀ z ∈ F.active, ConvexOn ℝ Set.univ (p z))
    {L : ℝ} (hL : 0 ≤ L) (hs : ∀ z ∈ F.active, ∀ x : ℝ, 0 ≤ x → p z x ≤ L*x) :
    (∑ z ∈ F.active, layerCharge D s z a b (fun u v => p z (A.load u v z)) k) ≤
      D.shortBound s U V k p A.quad + L * edgeTail F.active.card U V := by
  let cost (u v : ℕ) := val F.active (D.price s a b k p u v) (A.load u v)
  have h : (∑ z ∈ F.active, layerCharge D s z a b (fun u v => p z (A.load u v z)) k) =
      ∑ u ∈ range (a+2), ∑ v ∈ range (b+2), cost u v := by
    unfold layerCharge
    rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    rw [sum_comm]
    rfl
  have hshort (u : ℕ) (hu : u ∈ range U) (v : ℕ) (hv : v ∈ range V) :
      D.price s a b k p u v = D.shortPrice s k p u v := by
    funext z x
    have hu' := (mem_range.mp hu).trans_le hU
    have hv' := (mem_range.mp hv).trans_le hV
    simp only [Site.price,Site.layerPair,clipped,if_neg hu'.ne,if_neg hv'.ne,Site.shortPrice,Nat.cast_ofNat]
  rw [h,rect_split U V (a+2) (b+2) (Nat.le.step hU) (Nat.le.step hV)]
  refine add_le_add ?_ ?_
  · apply le_min
    · refine sum_le_sum fun u hu => sum_le_sum fun v hv => ?_
      rw [← hshort u hu v hv]
      exact A.coarse_bound _ (D.price_convex s a b k hp u v) u v
    · refine le_trans ?_ (le_sup' (fun y => ∑ u ∈ range U, ∑ v ∈ range V,
        F.refined (D.shortPrice s k p u v) A.quad u v y) (A.active 2 1))
      refine sum_le_sum fun u hu => sum_le_sum fun v hv => ?_
      rw [← hshort u hu v hv]
      exact A.refined_bound _ (D.price_convex s a b k hp u v) u v
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (edge_union F.active.card (Nat.cast_nonneg _) U V (a+1) (b+1)) hL)
    simp only [mul_sum]
    refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
    unfold edgeOutside
    split
    · exact A.layer_linear D s a b k hL hs u v
    · simp

end
end OddCoverShape
#print axioms OddCoverShape.CofactorMarks.spatial_cut
