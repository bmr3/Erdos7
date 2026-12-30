import Pool14

/-!
For fixed choices before maximization, a layer product and a vertex
reserve have additive dependence on the residual column and block.
The 140 entries of any linear combination are determined by the 50
entries using c = 0 or t = 0. The claim is for unrounded quantities.
-/
namespace OddCoverShape
open OddCoverClip Finset
noncomputable section
set_option maxHeartbeats 1200000
variable {F : Frame}

theorem Site.separate_layer (S : Site F) (s : ℕ) (z : Grid) (v : ℕ)
    (c : Col) (t : Block) :
    layer 5 (S.vy s z (c,t)) v =
      layer 5 (S.vy s z (c,0)) v + layer 5 (S.vy s z (0,t)) v -
      layer 5 (S.vy s z (0,0)) v := by
  obtain ⟨a,d,h⟩ := vertical_affine (decide (S.col = z.2)) (decide (S.bl = F.block z))
    (decide (1 < s ∧ S.cutY = z)) v
  have he (j : VertY) : layer 5 (S.vy s z j) v = a+d*(cInd z j+bInd F z j) :=
    h _ _ (cInd_bounds z j).1 (cInd_bounds z j).2
      (bInd_bounds F z j).1 (bInd_bounds F z j).2
  simp only [he,cInd,bInd]
  ring

theorem Site.separate_funds (S : Site F) (s : ℕ) (W : Rule) (i : Row)
    (c : Col) (t : Block) :
    S.funds s W i (c,t) = S.funds s W i (c,0) + S.funds s W i (0,t) -
      S.funds s W i (0,0) := by
  let A (j : VertY) (z : Grid) := (1-S.vx s z i)*(1-S.vy s z j)*W.mass z
  have e (z : Grid) : A (c,t) z = A (c,0) z + A (0,t) z - A (0,0) z := by
    simp only [A,Site.vy,Site.vertical,OddCoverClip.vertical,cInd,bInd]
    ring
  have he := sum_congr (rfl : F.active = F.active) (fun z _ => e z)
  rw [sum_sub_distrib,sum_add_distrib] at he
  unfold Site.funds
  unfold A at he
  linarith only [he]

theorem separate_min (g : Col → Block → ℝ)
    (h : ∀ c t, g c t = g c 0 + g 0 t - g 0 0) :
    ∃ c t, (∀ x, g c 0 ≤ g x 0) ∧ (∀ y, g 0 t ≤ g 0 y) ∧
      ∀ x y, g c t ≤ g x y := by
  obtain ⟨c,_,hc⟩ := exists_min_image univ (fun x => g x 0) univ_nonempty
  obtain ⟨t,_,ht⟩ := exists_min_image univ (g 0) univ_nonempty
  refine ⟨c,t,fun x => hc x (mem_univ x),fun y => ht y (mem_univ y),?_⟩
  intro x y
  rw [h c t,h x y]
  exact sub_le_sub (add_le_add (hc x (mem_univ x)) (ht y (mem_univ y))) le_rfl

end
end OddCoverShape
#print axioms OddCoverShape.Site.separate_layer
#print axioms OddCoverShape.Site.separate_funds
#print axioms OddCoverShape.separate_min
