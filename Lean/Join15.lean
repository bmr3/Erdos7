import Certificate15
/-! Both numerical routes lead to the very same unrounded test.
For the early rows the comparison must be rescaled. For a conditioned
row the vertex reserve is exactly the stored reserve. -/
namespace OddCoverShape
open Finset OddCoverLive OddCoverMixed OddCoverReserve OddCoverMargin OddCoverGroups OddCoverSlots
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000
variable {F : Frame} {n a b : ℕ} {d : Table n} {P : LowPositions n}

theorem Site.good_early (D : Site F) (h : D.smallCase a b d P) :
    ∃ s W, D.good a b d P s W := by
  obtain ⟨mode,X,Y,hx⟩ := h
  let W := middle X Y
  refine ⟨0,W,?_⟩
  intro i c t
  let k := vertexCode (i,c,t)
  have hf := D.funds_floor W (fun z _ => middle_mass X Y z) i (c,t)
  refine ⟨hf,sub_nonneg.mpr ?_⟩
  have hs : D.shareAt W k = D.funds 0 W i (c,t) := by
    simp only [Site.shareAt,k,Equiv.symm_apply_apply]
  have hgap := OddCoverGap.uniform (F.early_mem mode) k
  have hp : 0 < supportMass (F.early mode) k := lt_of_lt_of_le (by norm_num) hgap.2.1
  apply le_of_mul_le_mul_right _ hp
  refine (hx k).trans ?_
  rw [show middle X Y = W from rfl,hs,mul_assoc,mul_left_comm]
  exact mul_le_mul_of_nonneg_left hgap.2.2.2 (le_trans (by norm_num) hf)

theorem Site.good_row (D : Site F) (h : D.rowCase a b d P) :
    ∃ s W, D.good a b d P s W := by
  obtain ⟨s,e,row,hm,hv,_,hr,X,Y,H⟩ := h
  refine ⟨s,tableRule hm hv X Y,?_⟩
  intro i c t
  have hgap := OddCoverGap.uniform hr (vertexCode (i,c,t))
  unfold Site.surplus
  rw [Site.funds_match hm hv X Y i (c,t)]
  exact ⟨(by norm_num : (20:ℝ)/3 ≤ 25/3).trans hgap.2.1,
    sub_nonneg.mpr ((H _).trans hgap.2.2.2)⟩

theorem direct_of_vertices (h : Vertices14) : Direct14 := by
  intro F D P
  rcases h F D P with e|r
  · exact D.good_early e
  · exact D.good_row r

end
end OddCoverShape
#print axioms OddCoverShape.direct_of_vertices
