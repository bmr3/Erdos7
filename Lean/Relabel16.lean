import Cost16

/-! A primary key can be certified after applying any admissible
permutation to both the initial vertex and the code of 7. The same
permutation acts on all vertices, cuts, cells and the code of 49. -/
namespace OddCoverShape
open Finset OddCoverLive OddCoverMixed OddCoverGroups OddCoverMargin
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {F : Frame} (T : Reorder F)

theorem Reorder.paid16 (D : Site F) (j l : Quad)
    (h : Paid15 (T.push D) (T.q16 j) (T.q16 l)) :
    Paid15 D j l := by
  obtain ⟨s,U,V,W,hU,hV,hw,hb⟩ := h
  have hs : SameSite s (T.push D) (T.push D) :=
    ⟨rfl,rfl,rfl,fun _ => rfl,fun _ => rfl⟩
  refine ⟨s,U,V,T.pull W,hU,hV,?_,?_⟩
  · intro z hz
    have hw' := hw (T.grid z) ((T.active z).mpr hz)
    rw [T.qscore16 _ z hz,T.qscore16 _ z hz] at hw'
    exact hw'
  · intro i c t
    rw [T.funds,T.full16 hs]
    exact hb (T.rows i) (T.cols c) (T.blocks t)

theorem Reorder.prior16 (v : Row × VertY) (j : Quad)
    (h : Prior15 F.standard (T.v16 v) (T.q16 j)) :
    Prior15 F v j := by
  obtain ⟨W,hw,hb⟩ := h
  have hs : SameSite 0 (T.push (leadingSite F v)) (leadingSite F.standard (T.v16 v)) :=
    ⟨rfl,rfl,rfl,by omega,by omega⟩
  refine ⟨T.pull W,?_,?_⟩
  · intro z hz
    have hw' := hw (T.grid z) ((T.active z).mpr hz)
    rw [T.qscore16 _ z hz] at hw'
    exact hw'
  · intro i c t
    rw [T.funds,T.priorCost16 hs]
    have he (r : Row) (k : VertY) :
        (T.push (leadingSite F v)).funds 0 W r k =
          (leadingSite F.standard (T.v16 v)).funds 0 W r k := by
      simp only [Site.funds,hs.vx,hs.vy]
    rw [he]
    exact hb (T.rows i) (T.cols c) (T.blocks t)

theorem Reorder.primary16 (v : Row × VertY) (j : Quad)
    (h : PrimaryKey15 F.standard (T.v16 v) (T.q16 j)) : PrimaryKey15 F v j := by
  rcases h with h|h
  · exact Or.inl (T.prior16 v j h)
  · refine Or.inr ?_
    intro D hD l
    have he : ((T.push D).row,(T.push D).col,(T.push D).bl) = T.v16 v := by
      rw [← hD]
      rfl
    exact T.paid16 D j l (h (T.push D) he (T.q16 l))

end
end OddCoverShape
#print axioms OddCoverShape.Reorder.paid16
#print axioms OddCoverShape.Reorder.prior16
#print axioms OddCoverShape.Reorder.primary16
