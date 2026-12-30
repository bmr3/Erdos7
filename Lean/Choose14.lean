import Attach14
import Hard14

/-!
# Select a conditioned row from the actual frame

The marks in the conclusion are evaluated at the actual active cells,
including for shapes with seventeen cells. The auxiliary Fin 16 arguments
are used only by a shape that has exactly sixteen active cells.
-/
namespace OddCoverShape
open OddCoverReserve OddCoverTerminal OddCoverMixed OddCoverLive
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

private lemma reduce_marks (c j v h l i : ℕ) (hh : h < size c) (hl : l < size c) :
    observedMarks c j v (h % 16) (l % 16) i = observedMarks c j v h l i := by
  by_cases hc : c = 2
  · subst c
    rw [Nat.mod_eq_of_lt (show h < 16 from hh), Nat.mod_eq_of_lt (show l < 16 from hl)]
  · simp [observedMarks,marks,hc]

private lemma match_marks (c j v h l i : ℕ) :
    ∃ s : ℕ, s ≤ 2 ∧ ∃ k : ℕ, (k = i ∨ k = 280) ∧
      observedMarks c j v h l i =
        ((if 0 < s then h else 17),(if 1 < s then l else 17),k) := by
  by_cases hv : c = 2 ∧ v = 47
  · by_cases hj : j = 207
    · let a := observed h l i
      have he : observedMarks c j v h l i = (a.h,a.l,a.extra) := by
        simp only [observedMarks,marks,if_pos hv,if_pos hj,a,if_pos
          (show c = 2 ∧ v = 47 ∧ j = 207 from ⟨hv.1,hv.2,hj⟩)]
      have hk : a.extra = i ∨ a.extra = 280 := by
        unfold Leaf.extra
        split
        · unfold a observed
          split
          · dsimp only
            split <;> simp
          · exact Or.inr rfl
        · exact Or.inr rfl
      by_cases hx : h = 3
      · refine ⟨2,by decide,a.extra,hk,?_⟩
        rw [he]
        simp [a,observed,hx]
      · refine ⟨1,by decide,a.extra,hk,?_⟩
        rw [he]
        simp [a,observed,hx]
    · by_cases hj' : j = 11
      · refine ⟨0,by decide,prTag false i,?_,?_⟩
        · unfold prTag; split <;> simp
        · simp [observedMarks,marks,hv,hj']
      · by_cases hj'' : j = 151
        · refine ⟨0,by decide,prTag true i,?_,?_⟩
          · unfold prTag; split <;> simp
          · simp [observedMarks,marks,hv,hj'']
        · refine ⟨0,by decide,280,Or.inr rfl,?_⟩
          simp [observedMarks,marks,hv,hj,hj',hj'']
  · refine ⟨0,by decide,280,Or.inr rfl,?_⟩
    have hn : ¬ (c = 2 ∧ v = 47 ∧ j = 207) := fun h => hv ⟨h.1,h.2.1⟩
    simp [observedMarks,marks,hv,hn]

variable {n a b : ℕ} {F : Frame} {d t : Table n} {j : ℕ}

theorem Region.choose_hard (R : Region F d t a b)
    (hk : (F.shape,j,(vertexCode (R.row,R.col,R.bl)).val) ∈ hardKeys) (i : Fin 280) :
    ∃ s e row, R.toSite.Matches s e ∧ Valid e row ∧ row ∈ OddCoverAudit.rows ∧ e.xi7 = j ∧
      (e.h,e.l,e.extra) = observedMarks F.shape j (vertexCode (R.row,R.col,R.bl)).val
        (F.idx R.cutX) (F.idx R.cutY) i.val ∧
      s ≤ 2 ∧ (e.extra = i.val ∨ e.extra = 280) := by
  let x := F.idx R.cutX
  let y := F.idx R.cutY
  let v := (vertexCode (R.row,R.col,R.bl)).val
  have hx : x < size F.shape := (F.idx_spec _ R.inX).1
  have hy : y < size F.shape := (F.idx_spec _ R.inY).1
  obtain ⟨e,row,he,hm,hr,hv,_⟩ :=
    hard_select hk ⟨x % 16, Nat.mod_lt _ (by decide)⟩ ⟨y % 16, Nat.mod_lt _ (by decide)⟩ i
  have h := hm.trans (reduce_marks _ _ _ _ _ _ hx hy)
  obtain ⟨s,hs,k,hk',ho⟩ := match_marks F.shape j v x y i.val
  have hw := h.trans ho
  simp only [key,Prod.mk.injEq] at he hw
  exact ⟨s,e,row,⟨he.1,he.2.2,hw.1,hw.2.1⟩,hv,hr,he.2.1,h,hs,hw.2.2.symm ▸ hk'⟩

end
end OddCoverShape
#print axioms OddCoverShape.Region.choose_hard
