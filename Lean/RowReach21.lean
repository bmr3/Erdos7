import RowEval21

/-! The row batch tests all five auxiliary rows, so it lies between the
restricted and unrestricted layer maxima. The latter two agree. -/
namespace OddCoverBatch21
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverGroups OddCoverSlots
  OddCoverCoarse OddCoverInteger OddCoverSummary OddCoverPacked OddCoverBits20
  OddCoverRows18 OddCoverRows19 OddCoverAxes OddCoverFree21
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
attribute [local irreducible] price tag offer result valid maps18 plain19 selected20

lemma row_reach {g w : ℕ} {r : Profile15} (hw : (g,w) ∈ plans19 r)
    (x : Row) (b : Fin 2) (v : ℕ) (hv : v < 8) :
    reachLayer r g w b 0 (v+1) (x,0,0) =
    up ((rowMarks g).toFinset.sup (candidate (frame16 (g/560))
      (weighted (leadingSite (frame16 (g/560)) (x,0,0)) 0 (vertexCode (x,0,0))
        (terms g r) 0 (v+1)) b 0 (v+1))) (denX 0 * denY (v+1)) := by
  let F := frame16 (g/560)
  let P := weighted (leadingSite F (x,0,0)) 0 (vertexCode (x,0,0)) (terms g r) 0 (v+1)
  let f := candidate F P b 0 (v+1)
  let d := denX 0 * denY (v+1)
  have hr : (rowMarks g).toFinset = univ ×ˢ keepY g true (0,0) := by
    ext i
    rcases i with ⟨i,c,k⟩
    simp [rowMarks,keepY,(checks hw).1]
  have mono {s t : Finset Places} (h : s ⊆ t) : up (s.sup f) d ≤ up (t.sup f) d := by
    have he := Finset.sup_le (s:=s) (f:=f) (a:=t.sup f) fun z hz =>
      Finset.le_sup (f:=f) (h hz)
    exact Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right he d) 1)
  apply le_antisymm
  · rw [hr]
    change up (((kept w x).toFinset ×ˢ keepY g true (0,0)).sup f) d ≤ _
    exact mono (fun z hz => mem_product.mpr ⟨mem_univ z.1,(mem_product.mp hz).2⟩)
  · rw [← layer_eq hw b _ _ _ (by decide) (Nat.succ_lt_succ hv)]
    exact mono (subset_univ _)

end
end OddCoverBatch21
#print axioms OddCoverBatch21.row_reach
