import Spatial15
import Tail12

/-! Total number of hits after filling every missing placement. -/
namespace OddCoverShape
open Finset OddCoverLive OddCoverMixed OddCoverCoupling OddCoverTail
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
variable {n : ℕ} {F : Frame} {d t : Table n} {w : Tail7}

private theorem counts : ∀ b r c, (b,r,c) ∈ forms →
    (∀ j, ((cells b r c).filter fun z => j = branch z.1).card ≤ 12) ∧
    (∀ i, ((cells b r c).filter fun z => i = z.1).card ≤ 4) ∧
    (∀ k, ((cells b r c).filter fun z => k = z.2).card ≤ 5) ∧
    (∀ u, ((cells b r c).filter fun z => u = blockNumber b (branch z.1,z.2)).card ≤ 3) :=
  by decide +kernel

lemma Frame.base_sum (F : Frame) (j : Fin 2) :
    ∑ z ∈ F.active, spotBase j z ≤ F.active.card + (12:ℝ) := by
  simp only [spotBase,sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact add_le_add le_rfl (by exact_mod_cast (counts _ _ _ F.form).1 j)

lemma Frame.row_sum (F : Frame) (i : Row) :
    ∑ z ∈ F.active, spotRow i z ≤ 4 := by
  simp only [spotRow,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast (counts _ _ _ F.form).2.1 i

lemma Frame.col_sum (F : Frame) (c : Col) :
    ∑ z ∈ F.active, spotCol c z ≤ 5 := by
  simp only [spotCol,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast (counts _ _ _ F.form).2.2.1 c

lemma Frame.block_sum (F : Frame) (j : Block) :
    ∑ z ∈ F.active, spotBlock F j z ≤ 3 := by
  simp only [spotBlock,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast (counts _ _ _ F.form).2.2.2 j

lemma Frame.cell_sum (F : Frame) {g : Grid} (hg : g ∈ F.active) :
    ∑ z ∈ F.active, spotCell g z = 1 := by simp [spotCell,hg]

private lemma group_sum (F : Frame) (g : ℕ → Grid → ℝ) (m : ℕ) {C : ℝ}
    (h : ∀ i, ∑ z ∈ F.active, g i z ≤ C) :
    ∑ z ∈ F.active, total m g z ≤ m * C := by
  simp only [total,sum_apply]
  rw [sum_comm]
  exact (sum_le_sum (s:=range m) (fun i _ => h i)).trans_eq
    (by simp only [sum_const,nsmul_eq_mul,card_range])

theorem CofactorMarks.width_bound (A : CofactorMarks F d t w) (u v : ℕ) :
    (∑ z ∈ F.active, A.load u v z) ≤ width F.active.card u v := by
  rw [A.decompose]
  simp only [Pi.add_apply,sum_add_distrib]
  have hx := group_sum F A.rowsAt (u+1) (fun i => F.row_sum _)
  have hy := group_sum F A.colsAt (v+1) (fun i => F.col_sum _)
  have hb := group_sum F A.blocksAt (v+1) (fun i => F.block_sum _)
  have hc := group_sum F (A.cellsAt v) ((u+1)*(v+1)) (C:=1)
    (fun i => (F.cell_sum (A.active _ _)).le)
  refine (add_le_add (add_le_add (add_le_add (add_le_add (F.base_sum _) hx) hy) hb) hc).trans_eq ?_
  unfold width
  push_cast
  ring

end
end OddCoverShape
#print axioms OddCoverShape.CofactorMarks.width_bound
