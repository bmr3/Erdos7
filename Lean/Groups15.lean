import Patterns15

/-! Split the rectangular count on a layer into four groups. The ordering
retains the row, column, block and singleton at position zero in each group. -/
namespace OddCoverShape
open Finset OddCoverLive OddCoverMixed OddCoverCoupling
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 6500

variable {n : ℕ} {F : Frame} {d t : Table n} {w : Tail7}

private theorem rect (u v : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ i ∈ range (u+1), ∑ j ∈ range (v+1), f i j) =
      ∑ l ∈ range ((u+1)*(v+1)), f (l/(v+1)) (l%(v+1)) := by
  let g := fun z : ℕ × ℕ => f z.1 z.2
  rw [← sum_product (range (u+1)) (range (v+1)) g]
  symm
  apply sum_bij (fun l _ => (l/(v+1),l%(v+1)))
  · intro l hl
    exact mem_product.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul (Nat.succ_pos v)).mpr
      (mem_range.mp hl)),mem_range.mpr (Nat.mod_lt l (Nat.succ_pos v))⟩
  · intro l _ m _ he
    obtain ⟨h1,h2⟩ := Prod.mk.inj he
    calc
      l = (v+1)*(l/(v+1)) + (l%(v+1)) := (Nat.div_add_mod _ _).symm
      _ = m := by rw [h1,h2,Nat.div_add_mod]
  · rintro ⟨i,j⟩ h
    obtain ⟨hi,hj⟩ := mem_product.mp h
    have hi' : i < u+1 := mem_range.mp hi
    have hj' : j < v+1 := mem_range.mp hj
    have ht : (v+1)*i+j < (u+1)*(v+1) := by
      calc
        _ < (v+1)*(i+1) := by rw [Nat.mul_succ];omega
        _ ≤ _ := by rw [mul_comm (u+1)]; exact Nat.mul_le_mul_left _ hi'
    refine ⟨(v+1)*i+j,mem_range.mpr ht,?_⟩
    rw [Nat.mul_add_mod,Nat.mul_add_div (Nat.succ_pos v),Nat.mod_eq_of_lt hj',
      Nat.div_eq_of_lt hj',Nat.add_zero]
  · exact fun _ _ => rfl

private theorem split_rect (u v : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ i ∈ range (u+3), ∑ j ∈ range (v+2), f i j) =
    f 0 0 + f 1 0 + (∑ i ∈ range (u+1), f (i+2) 0) +
      (∑ j ∈ range (v+1), f 0 (j+1)) + (∑ j ∈ range (v+1), f 1 (j+1)) +
      ∑ l ∈ range ((u+1)*(v+1)), f (l/(v+1)+2) (l%(v+1)+1) := by
  rw [← rect u v (fun i j => f (i+2) (j+1))]
  have hx (g : ℕ → ℝ) :
      ∑ i ∈ range (u+3), g i = (∑ i ∈ range (u+1), g (i+2)) + g 1 + g 0 := by
    rw [sum_range_succ',sum_range_succ' _ (u+1)]
  rw [hx]
  simp only [sum_range_succ' _ (v+1),sum_add_distrib]
  ring

namespace CofactorMarks
variable (A : CofactorMarks F d t w)

def rowsAt (i : ℕ) := spotRow (A.atDepth (i+2) 0).1
def colsAt (j : ℕ) := spotCol (A.atDepth 0 (j+1)).2
def blocksAt (j : ℕ) := spotBlock F (F.block (A.atDepth 1 (j+1)))
def cellsAt (v l : ℕ) := spotCell (A.atDepth (l/(v+1)+2) (l%(v+1)+1))

lemma columns_zero : A.colsAt 0 = spotCol A.quad.2.2.1 := rfl
lemma rows_zero : A.rowsAt 0 = spotRow A.quad.2.1 := rfl
lemma blocks_zero : A.blocksAt 0 = spotBlock F A.quad.2.2.2 := rfl
lemma cells_zero (v : ℕ) : A.cellsAt v 0 = spotCell (A.atDepth 2 1) := by
  simp [cellsAt]

theorem decompose (u v : ℕ) :
    A.load u v = spotBase A.quad.1 +
      total (u+1) A.rowsAt + total (v+1) A.colsAt + total (v+1) A.blocksAt +
      total ((u+1)*(v+1)) (A.cellsAt v) := by
  funext z
  simp only [load,Pi.add_apply,total,sum_apply]
  rw [split_rect u v (fun i j => footprint F (A.atDepth i j) i j z)]
  simp [footprint,spotBase,quad,rowsAt,colsAt,blocksAt,cellsAt]

lemma total_tail {E : Type*} [AddCommMonoid E] (n : ℕ) (g : ℕ → E) :
    (∑ i ∈ range (n+1), g i) = g 0 + ∑ i ∈ range n, g (i+1) := by
  rw [sum_range_succ',add_comm]

theorem decompose_fixed (u v : ℕ) :
    A.load u v =
    (spotBase A.quad.1 + spotRow A.quad.2.1 + spotCol A.quad.2.2.1 +
      spotBlock F A.quad.2.2.2 + spotCell (A.atDepth 2 1)) +
    total u (fun i => A.rowsAt (i+1)) +
    total v (fun i => A.colsAt (i+1)) +
    total v (fun i => A.blocksAt (i+1)) +
    total ((u+1)*(v+1)-1) (fun i => A.cellsAt v (i+1)) := by
  rw [A.decompose]
  have he : total ((u+1)*(v+1)) (A.cellsAt v) =
      spotCell (A.atDepth 2 1) + total ((u+1)*(v+1)-1) (fun i => A.cellsAt v (i+1)) := by
    have H : 0 < (u+1)*(v+1) := by positivity
    have h := total_tail ((u+1)*(v+1)-1) (A.cellsAt v)
    rw [Nat.sub_add_cancel H,A.cells_zero v] at h
    exact h
  rw [he]
  unfold total
  rw [total_tail u A.rowsAt,total_tail v A.colsAt,total_tail v A.blocksAt,
    A.rows_zero,A.columns_zero,A.blocks_zero]
  abel

end CofactorMarks
end
end OddCoverShape
#print axioms OddCoverShape.CofactorMarks.decompose
#print axioms OddCoverShape.CofactorMarks.decompose_fixed
