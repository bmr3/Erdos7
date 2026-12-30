import BlendTest16

/-! Each of the 140 weighted comparisons uses just eight array accesses.
Duplicates automatically count with their full multiplicity. -/
namespace OddCoverCoarse
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverGroups
open scoped Classical

def fastBlend (v w : Places) (X : Places → ℕ) :=
  let y (i : Row) :=
    4*(4*X (i,v.2.1,v.2.2) + X (i,v.2.1,w.2.2)) +
      (4*X (i,w.2.1,v.2.2) + X (i,w.2.1,w.2.2))
  2*y v.1 + y w.1

def fastCheck (v w : Places) (C R : Places → ℕ) : Bool :=
  decide (6000 * fastBlend v w C ≤ 49999999 * fastBlend v w R)

noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500

theorem fast_eq (F : Frame) (v w : Places) (X : Places → ℕ) :
    fastBlend v w X = blendSum v w X := by
  let D := leadingSite F v
  have h := avg_nat F v w X 1
  rw [avg,Fintype.sum_prod_type] at h
  simp only [div_one,mul_one,weight,mul_assoc,← mul_sum] at h
  rw [line_sum 2 D.row w.1 (fun i => ∑ j, ylaw D w.2 j * (X (i,j):ℝ))] at h
  have hy (i : Row) := ylaw_sum D w.2 (fun j => (X (i,j):ℝ))
  rw [hy D.row,hy w.1] at h
  simp only [D,leadingSite] at h
  apply Nat.cast_injective (R := ℝ)
  simp only [fastBlend,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [h]

lemma check_eq (F : Frame) (v w : Places) (C R : Places → ℕ) :
    fastCheck v w C R = true ↔ baseCheck v w C R := by
  simp only [fastCheck,decide_eq_true_eq,fast_eq F,baseCheck]
  omega

theorem prior_of_fast (F : Frame) (v : Places) (j : Quad) (W : Rule)
    (hw : ∀ z ∈ F.active, (W.x z).val ≤ j.score F z ∧ (W.y z).val = 0)
    (hm : ∀ z ∈ F.active, W.mass z = 1)
    (C R : Places → ℕ)
    (hc : ∀ r, basePrior F 12 9 W j r ≤ (C r:ℝ)/1000000000)
    (hr : ∀ r, (R r:ℝ)/120000 ≤ baseFunds F W r)
    (h : ∀ w, fastCheck v w C R = true) :
    Prior15 F v j :=
  prior_of_base_check F v j W hw hm C R hc hr fun w => (check_eq F v w C R).mp (h w)

end
end OddCoverCoarse
#print axioms OddCoverCoarse.fast_eq
#print axioms OddCoverCoarse.prior_of_fast
