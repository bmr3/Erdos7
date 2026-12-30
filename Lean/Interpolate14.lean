import Layers14

/-! For a prefix cut after the affine breakpoints, the terminal layer
is a fixed multiple of the ordinary layer. Thus the same pair of laws
interpolates all the clipped products, including both terminal indices. -/

namespace OddCoverShape
open Finset OddCoverClip
noncomputable section
set_option maxHeartbeats 1800000
variable {F : Frame}

lemma clipped_three {x : ℝ} (hx : x ≤ 5/6) {A : ℕ} (ha : 2 ≤ A) (u : ℕ) :
    clipped 3 x A u = (if u = A then 3/2 else 1) * layer 3 x u := by
  have h (n : ℕ) (hn : 2 ≤ n) :
      min (1-x) ((1/3:ℝ)^n) = (1/3:ℝ)^n :=
    tail (by norm_num) (by norm_num) (by norm_num; linarith) hn
  by_cases hu : u = A
  · subst u
    simp only [clipped, if_true, Nat.cast_ofNat, layer, h _ ha, h _ (Nat.le.step ha)]
    rw [pow_succ]
    ring
  · simp [clipped,hu]

lemma clipped_five {y : ℝ} (hy : y ≤ 7/10) {B : ℕ} (hb : 1 ≤ B) (v : ℕ) :
    clipped 5 y B v = (if v = B then 5/4 else 1) * layer 5 y v := by
  have h (n : ℕ) (hn : 1 ≤ n) :
      min (1-y) ((1/5:ℝ)^n) = (1/5:ℝ)^n :=
    tail (by norm_num) (by norm_num) (by norm_num; linarith) hn
  by_cases hv : v = B
  · subst v
    simp only [clipped, if_true, Nat.cast_ofNat, layer, h _ hb, h _ (Nat.le.step hb)]
    rw [pow_succ]
    ring
  · simp [clipped,hv]

theorem Mixture.interpolate_clipped (D : Mixture F) (s : ℕ) (z : Grid)
    (A B u v : ℕ) (ha : 2 ≤ A) (hb : 1 ≤ B) :
    clipped 3 (D.dx s z) A u * clipped 5 (D.dy s z) B v =
      ∑ i, ∑ j, (D.p i * D.q j) *
        (clipped 3 (D.vx s z i) A u * clipped 5 (D.vy s z j) B v) := by
  have hx (i : Row) : D.vx s z i ≤ 5/6 :=
    (horizontal_bounds _ _ (xInd_bounds z i).1 (xInd_bounds z i).2).2.1
  have hy (j : VertY) : D.vy s z j ≤ 7/10 :=
    (vertical_bounds _ _ _ (cInd_bounds z j).1 (cInd_bounds z j).2
      (bInd_bounds F z j).1 (bInd_bounds F z j).2).2
  rw [clipped_three (D.dx_bounds s z).2 ha, clipped_five (D.dy_bounds s z).2 hb,
    mul_mul_mul_comm, D.interpolate s z u v, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [clipped_three (hx i) ha,clipped_five (hy j) hb]
  ring

end
end OddCoverShape
#print axioms OddCoverShape.Mixture.interpolate_clipped
