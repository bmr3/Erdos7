import Window14
import Nested7

namespace OddCoverShape
open Finset OddCoverClip
noncomputable section
def clipped (p : ℕ) (x : ℝ) (N k : ℕ) :=
  if k = N then min (1-x) ((1/(p:ℝ))^N) else OddCoverClip.layer (p:ℝ) x k

theorem clipped_nn {p : ℕ} (hp : 0 < p) {x : ℝ} (hx : x ≤ 1) (N k : ℕ) :
    0 ≤ clipped p x N k := by
  have h : (1:ℝ) ≤ p := by exact_mod_cast hp
  unfold clipped
  split
  · exact le_min (sub_nonneg.mpr hx) (by positivity)
  · apply sub_nonneg.mpr
    exact min_le_min le_rfl (pow_le_pow_of_le_one (by positivity)
      (one_div_le_one_div_of_le (by norm_num) h |>.trans (by norm_num)) (Nat.le_succ _))

theorem clipped_sum (p : ℕ) (x : ℝ) (N r : ℕ) (hr : r ≤ N) :
    ∑ k ∈ range (N+1), (if r ≤ k then clipped p x N k else 0) =
      min (1-x) ((1/(p:ℝ))^r) := by
  rw [← sum_filter,show (range (N+1)).filter (fun k => r ≤ k) = Ico r (N+1) by
    ext k; simp [and_comm],sum_Ico_succ_top hr]
  have e : ∑ k ∈ Ico r N, clipped p x N k =
      ∑ k ∈ Ico r N, (min (1-x) ((1/(p:ℝ))^k) -
        min (1-x) ((1/(p:ℝ))^(k+1))) :=
    sum_congr rfl fun k hk => by rw [clipped,if_neg (mem_Ico.mp hk).2.ne,layer]
  rw [e,clipped,if_pos rfl]
  clear e
  induction N, hr using Nat.le_induction with
  | base => simp
  | succ n h ih =>
    rw [sum_Ico_succ_top h]
    linarith only [ih]
end
end OddCoverShape
#print axioms OddCoverShape.clipped_sum
