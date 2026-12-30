import Clip12

/-!
# A bound uniform over all finite extensions of the 12 by 9 truncation
The two first moments are evaluated by a telescoping potential.  In particular,
the heights of an input table do not occur in the final estimate.
-/

namespace OddCoverTail
open Finset OddCoverClip
noncomputable section
set_option maxHeartbeats 800000

def width (n x y : ℝ) : ℝ :=
  n+12+4*(1+x)+8*(1+y)+(1+x)*(1+y)

lemma width_nn {n x y : ℝ} (hn : 0 ≤ n) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ width n x y := by unfold width; positivity

lemma trimmed {r x : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (j : ℕ) :
    0 ≤ min x (r^j) - min x (r^(j+1)) ∧
    min x (r^j) - min x (r^(j+1)) ≤ (1-r)*r^j := by
  have e : r^(j+1) ≤ r^j := pow_le_pow_of_le_one hr hr' (Nat.le_succ j)
  constructor
  · exact sub_nonneg.mpr (min_le_min_left _ e)
  rw [show (1-r)*r^j = r^j-r^(j+1) by rw [pow_succ]; ring]
  rcases le_total x (r^(j+1)) with h|h
  · rw [min_eq_left h, min_eq_left (h.trans e)]
    linarith
  · rw [min_eq_right h]
    exact sub_le_sub (min_le_right _ _) le_rfl
    
lemma telescope (R M : ℕ) (f g : ℕ → ℝ)
    (hg : ∀ j, 0 ≤ g j) (step : ∀ j, f j + g (j+1) = g j) :
    (∑ j ∈ range M, if R ≤ j then f j else 0) ≤ g R := by
  have e : (∑ j ∈ range M, if R ≤ j then f j else 0) + g (max R M) = g R := by
    induction M with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ]
      by_cases h : R ≤ n
      · rw [max_eq_right h] at ih
        rw [if_pos h, max_eq_right (h.trans (Nat.le_succ _)), add_assoc, step, ih]
      · rw [max_eq_left (by omega : n ≤ R)] at ih
        rw [if_neg h, add_zero, max_eq_left (by omega : n+1 ≤ R), ih]
  exact (le_add_of_nonneg_right (hg _)).trans e.le

lemma inner (n x : ℝ) (hn : 0 ≤ n) (hx : 0 ≤ x) (V N : ℕ) :
    (∑ v ∈ range N, if V ≤ v then
       ((1-1/5)*(1/5:ℝ)^v) * width n x v else 0) ≤
      (1/5:ℝ)^V * width n x (V+1/4) := by
  refine telescope V N _ (fun j => (1/5:ℝ)^j * width n x (j+1/4))
    (fun j => mul_nonneg (by positivity) (width_nn hn hx (by positivity))) ?_
  intro j
  simp only [width, pow_succ, Nat.cast_add, Nat.cast_one]
  ring

lemma outer (n y : ℝ) (hn : 0 ≤ n) (hy : 0 ≤ y) (U M : ℕ) :
    (∑ u ∈ range M, if U ≤ u then
       ((1-1/3)*(1/3:ℝ)^u) * width n u y else 0) ≤
      (1/3:ℝ)^U * width n (U+1/2) y := by
  refine telescope U M _ (fun j => (1/3:ℝ)^j * width n (j+1/2) y)
    (fun j => mul_nonneg (by positivity) (width_nn hn (by positivity) hy)) ?_
  intro j
  simp only [width, pow_succ, Nat.cast_add, Nat.cast_one]
  ring

def rect (n : ℝ) (U V u v : ℕ) : ℝ :=
  if U ≤ u then ((1-1/3)*(1/3:ℝ)^u) *
    (if V ≤ v then ((1-1/5)*(1/5:ℝ)^v) * width n u v else 0)
  else 0

lemma nonneg_rect {n : ℝ} (hn : 0 ≤ n) (U V u v : ℕ) : 0 ≤ rect n U V u v := by
  have hw := width_nn hn (Nat.cast_nonneg (α:=ℝ) u) (Nat.cast_nonneg (α:=ℝ) v)
  unfold rect
  split_ifs
  · exact mul_nonneg (mul_nonneg (by norm_num) (by positivity))
      (mul_nonneg (mul_nonneg (by norm_num) (by positivity)) hw)
  · simp
  · exact le_rfl

lemma rectangle (n : ℝ) (hn : 0 ≤ n) (U V M N : ℕ) :
    (∑ u ∈ range M, ∑ v ∈ range N, rect n U V u v) ≤
      ((1/3:ℝ)^U * width n (U+1/2) (V+1/4)) * (1/5:ℝ)^V := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (outer n (V+1/4) hn (by positivity) U M)
    (by positivity : 0 ≤ (1/5:ℝ)^V))
  rw [sum_mul]
  refine sum_le_sum fun u _ => ?_
  by_cases h : U ≤ u
  · simp only [rect, if_pos h, ← mul_sum]
    rw [mul_assoc _ (width n _ _), mul_comm (width n _ _)]
    exact mul_le_mul_of_nonneg_left (inner n u hn (by positivity) V N)
      (mul_nonneg (by norm_num) (by positivity))
  · simp [rect,h]

def outside (n x y : ℝ) (U V u v : ℕ) : ℝ :=
  if U ≤ u ∨ V ≤ v then layer 3 x u * layer 5 y v * width n u v else 0

theorem union (n x y : ℝ) (hn : 0 ≤ n) (U V M N : ℕ) :
    (∑ u ∈ range M, ∑ v ∈ range N, outside n x y U V u v) ≤
      (1/3:ℝ)^U * width n (U+1/2) (1/4) + (1/5:ℝ)^V * width n (1/2) (V+1/4) := by
  have e := add_le_add (rectangle n hn U 0 M N) (rectangle n hn 0 V M N)
  simp only [Nat.cast_zero, zero_add, pow_zero, one_mul, mul_one] at e
  rw [mul_comm (width n _ _) ((1/5:ℝ)^V)] at e
  refine le_trans ?_ e
  rw [← sum_add_distrib]
  refine sum_le_sum fun u _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun v _ => ?_
  have a := trimmed (x:=1-x) (r:=1/3) (by norm_num) (by norm_num) u
  have b := trimmed (x:=1-y) (r:=1/5) (by norm_num) (by norm_num) v
  have w := width_nn hn (Nat.cast_nonneg (α:=ℝ) u) (Nat.cast_nonneg (α:=ℝ) v)
  have h := mul_le_mul_of_nonneg_right (mul_le_mul a.2 b.2 b.1 (a.1.trans a.2)) w
  rw [mul_assoc ((1-1/3)*(1/3:ℝ)^u)] at h
  unfold outside
  split
  · next he =>
    rcases he with he|he
    · apply le_add_of_le_of_nonneg _ (nonneg_rect hn _ _ _ _)
      simpa only [rect, if_pos he, if_pos (Nat.zero_le _), layer] using h
    · apply le_add_of_nonneg_of_le (nonneg_rect hn _ _ _ _) _
      simpa only [rect, if_pos he, if_pos (Nat.zero_le _), layer] using h
  · exact add_nonneg (nonneg_rect hn _ _ _ _) (nonneg_rect hn _ _ _ _)

theorem tail12 (n x y L : ℝ) (hn : 0 ≤ n) (hL : 0 ≤ L) (M N : ℕ) :
    L * (∑ u ∈ range M, ∑ v ∈ range N, outside n x y 12 9 u v) ≤
      L * ((1/3:ℝ)^12 * width n (12+1/2) (1/4) + (1/5:ℝ)^9 * width n (1/2) (9+1/4)) := by
  apply mul_le_mul_of_nonneg_left _ hL
  simpa only [Nat.cast_ofNat] using union n x y hn 12 9 M N

end
end OddCoverTail
#print axioms OddCoverTail.tail12
