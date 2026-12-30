import Width15

/-! A stopped geometric law includes its final atom without a factor
1-1/p. The finite rectangular tail has the same uniform bound as in the
infinite calculation. -/
namespace OddCoverShape
open Finset OddCoverTail
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000

def edge (p N i : ℕ) : ℝ :=
  if i = N then (1/(p:ℝ))^i else (1-1/(p:ℝ)) * (1/(p:ℝ))^i

lemma edge_nn {p : ℕ} (hp : 0 < p) (N i : ℕ) : 0 ≤ edge p N i := by
  have h : (1:ℝ) ≤ p := by exact_mod_cast hp
  have h' : 0 ≤ 1-1/(p:ℝ) := sub_nonneg.mpr
    ((one_div_le_one_div_of_le (by norm_num) h).trans (by norm_num))
  unfold edge
  split
  · positivity
  · exact mul_nonneg h' (by positivity)

lemma clipped_le_edge {p : ℕ} (hp : 0 < p) (x : ℝ) (N i : ℕ) :
    clipped p x N i ≤ edge p N i := by
  have h : (1:ℝ) ≤ p := by exact_mod_cast hp
  have h' : 1/(p:ℝ) ≤ 1 := (one_div_le_one_div_of_le (by norm_num) h).trans (by norm_num)
  unfold clipped edge
  by_cases e : i = N
  · subst i; simp only [if_true];exact min_le_right _ _
  · rw [if_neg e,if_neg e]
    exact (trimmed (x:=1-x) (by positivity) h' _).2

lemma edge_tel (p U M : ℕ) (f g : ℕ → ℝ)
    (hg : ∀ j, 0 ≤ g j) (step : ∀ j, (1-1/(p:ℝ))*(1/(p:ℝ))^j*f j + g (j+1) = g j)
    (last : (1/(p:ℝ))^M*f M ≤ g M) :
    (∑ i ∈ range (M+1), if U ≤ i then edge p M i * f i else 0) ≤ g U := by
  have H (m : ℕ) : (∑ i ∈ range m, if U ≤ i then (1-1/(p:ℝ))*(1/(p:ℝ))^i*f i else 0) +
      g (max U m) = g U := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ]
      by_cases e : U ≤ m
      · rw [max_eq_right e] at ih
        rw [if_pos e, max_eq_right (Nat.le.step e), add_assoc,step,ih]
      · rw [max_eq_left (by omega : m ≤ U)] at ih
        rw [if_neg e, add_zero,max_eq_left (by omega : m+1 ≤ U),ih]
  rw [sum_range_succ]
  refine le_trans ?_ (H M).le
  refine add_le_add (le_of_eq (sum_congr rfl fun i hi => ?_)) ?_
  · rw [edge,if_neg (mem_range.mp hi).ne]
  · rw [edge,if_pos rfl]
    split
    · next e => rwa [max_eq_right e]
    · exact hg _

lemma edgeY (n x : ℝ) (hn : 0 ≤ n) (hx : 0 ≤ x) (V N : ℕ) :
    (∑ v ∈ range (N+1), if V ≤ v then edge 5 N v * width n x v else 0) ≤
      (1/5:ℝ)^V * width n x (V+1/4) := by
  refine edge_tel 5 V N (fun j => width n x j)
    (fun j => (1/5:ℝ)^j * width n x (j+1/4))
    (fun j => mul_nonneg (by positivity) (width_nn hn hx (by positivity))) ?_ ?_
  · intro j
    norm_num [width,pow_succ]
    ring
  · norm_num
    unfold width
    linarith

lemma edgeX (n y : ℝ) (hn : 0 ≤ n) (hy : 0 ≤ y) (U M : ℕ) :
    (∑ u ∈ range (M+1), if U ≤ u then edge 3 M u * width n u y else 0) ≤
      (1/3:ℝ)^U * width n (U+1/2) y := by
  refine edge_tel 3 U M (fun j => width n j y)
    (fun j => (1/3:ℝ)^j * width n (j+1/2) y)
    (fun j => mul_nonneg (by positivity) (width_nn hn (by positivity) hy)) ?_ ?_
  · intro j
    norm_num [width,pow_succ]
    ring
  · norm_num
    unfold width
    linarith

def edgeRect (n : ℝ) (M N U V u v : ℕ) :=
  if U ≤ u then edge 3 M u * (if V ≤ v then edge 5 N v * width n u v else 0) else 0

lemma edgeRect_nn {n : ℝ} (hn : 0 ≤ n) (M N U V u v : ℕ) :
    0 ≤ edgeRect n M N U V u v := by
  unfold edgeRect
  split_ifs
  · exact mul_nonneg (edge_nn (by decide) _ _)
      (mul_nonneg (edge_nn (by decide) _ _) (width_nn hn (by positivity) (by positivity)))
  · simp
  · exact le_rfl

lemma edge_rectangle (n : ℝ) (hn : 0 ≤ n) (U V M N : ℕ) :
    (∑ u ∈ range (M+1), ∑ v ∈ range (N+1), edgeRect n M N U V u v) ≤
      ((1/3:ℝ)^U * width n (U+1/2) (V+1/4)) * (1/5:ℝ)^V := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (edgeX n (V+1/4) hn (by positivity) U M)
    (by positivity : 0 ≤ (1/5:ℝ)^V))
  rw [sum_mul]
  refine sum_le_sum fun u _ => ?_
  by_cases h : U ≤ u
  · simp only [edgeRect, if_pos h, ← mul_sum]
    rw [mul_assoc _ (width n _ _), mul_comm (width n _ _)]
    exact mul_le_mul_of_nonneg_left (edgeY n u hn (by positivity) V N) (edge_nn (by decide) _ _)
  · simp [edgeRect,h]

def edgeOutside (n : ℝ) (M N U V u v : ℕ) :=
  if U ≤ u ∨ V ≤ v then edge 3 M u * edge 5 N v * width n u v else 0

def edgeTail (n : ℝ) (U V : ℕ) :=
  (1/3:ℝ)^U * width n (U+1/2) (1/4) + (1/5:ℝ)^V * width n (1/2) (V+1/4)

theorem edge_union (n : ℝ) (hn : 0 ≤ n) (U V M N : ℕ) :
    (∑ u ∈ range (M+1), ∑ v ∈ range (N+1), edgeOutside n M N U V u v) ≤
      edgeTail n U V := by
  have e := add_le_add (edge_rectangle n hn U 0 M N) (edge_rectangle n hn 0 V M N)
  simp only [Nat.cast_zero,zero_add,pow_zero,one_mul,mul_one] at e
  rw [mul_comm (width n _ _) ((1/5:ℝ)^V)] at e
  refine le_trans ?_ e
  rw [← sum_add_distrib]
  refine sum_le_sum fun u _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun v _ => ?_
  unfold edgeOutside
  split
  · next he =>
    rcases he with he|he
    · apply le_add_of_le_of_nonneg _ (edgeRect_nn hn _ _ _ _ _ _)
      simp only [edgeRect, if_pos he, if_pos (Nat.zero_le _),mul_assoc,le_refl]
    · apply le_add_of_nonneg_of_le (edgeRect_nn hn _ _ _ _ _ _) _
      simp only [edgeRect, if_pos he, if_pos (Nat.zero_le _),mul_assoc,le_refl]
  · exact add_nonneg (edgeRect_nn hn _ _ _ _ _ _) (edgeRect_nn hn _ _ _ _ _ _)

end
end OddCoverShape
#print axioms OddCoverShape.edge_union
