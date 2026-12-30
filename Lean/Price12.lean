import Discount12

/-!
# Exact first-prime expansion

Use the actual exponent supremum plus two. Fictitious incidences may
only increase the right hand side. No uniform height bound is required.
-/
namespace OddCoverLive
open Finset OddCoverBridge
open scoped Classical
noncomputable section
variable {L : ℕ}

def ends7 (d : Table L) := univ.filter (fun i =>
  0 < d i 2 ∧ d i 3 = 0 ∧ d i 4 = 0 ∧ d i 5 = 0 ∧
    d i 6 = 0 ∧ d i 7 = 0 ∧ d i 8 = 0)

def height7 (d : Table L) := univ.sup (fun i => d i 2) + 2

/-- Index e denotes exponent e+1. -/
def count7 (d : Table L) (w : Fin L → ℝ) (e : ℕ) :=
  ∑ i ∈ ends7 d, if d i 2 = e+1 then w i else 0

def geom7 (e : ℕ) : ℝ := 6/(7:ℝ)^(e+1)

def mark7 (x y : ℝ) (e : ℕ) : ℝ :=
  (if e = 0 then x else 0) + (if e = 1 then y else 0)

def completed7 (d : Table L) (w : Fin L → ℝ) (x y : ℝ) (e : ℕ) :=
  max (count7 d w e) (1 + mark7 x y e)

lemma raw7_sum (d : Table L) (w : Fin L → ℝ) :
    6 * raw7 d w = ∑ e ∈ range (height7 d), geom7 e * count7 d w e := by
  unfold count7
  simp only [mul_sum]
  rw [sum_comm]
  unfold raw7
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  have hpos : 0 < d i 2 := (mem_filter.mp hi).2.1
  have htop : d i 2 ≤ univ.sup (fun j => d j 2) :=
    le_sup (f := fun j => d j 2) (mem_univ i)
  rw [sum_eq_single_of_mem (d i 2 - 1)
      (mem_range.mpr (by unfold height7; omega))]
  · rw [geom7, Nat.sub_add_cancel hpos, if_pos rfl]
    ring
  · intro j _ hj
    rw [if_neg (by omega : d i 2 ≠ j+1), mul_zero]

lemma geom7_mass (n : ℕ) :
    (∑ e ∈ range n, geom7 e) = 1 - 1/(7:ℝ)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, geom7, pow_succ]
    ring

lemma marked7_sum (d : Table L) (x y : ℝ) :
    6 * floor7 x y = 1 + ∑ e ∈ range (height7 d), geom7 e * mark7 x y e := by
  have h₀ : 0 ∈ range (height7 d) := mem_range.mpr (by unfold height7; omega)
  have h₁ : 1 ∈ range (height7 d) := mem_range.mpr (by unfold height7; omega)
  simp only [mark7, mul_add, mul_ite, mul_zero, sum_add_distrib, sum_ite_eq',
     if_pos h₀, if_pos h₁, floor7, geom7]
  ring

lemma budget_completed7 (d : Table L) (w : Fin L → ℝ) (x y : ℝ) :
    6 * max (raw7 d w) (floor7 x y) ≤
      1 + ∑ e ∈ range (height7 d), geom7 e * (completed7 d w x y e - 1) := by
  rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 6)]
  apply max_le
  · rw [raw7_sum]
    calc
      _ ≤ ∑ e ∈ range (height7 d), geom7 e * completed7 d w x y e :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le_max_left _ _)
          (by unfold geom7; positivity)
      _ ≤ _ := by
        simp only [mul_sub, mul_one, sum_sub_distrib, geom7_mass]
        linarith [show 0 ≤ 1/(7:ℝ)^(height7 d) by positivity]
  · rw [marked7_sum]
    apply add_le_add le_rfl
    exact sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (by unfold completed7; rw [le_sub_iff_add_le, add_comm]; exact le_max_right _ _) (by unfold geom7; positivity)

lemma geometric_seven {k b : ℝ} (hlo : 1 ≤ k) (hk : k ≤ 3)
    (n : ℕ) (z : ℕ → ℝ)
    (hb : 6*b ≤ 1 + ∑ e ∈ range n, geom7 e * (z e-1)) :
    max (1-cap7 k+cap7 k*b) 0 ≤
      (∑ e ∈ range n, geom7 e * max (z e-k) 0) / (6-k) := by
  have h : 0 < 6-k := by linarith
  apply max_le
  · rw [show 1-cap7 k+cap7 k*b = (6*b-k)/(6-k) by unfold cap7; field_simp; ring]
    apply div_le_div_of_nonneg_right _ h.le
    calc
      _ ≤ ∑ e ∈ range n, geom7 e * (z e-k) := by
        simp only [mul_sub, mul_one, sum_sub_distrib, ← sum_mul, geom7_mass] at hb ⊢
        nlinarith [mul_nonneg (sub_nonneg.mpr hlo) (by positivity : 0 ≤ 1/(7:ℝ)^n)]
      _ ≤ _ := sum_le_sum fun _ _ =>
        mul_le_mul_of_nonneg_left (le_max_left _ _) (by unfold geom7; positivity)
  · exact div_nonneg (sum_nonneg fun _ _ => mul_nonneg
      (by unfold geom7; positivity) (le_max_right _ _)) h.le

def explicit7 (d : Table L) (w : Fin L → ℝ) (k : ℝ) (hk : k ≤ 3) (x y : ℝ) :=
  let C := padded7 d w k hk x y
  let p := (axis d 0 C 2).eraseTarget
  (∑ e ∈ range (height7 d), geom7 e * max (completed7 d w x y e - k) 0)/(6-k) +
    ∑ j ∈ p.levels, ((if j = 0 then gamma7 k x y else 1) * p.law 1 j) *
      charge univ (later7 d C) (p.accept j w)

lemma shifted_le_explicit7 (d : Table L) (w : Fin L → ℝ) {k : ℝ}
    (hlo : 1 ≤ k) (hk : k ≤ 3) (x y : ℝ) :
    shifted7 d w k hk x y ≤ explicit7 d w k hk x y := by
  let C := padded7 d w k hk x y
  let p := (axis d 0 C 2).eraseTarget
  have hH : 1 ≤ p.H := le_max_left _ _
  unfold shifted7 explicit7 first
  dsimp only
  apply add_le_add
  · unfold Axis.loss
    have hb := budget_padded7 d w k hk x y
    dsimp only at hb
    rw [hb]
    exact geometric_seven hlo hk _ _ (budget_completed7 d w x y)
  · apply sum_le_sum
    intro j _
    rw [law_seven_uniform (p:=p) rfl rfl hk hH x y j]

theorem price_le_explicit7 (d : Table L) (w : Fin L → ℝ) {k : ℝ}
    (hlo : 1 ≤ k) (hk : k ≤ 3) {x y : ℝ} (hx : x ≤ 4) (hy : y ≤ 4) :
    price d (padded7 d w k hk x y) w ≤ explicit7 d w k hk x y :=
  (price_le_shifted7 d w k hk hx hy).trans (shifted_le_explicit7 d w hlo hk x y)

theorem residual_explicit7 {d : Table L} {a b : Fin L → ℕ} (h : Residual d a b)
    {u v : ℕ} (hf : free d (layout a b) u v)
    {k : ℝ} (hlo : 1 ≤ k) (hk : k ≤ 3) {x y : ℝ} (hx : x ≤ 4) (hy : y ≤ 4) :
    1 ≤ explicit7 d (weights d (layout a b) u v) k hk x y :=
  (h.2.2.2 u v hf _).trans (price_le_explicit7 _ _ hlo hk hx hy)

end
end OddCoverLive
#print axioms OddCoverLive.raw7_sum
#print axioms OddCoverLive.budget_completed7
#print axioms OddCoverLive.geometric_seven
#print axioms OddCoverLive.price_le_explicit7
#print axioms OddCoverLive.residual_explicit7
