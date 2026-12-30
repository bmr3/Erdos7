import Mathlib.Analysis.Convex.Jensen
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Interpolation on the 135 and 225 subdivisions

For a fixed cell, x and y are the fractions removed horizontally and vertically.
The refined horizontal law must use the smaller of the surviving width and
the first ternary tail. The observed position of 27 keeps all vertices for
this cell on the same side of the resulting breakpoint.

This file addresses interpolation of the exact layer masses before any
maximization, for arbitrary real coefficients fixed throughout the mixture.
-/

namespace OddCoverClip
open Finset
noncomputable section

/-- Difference of successive prefix bounds, with the cell width as mass cap. -/
def layer (p x : ℝ) (u : ℕ) : ℝ :=
  min (1-x) ((1/p)^u) - min (1-x) ((1/p)^(u+1))

lemma tail {a b : ℝ} (h : 0 ≤ a) (k : a ≤ 1) {r n : ℕ}
    (hb : a^r ≤ b) (hn : r ≤ n) : min b (a^n) = a^n :=
  min_eq_right ((pow_le_pow_of_le_one h k hn).trans hb)

/-- Exact clipped masses. At depth 1 the excess deleted after depth 0
is subtracted from 2/9. -/
theorem ternary (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ 5/6) (u : ℕ) :
    layer 3 x u = match u with
      | 0 => max 0 (2/3 - x)
      | 1 => 2/9 - max 0 (x - 2/3)
      | n+2 => (1/3 : ℝ)^(n+2) - (1/3 : ℝ)^(n+2+1) := by
  have t : ∀ n : ℕ, 2 ≤ n → min (1-x) ((1/3 : ℝ)^n) = (1/3 : ℝ)^n :=
    fun n hn => tail (by norm_num) (by norm_num) (by norm_num; linarith) hn
  unfold layer
  rcases u with _|_|n
  · simp only [pow_zero, zero_add, pow_one]
    rw [min_eq_left (by linarith : 1-x ≤ 1)]
    by_cases h : x ≤ 2/3
    · rw [min_eq_right (by linarith : (1/3 : ℝ) ≤ 1-x), max_eq_right (by linarith)]
      ring
    · rw [min_eq_left (by linarith : 1-x ≤ (1/3 : ℝ)), max_eq_left (by linarith)]
      ring
  · rw [t 2 le_rfl, pow_one]
    by_cases h : x ≤ 2/3
    · rw [min_eq_right (by linarith : (1/3 : ℝ) ≤ 1-x), max_eq_left (by linarith : x - 2/3 ≤ 0)]
      ring
    · rw [min_eq_left (by linarith : 1-x ≤ (1/3 : ℝ)), max_eq_right (by linarith : 0 ≤ x - 2/3)]
      ring
  · rw [t _ (by omega), t _ (by omega)]

theorem quinary (y : ℝ) (hy : 0 ≤ y) (hu : y ≤ 7/10) (v : ℕ) :
    layer 5 y v = match v with
      | 0 => 4/5 - y
      | n+1 => (1/5 : ℝ)^(n+1) - (1/5 : ℝ)^(n+1+1) := by
  have t : ∀ n : ℕ, 1 ≤ n → min (1-y) ((1/5 : ℝ)^n) = (1/5 : ℝ)^n :=
    fun n hn => tail (by norm_num) (by norm_num) (by norm_num; linarith) hn
  unfold layer
  cases v with
  | zero =>
    rw [t 1 le_rfl, pow_zero, min_eq_left (by linarith : 1-y ≤ 1)]
    ring
  | succ n => rw [t _ (by omega), t _ (by omega)]

def horizontal (seen hit : Bool) (t : ℝ) : ℝ :=
  ((if seen then 2 else 0) + (if hit then 2 else 0) + t)/6

def vertical (c b hit : Bool) (f g : ℝ) : ℝ :=
  ((if c then 4 else 0) + (if b then 4 else 0) + (if hit then 4 else 0) + f + g)/20

lemma horizontal_bounds (seen hit : Bool) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    0 ≤ horizontal seen hit t ∧ horizontal seen hit t ≤ 5/6 ∧
    (if seen && hit then 2/3 ≤ horizontal seen hit t else horizontal seen hit t ≤ 2/3) := by
  cases seen <;> cases hit <;> simp [horizontal] <;> constructor <;> first | linarith | constructor <;> linarith

lemma vertical_bounds (c b hit : Bool) {f g : ℝ}
    (hf : 0 ≤ f) (hF : f ≤ 1) (hg : 0 ≤ g) (hG : g ≤ 1) :
    0 ≤ vertical c b hit f g ∧ vertical c b hit f g ≤ 7/10 := by
  cases c <;> cases b <;> cases hit <;> simp [vertical] <;> constructor <;> linarith

lemma horizontal_affine (seen hit : Bool) (u : ℕ) :
    ∃ a b : ℝ, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      layer 3 (horizontal seen hit t) u = a + b*t := by
  let x := horizontal seen hit
  have bound : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      layer 3 (x t) u = (match u with
      | 0 => if seen && hit then 0 else 2/3 - x t
      | 1 => if seen && hit then 8/9 - x t else 2/9
      | n+2 => (1/3 : ℝ)^(n+2) - (1/3 : ℝ)^(n+2+1)) := by
    intro t ht hu
    have h := horizontal_bounds seen hit ht hu
    rw [ternary _ h.1 h.2.1]
    have tr := h.2.2
    change (if seen && hit then 2/3 ≤ x t else x t ≤ 2/3) at tr
    cases u with
    | zero =>
      by_cases p : (seen && hit) = true
      · simp only [p, if_true] at tr ⊢
        exact max_eq_left (by linarith)
      · simp only [p, Bool.false_eq_true, if_false] at tr ⊢
        exact max_eq_right (by linarith)
    | succ n =>
      cases n with
      | zero =>
        by_cases p : (seen && hit) = true
        · simp only [p, if_true] at tr ⊢
          rw [max_eq_right (by linarith : 0 ≤ x t - 2/3)]
          ring
        · simp only [p, Bool.false_eq_true, if_false] at tr ⊢
          rw [max_eq_left (by linarith : x t - 2/3 ≤ 0)]
          ring
      | succ m => rfl
  refine ⟨layer 3 (x 0) u, layer 3 (x 1) u - layer 3 (x 0) u, ?_⟩
  intro t ht hu
  change layer 3 (x t) u = _
  rw [bound t ht hu, bound 0 le_rfl zero_le_one, bound 1 zero_le_one le_rfl]
  cases u with
  | zero => simp only [x,horizontal]; split <;> ring
  | succ n =>
    cases n with
    | zero => simp only [x,horizontal]; split <;> ring
    | succ m => simp

lemma vertical_affine (c b hit : Bool) (v : ℕ) :
    ∃ a d : ℝ, ∀ f g : ℝ, 0 ≤ f → f ≤ 1 → 0 ≤ g → g ≤ 1 →
      layer 5 (vertical c b hit f g) v = a + d*(f+g) := by
  cases v with
  | zero =>
    refine ⟨4/5 - vertical c b hit 0 0, -(1/20), ?_⟩
    intro f g hf hF hg hG
    have h := vertical_bounds c b hit hf hF hg hG
    rw [quinary _ h.1 h.2]
    simp only [vertical]
    ring
  | succ n =>
    refine ⟨(1/5 : ℝ)^(n+1) - (1/5 : ℝ)^(n+1+1), 0, ?_⟩
    intro f g hf hF hg hG
    have h := vertical_bounds c b hit hf hF hg hG
    rw [quinary _ h.1 h.2]
    simp

variable {I J : Type*} [Fintype I] [Fintype J]

def ave (p t : I → ℝ) := ∑ i, p i * t i

lemma ave_bounds {p t : I → ℝ} (hp : ∑ i, p i = 1) (hn : ∀ i, 0 ≤ p i)
    (ht : ∀ i, 0 ≤ t i ∧ t i ≤ 1) : 0 ≤ ave p t ∧ ave p t ≤ 1 := by
  refine ⟨sum_nonneg (fun i _ => mul_nonneg (hn i) (ht i).1), ?_⟩
  exact (sum_le_sum (s := univ) fun i _ => mul_le_of_le_one_right (hn i) (ht i).2).trans hp.le

lemma combine {p : I → ℝ} (hp : ∑ i, p i = 1) (t : I → ℝ) (a b : ℝ) :
    a + b * ave p t = ∑ i, p i * (a + b * t i) := by
  unfold ave
  simp only [mul_add, sum_add_distrib]
  rw [← sum_mul, hp, one_mul, mul_sum]
  congr 1
  exact sum_congr rfl fun i _ => by ring

/-- With I = Fin 5 and J = Fin 4 × Fin 7 this gives the interpolation
for all 140 vertices and for every layer in a single cell. -/
theorem interpolate {p t : I → ℝ} {q f g : J → ℝ}
    (hp : ∑ i, p i = 1) (hn : ∀ i, 0 ≤ p i)
    (hq : ∑ j, q j = 1) (hm : ∀ j, 0 ≤ q j)
    (ht : ∀ i, 0 ≤ t i ∧ t i ≤ 1)
    (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1)
    (hg : ∀ j, 0 ≤ g j ∧ g j ≤ 1)
    (r h c b l : Bool) (u v : ℕ) :
    layer 3 (horizontal r h (ave p t)) u * layer 5 (vertical c b l (ave q f) (ave q g)) v =
      ∑ i, ∑ j, (p i * q j) *
        (layer 3 (horizontal r h (t i)) u * layer 5 (vertical c b l (f j) (g j)) v) := by
  obtain ⟨a,d,A⟩ := horizontal_affine r h u
  obtain ⟨a',d',B⟩ := vertical_affine c b l v
  have ht' := ave_bounds hp hn ht
  have hf' := ave_bounds hq hm hf
  have hg' := ave_bounds hq hm hg
  have he : ave q f + ave q g = ave q (fun j => f j + g j) := by
    simp [ave, mul_add, sum_add_distrib]
  rw [A _ ht'.1 ht'.2, B _ _ hf'.1 hf'.2 hg'.1 hg'.2, he, combine hp, combine hq, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [A _ (ht i).1 (ht i).2, B _ _ (hf j).1 (hf j).2 (hg j).1 (hg j).2]
  ring

end
end OddCoverClip
#print axioms OddCoverClip.interpolate
