import Mathlib.Analysis.Convex.Function
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
One-coordinate comparison for odd covering systems.

The finite sample space can be an individual fibre of a distorted measure. The
coordinates need no independence. In the nested comparison law, event i occurs
when the sampled prefix length is greater than i. Its cap is a (i+1).
-/
namespace OddCoverNested
open Finset
noncomputable section

/-- Moving a nonnegative step to the right increases its increment under a convex map. -/
theorem inc_mono {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {x y d : ℝ} (hxy : x ≤ y) (hd : 0 ≤ d) :
    f (x + d) - f x ≤ f (y + d) - f y := by
  rcases hd.eq_or_lt with h | h
  · simp [← h]
  have ht : 0 < y + d - x := by linarith
  let r := d / (y + d - x)
  let s := (y - x) / (y + d - x)
  have hr : 0 ≤ r := div_nonneg hd ht.le
  have hs : 0 ≤ s := div_nonneg (sub_nonneg.mpr hxy) ht.le
  have hsum : r + s = 1 := by unfold r s; field_simp; ring
  have h₁ := hf.2 (Set.mem_univ x) (Set.mem_univ (y + d)) hr hs hsum
  have h₂ := hf.2 (Set.mem_univ x) (Set.mem_univ (y + d)) hs hr (by linarith)
  simp only [smul_eq_mul] at h₁ h₂
  rw [show r*x + s*(y+d) = y by unfold r s; field_simp; ring] at h₁
  rw [show s*x + r*(y+d) = x+d by unfold r s; field_simp; ring] at h₂
  linarith [congrArg (fun t => t * f x) hsum, congrArg (fun t => t * f (y+d)) hsum]

/-- This also allows a fractional indicator in the closed unit interval. -/
theorem fractional_inc {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {x y d r : ℝ} (hxy : x ≤ y) (hd : 0 ≤ d) (hr : r ∈ Set.Icc (0:ℝ) 1) :
    f (x + d*r) ≤ f x + r * (f (y + d) - f y) := by
  have h := hf.2 (Set.mem_univ x) (Set.mem_univ (x+d))
    (sub_nonneg.mpr hr.2) hr.1 (by ring)
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    show (1-r)*x + r*(x+d) = x + d*r by ring] at h
  linarith [mul_le_mul_of_nonneg_left (inc_mono hf hxy hd) hr.1]

/-- A comparison in ordered increments. Each X i may depend on the same random
point. The upper bounds on means need no sorting for this inequality alone. -/
theorem ordered_increments {Ω : Type*} (S : Finset Ω) (p : Ω → ℝ)
    (hp : ∀ z ∈ S, 0 ≤ p z) (hm : ∑ z ∈ S, p z = 1)
    (f : ℝ → ℝ) (hf : ConvexOn ℝ Set.univ f) (hmono : Monotone f)
    (b : ℝ) (w a : ℕ → ℝ) (X : ℕ → Ω → ℝ) (n : ℕ)
    (hw : ∀ i < n, 0 ≤ w i)
    (hX : ∀ i < n, ∀ z ∈ S, X i z ∈ Set.Icc (0:ℝ) 1)
    (hcap : ∀ i < n, ∑ z ∈ S, p z * X i z ≤ a (i+1)) :
    ∑ z ∈ S, p z * f (b + ∑ i ∈ range n, w i * X i z)
      ≤ f b + ∑ i ∈ range n, a (i+1) *
        (f (b + ∑ j ∈ range (i+1), w j) - f (b + ∑ j ∈ range i, w j)) := by
  induction n with
  | zero => simp [← Finset.sum_mul, hm]
  | succ n ih =>
    have hi := ih (fun i hi => hw i (by omega)) (fun i hi => hX i (by omega))
      (fun i hi => hcap i (by omega))
    let y := b + ∑ i ∈ range n, w i
    let D := f (y + w n) - f y
    have hD : 0 ≤ D := sub_nonneg.mpr (hmono (le_add_of_nonneg_right (hw n (by omega))))
    let x := fun z => b + ∑ i ∈ range n, w i * X i z
    have hxy (z : Ω) (hz : z ∈ S) : x z ≤ y := by
      refine add_le_add le_rfl (sum_le_sum fun i hi => ?_)
      exact mul_le_of_le_one_right (hw i (by simp at hi; omega))
        (hX i (by simp at hi; omega) z hz).2
    have hc := mul_le_mul_of_nonneg_right (hcap n (by omega)) hD
    have hh : (∑ z ∈ S, p z * f (x z + w n * X n z)) ≤
        ∑ z ∈ S, (p z * f (x z) + p z * X n z * D) := by
      refine sum_le_sum fun z hz => ?_
      have h := mul_le_mul_of_nonneg_left
        (fractional_inc hf (hxy z hz) (hw n (by omega)) (hX n (by omega) z hz)) (hp z hz)
      rw [mul_add, ← mul_assoc] at h
      exact h
    rw [sum_add_distrib, ← sum_mul] at hh
    have ht := hh.trans (add_le_add hi hc)
    simpa only [sum_range_succ, ← add_assoc] using ht

/-- The distribution of the length of a nested prefix, including the terminal atom. -/
def prefixLaw (a g : ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑ i ∈ range n, (a i - a (i+1)) * g i) + a n * g n

lemma prefix_identity (a g : ℕ → ℝ) (n : ℕ) :
    prefixLaw a g n = a 0 * g 0 + ∑ i ∈ range n, a (i+1) * (g (i+1) - g i) := by
  induction n with
  | zero => simp [prefixLaw]
  | succ n ih =>
    unfold prefixLaw at *
    rw [sum_range_succ, sum_range_succ (fun i => a (i+1) * (g (i+1) - g i))]
    linarith

theorem prefix_probability (a : ℕ → ℝ) (n : ℕ)
    (h₀ : a 0 = 1) (hdec : Antitone a) (hn : 0 ≤ a n) :
    (∀ i < n, 0 ≤ a i - a (i+1)) ∧ 0 ≤ a n ∧ prefixLaw a (fun _ => 1) n = 1 := by
  exact ⟨fun i _ => sub_nonneg.mpr (hdec (Nat.le_succ i)), hn, by simp [prefix_identity, h₀]⟩

/-- Event i has probability exactly a (i+1) under the nested law. -/
lemma prefix_marginal (a : ℕ → ℝ) (n i : ℕ) (hi : i < n) :
    prefixLaw a (fun j => if i < j then 1 else 0) n = a (i+1) := by
  rw [prefix_identity, sum_eq_single_of_mem i (mem_range.mpr hi)]
  · simp
  · intro j _ hji
    rcases lt_or_gt_of_ne hji with h | h
    · simp [show ¬ i < j + 1 by omega, show ¬ i < j by omega]
    · simp [h, show i < j + 1 by omega]

/-- Under the nested events the weighted sum is the prefix sum at the sampled length. -/
lemma nested_sum (w : ℕ → ℝ) (n k : ℕ) (hk : k ≤ n) :
    (∑ i ∈ range n, if i < k then w i else 0) = ∑ i ∈ range k, w i := by
  have hi : (range n).filter (fun i => i < k) = range k := by
    ext i
    simp only [mem_filter, mem_range]
    omega
  rw [← sum_filter, hi]

/-- For decreasing caps the bound is the expectation under a probability law
attaining all the caps. The event with index i is the tail of lengths greater than i. -/
theorem nested_comparison {Ω : Type*} (S : Finset Ω) (p : Ω → ℝ)
    (hp : ∀ z ∈ S, 0 ≤ p z) (hm : ∑ z ∈ S, p z = 1)
    (f : ℝ → ℝ) (hf : ConvexOn ℝ Set.univ f) (hmono : Monotone f)
    (b : ℝ) (w a : ℕ → ℝ) (X : ℕ → Ω → ℝ) (n : ℕ)
    (hw : ∀ i < n, 0 ≤ w i)
    (hX : ∀ i < n, ∀ z ∈ S, X i z ∈ Set.Icc (0:ℝ) 1)
    (hcap : ∀ i < n, ∑ z ∈ S, p z * X i z ≤ a (i+1))
    (h₀ : a 0 = 1) (hdec : Antitone a) (hn : 0 ≤ a n) :
    ((∀ i < n, 0 ≤ a i - a (i+1)) ∧ 0 ≤ a n ∧ prefixLaw a (fun _ => 1) n = 1) ∧
    (∀ i < n, prefixLaw a (fun j => if i < j then 1 else 0) n = a (i+1)) ∧
    (∑ z ∈ S, p z * f (b + ∑ i ∈ range n, w i * X i z)
      ≤ prefixLaw a (fun k => f (b + ∑ i ∈ range k, w i)) n) := by
  refine ⟨prefix_probability a n h₀ hdec hn, prefix_marginal a n, ?_⟩
  rw [prefix_identity, h₀]
  simpa only [one_mul, range_zero, sum_empty, add_zero] using
    ordered_increments S p hp hm f hf hmono b w a X n hw hX hcap

/-- In particular this applies to every hinge, with arbitrary real threshold
and arbitrary weighted indicators. -/
theorem hinge_indicators {Ω : Type*} (S : Finset Ω) (p : Ω → ℝ)
    (hp : ∀ z ∈ S, 0 ≤ p z) (hm : ∑ z ∈ S, p z = 1)
    (b t : ℝ) (w a : ℕ → ℝ) (I : ℕ → Ω → Bool) (n : ℕ)
    (hw : ∀ i < n, 0 ≤ w i)
    (hcap : ∀ i < n, ∑ z ∈ S, (if I i z then p z else 0) ≤ a (i+1))
    (h₀ : a 0 = 1) :
    ∑ z ∈ S, p z * max ((b + ∑ i ∈ range n, (if I i z then w i else 0)) - t) 0
      ≤ prefixLaw a (fun k => max ((b + ∑ i ∈ range k, w i) - t) 0) n := by
  let X : ℕ → Ω → ℝ := fun i z => if I i z then 1 else 0
  have hX : ∀ i < n, ∀ z ∈ S, X i z ∈ Set.Icc (0:ℝ) 1 := by
    intro i _ z _
    unfold X
    split <;> simp
  have hcap' : ∀ i < n, ∑ z ∈ S, p z * X i z ≤ a (i+1) := by
    simpa [X, mul_ite] using hcap
  have hf : ConvexOn ℝ Set.univ (fun x : ℝ => max (x-t) 0) := by
    have hid : ConvexOn ℝ Set.univ (fun x : ℝ => x) := convexOn_id convex_univ
    simpa only [sub_eq_add_neg] using (hid.add_const (-t)).sup (convexOn_const 0 convex_univ)
  have hmono : Monotone (fun x : ℝ => max (x-t) 0) :=
    fun _ _ h => max_le_max (sub_le_sub h le_rfl) le_rfl
  rw [prefix_identity, h₀]
  simpa [X, mul_ite] using ordered_increments S p hp hm _ hf hmono b w a X n hw hX hcap'

end
end OddCoverNested

#print axioms OddCoverNested.ordered_increments
#print axioms OddCoverNested.nested_comparison
#print axioms OddCoverNested.hinge_indicators
