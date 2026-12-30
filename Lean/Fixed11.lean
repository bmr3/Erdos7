import Coupling7
import Mathlib.Tactic.Linarith
/-!
# Keeping the five primary positions fixed

All statements concern the exact real prices before integer rounding.
The four remaining groups have sizes u, v, v and (u+1)(v+1)-1.
Any of these can vanish. One placement vector represents its whole group.
-/
namespace OddCoverFixed
open Finset OddCoverCoupling
noncomputable section
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

lemma free {F : E → ℝ} (hF : ConvexOn ℝ Set.univ F)
    (b : E) (n : ℕ) (g : ℕ → E) (M : ℝ)
    (h : ∀ i < max 1 n, F (b + pick n g i) ≤ M) :
    F (b + total n g) ≤ M := by
  by_cases hn : 0 < n
  · exact (one_group hF b hn g).trans
      (avg_free hn fun i hi => h i (hi.trans_le (le_max_right _ _)))
  · have e := Nat.eq_zero_of_not_pos hn
    subst n
    simpa [pick, total] using h 0 (by decide)

/-- b contains the constant term, the four primary marks and the fixed singleton. -/
theorem residual {F : E → ℝ} (hF : ConvexOn ℝ Set.univ F)
    (b : E) (u v : ℕ) (R C T S : ℕ → E) (M : ℝ)
    (h : ∀ i < max 1 u, ∀ j < max 1 v, ∀ k < max 1 v,
       ∀ l < max 1 ((u+1)*(v+1)-1),
       F (b + pick u R i + pick v C j + pick v T k + pick ((u+1)*(v+1)-1) S l) ≤ M) :
    F (b + total u R + total v C + total v T + total ((u+1)*(v+1)-1) S) ≤ M := by
  have h₁ := translate hF (total ((u+1)*(v+1)-1) S)
  have h₂ := translate h₁ (total v T)
  have h₃ := translate h₂ (total v C)
  apply free h₃ b u R
  intro i hi
  apply free h₂ (b + pick u R i) v C
  intro j hj
  apply free h₁ (b + pick u R i + pick v C j) v T
  intro k hk
  exact free hF _ _ S M (h i hi j hj k hk)

variable {Ω : Type*} [DecidableEq Ω]
def put (x : Ω → ℝ) (s : Ω) (a : ℝ) := fun i => x i + if i = s then a else 0
def val (G : Finset Ω) (p : Ω → ℝ → ℝ) (x : Ω → ℝ) := ∑ i ∈ G, p i (x i)

theorem add_site (G : Finset Ω) (p : Ω → ℝ → ℝ) (x : Ω → ℝ)
    {s : Ω} (hs : s ∈ G) (a : ℝ) :
    val G p (put x s a) = val G p x + (p s (x s + a) - p s (x s)) := by
  have h : (∑ i ∈ G, if i = s then p i (x i + a) - p i (x i) else 0) =
      p s (x s + a) - p s (x s) := by simp [hs]
  unfold val
  rw [← h, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i = s <;> simp [put,hi]

/-- The same-site case is bounded separately. Only a single maximum
over the site of the residual singleton group is needed. -/
theorem two_sites (G : Finset Ω) (p : Ω → ℝ → ℝ) (x : Ω → ℝ)
    {s t : Ω} (hs : s ∈ G) (ht : t ∈ G) (d m : ℝ)
    (hm : ∀ i ∈ G, p i (x i + d) - p i (x i) ≤ m) :
    val G p (put (put x s 1) t d) ≤ val G p x +
      max (p s (x s + (1+d)) - p s (x s)) (p s (x s + 1) - p s (x s) + m) := by
  by_cases h : t = s
  · subst t
    have eq : put (put x s 1) s d = put x s (1+d) := by
      funext i
      by_cases hi : i = s <;> simp [put,hi,add_assoc]
    rw [eq, add_site G p x hs]
    exact add_le_add le_rfl (le_max_left _ _)
  · rw [add_site G p _ ht, add_site G p x hs, add_assoc]
    refine add_le_add le_rfl (le_trans ?_ (le_max_right _ _))
    exact add_le_add le_rfl (by simpa [put,h] using hm t ht)

theorem price_convex (G : Finset Ω) (p : Ω → ℝ → ℝ)
    (hp : ∀ i ∈ G, ConvexOn ℝ Set.univ (p i)) :
    ConvexOn ℝ Set.univ (val G p) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  simp only [val, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun i hi =>
    (hp i hi).2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

/-- An actual fixed site controls the sum, so the site maximum may be
taken *after* summing the layers. Both estimates concern the same cost. -/
theorem combined {ι : Type*} (A : Finset ι) (G : Finset Ω) {s : Ω} (hs : s ∈ G)
    (cost : ι → ℝ) (bound : ι → Ω → ℝ) (coarse : ℝ)
    (h : ∀ z ∈ A, cost z ≤ bound z s)
    (hc : ∑ z ∈ A, cost z ≤ coarse) :
    ∑ z ∈ A, cost z ≤ min coarse (G.sup' ⟨s,hs⟩ fun i => ∑ z ∈ A, bound z i) :=
  le_min hc ((sum_le_sum h).trans (le_sup' (fun i => ∑ z ∈ A, bound z i) hs))
end
end OddCoverFixed
#print axioms OddCoverFixed.residual
#print axioms OddCoverFixed.two_sites
#print axioms OddCoverFixed.price_convex
#print axioms OddCoverFixed.combined
