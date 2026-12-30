import Margin13

/-!
# Margins under row deletion

The direct cost and discounted later costs are monotone in the label
weights. The cap and the two marks stay fixed throughout each comparison.
Delete a row by first lowering its weight to zero, then removing it by
the exact invariance theorem, which also handles changes in axis height.
-/

namespace OddCoverMargin
open OddCoverLive OddCoverMixed OddCoverTriple Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 4500
variable {n m : ℕ}

theorem accept_mono13 {ι : Type*} (q : Axis ι) (j : ℕ)
    {v w : ι → ℝ} (h : ∀ i, v i ≤ w i) :
    ∀ i, q.accept j v i ≤ q.accept j w i := by
  intro i
  unfold Axis.accept
  split
  · exact h i
  · exact le_rfl

theorem charge_mono13 {ι : Type*} (S : Finset ι) (qs : List (Axis ι))
    {v w : ι → ℝ} (h : ∀ i, v i ≤ w i) :
    charge S qs v ≤ charge S qs w := by
  induction qs generalizing v w with
  | nil => exact le_rfl
  | cons q qs ih =>
    rw [charge,charge]
    apply add_le_add
    · unfold Axis.loss Axis.budget
      refine max_le_max (add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (add_le_add le_rfl ?_) q.hc)) le_rfl
      refine sum_le_sum fun i _ => ?_
      exact div_le_div_of_nonneg_right (h i) (pow_nonneg q.pposR.le _)
    · refine sum_le_sum fun j hj => ?_
      exact mul_le_mul_of_nonneg_left (ih (accept_mono13 q j h)) (q.law_nonneg q.total j hj)

theorem explicit7_mono (d : Table n) {v w : Fin n → ℝ}
    (h : ∀ i, v i ≤ w i) (k : ℝ) (hk : k ≤ 3)
    {x y : ℝ} (hx : x ≤ 4) (hy : y ≤ 4) :
    explicit7 d v k hk x y ≤ explicit7 d w k hk x y := by
  rw [expandK,expandK]
  apply add_le_add
  · unfold startK
    apply div_le_div_of_nonneg_right _ (by linarith : 0 ≤ 6-k)
    refine sum_le_sum fun e _ => mul_le_mul_of_nonneg_left ?_ (by unfold geom7; positivity)
    unfold completed7
    refine max_le_max (sub_le_sub (max_le_max ?_ le_rfl) le_rfl) le_rfl
    unfold count7
    apply sum_le_sum
    intro i _
    split
    · exact h i
    · exact le_rfl
  · refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
      (charge_mono13 _ _ (accept_mono13 _ _ h)) ?_
    apply mul_nonneg _ ((axisK d k hk).law_nonneg (axisK d k hk).total j hj)
    split
    · exact (gamma7_bounds hk hx hy).1
    · exact zero_le_one

/-- Subtables with all their targets retained never have larger prices. -/
theorem localPrice_mono (d t : Table n) (f : Fin m → Fin n) (hf : Function.Injective f)
    (z : Point) (i : Fin 3) {x y : ℝ} (hx : x ≤ 4) (hy : y ≤ 4) :
    localPrice (d ∘ f) (t ∘ f) i x y z ≤ localPrice d t i x y z := by
  let w := weights d t z.1 z.2
  let v : Fin n → ℝ := fun j => if j ∈ Set.range f then w j else 0
  have hv : ∀ j, j ∉ Set.range f → v j = 0 := fun j hj => if_neg hj
  have hl : ∀ j, v j ≤ w j := by
    intro j
    dsimp only [v]
    split
    · exact le_rfl
    · exact weights_nn d t _ _ _
  have hsub : v ∘ f = weights (d ∘ f) (t ∘ f) z.1 z.2 := by
    funext j
    change v (f j) = _
    rw [show v (f j) = w (f j) from if_pos ⟨j,rfl⟩]
    rfl
  unfold localPrice
  rw [← hsub, ← explicit7_restrict d v f hf hv]
  exact explicit7_mono d hl _ _ hx hy

/-- Passing to a subtable can only improve a fixed local margin. -/
theorem margin_mono (d t : Table n) (f : Fin m → Fin n) (hf : Function.Injective f)
    (z : Point) (c : Choice) :
    margin d t z c ≤ margin (d ∘ f) (t ∘ f) z c := by
  unfold margin
  by_cases h : free d t z.1 z.2
  · have sub : free (d ∘ f) (t ∘ f) z.1 z.2 := fun j hj => h (f j) hj
    rw [if_pos h,if_pos sub]
    apply min_le_min le_rfl
    apply max_le_max le_rfl
    apply sub_le_sub le_rfl
    refine localPrice_mono d t f hf z c.1 ?_ ?_
    · exact_mod_cast (show c.2.1.val ≤ 4 by omega)
    · exact_mod_cast (show c.2.2.val ≤ 4 by omega)
  · rw [if_neg h]
    split
    · exact le_min zero_le_one (le_max_left _ _)
    · exact le_rfl
end
end OddCoverMargin
#print axioms OddCoverMargin.explicit7_mono
#print axioms OddCoverMargin.localPrice_mono
#print axioms OddCoverMargin.margin_mono
