import Nested7

/-! A dual bound for many convex functions of the incidences of a configuration.
Each label has exactly one placement shared between all layers. A valid upper
bound is obtained by moving the increments of a convex function to the right.
Each layer may use any convex combination of orderings, with ties allowed.
The verification of the resulting fees separates over labels, regardless of
the size of the product of their placement spaces. -/
namespace OddCoverDual
open Finset OddCoverNested
open scoped Classical
noncomputable section
variable {ι Γ Δ : Type*}

def fee (s : Finset ι) (r : ι → ℕ) (f : ℝ → ℝ) (a : ℝ) (w : ι → ℝ) (i : ι) :=
  let x := a + ∑ j ∈ s.filter (fun j => j ≠ i ∧ r j ≤ r i), w j
  f (x + w i) - f x

theorem one_order (s : Finset ι) (r : ι → ℕ) {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (a : ℝ) (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (I : ι → Prop) :
    f (a + ∑ i ∈ s, if I i then w i else 0) - f a ≤
    ∑ i ∈ s, if I i then fee s r f a w i else 0 := by
  suffices ∀ t ⊆ s,
      f (a + ∑ i ∈ t, if I i then w i else 0) - f a ≤
      ∑ i ∈ t, if I i then fee s r f a w i else 0 from this s (Subset.refl _)
  intro t
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    intro ht
    rcases t.eq_empty_or_nonempty with rfl|hne
    · simp
    obtain ⟨i, hi, hmax⟩ := exists_max_image t r hne
    have hu : t.erase i ⊆ s := (erase_subset i t).trans ht
    have hstep := ih _ (erase_ssubset hi) hu
    rw [← sum_erase_add t _ hi, ← sum_erase_add t (fun j => if I j then fee s r f a w j else 0) hi]
    by_cases h : I i
    · simp only [if_pos h]
      have hu' : t.erase i ⊆ s.filter (fun j => j ≠ i ∧ r j ≤ r i) := by
        intro j hj
        obtain ⟨hj1,hj2⟩ := mem_erase.mp hj
        exact mem_filter.mpr ⟨ht hj2,hj1,hmax j hj2⟩
      have hle : (∑ j ∈ t.erase i, if I j then w j else 0) ≤
          ∑ j ∈ s.filter (fun j => j ≠ i ∧ r j ≤ r i), w j := by
        apply le_trans (b := ∑ j ∈ t.erase i, w j)
        · exact sum_le_sum fun j hj => by split <;> first | exact le_rfl | exact hw j (hu hj)
        · exact sum_le_sum_of_subset_of_nonneg hu' fun j hj _ => hw j (mem_filter.mp hj).1
      have aux := inc_mono hf (add_le_add_right hle a) (hw i (ht hi))
      rw [← add_assoc]
      unfold fee at hstep ⊢
      dsimp only
      linarith only [aux, hstep]
    · simpa only [if_neg h, add_zero] using hstep

def mixedFee (s : Finset ι) (t : Finset Δ) (p : Δ → ℝ) (r : Δ → ι → ℕ)
    (f : ℝ → ℝ) (a : ℝ) (w : ι → ℝ) (i : ι) :=
  ∑ k ∈ t, p k * fee s (r k) f a w i

theorem many_orders (s : Finset ι) (t : Finset Δ) (p : Δ → ℝ) (r : Δ → ι → ℕ)
    (hp : ∀ k ∈ t, 0 ≤ p k) (hs : ∑ k ∈ t, p k = 1)
    {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (a : ℝ) (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (I : ι → Prop) :
    f (a + ∑ i ∈ s, if I i then w i else 0) - f a ≤
    ∑ i ∈ s, if I i then mixedFee s t p r f a w i else 0 := by
  have h := sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
    (one_order s (r k) hf a w hw I) (hp k hk)
  rw [← sum_mul, hs, one_mul] at h
  refine h.trans ?_
  simp only [mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : I i <;> simp [hi, mixedFee]

/-- An explicit certificate gives one cap per label. The set of placements may
depend on the label. No independence assumption is needed among the choices. -/
theorem upper {α : ι → Type*} (s : Finset ι) (Z : Finset Γ)
    (t : Γ → Finset Δ) (p : Γ → Δ → ℝ) (r : Γ → Δ → ι → ℕ)
    (hp : ∀ z ∈ Z, ∀ k ∈ t z, 0 ≤ p z k) (hs : ∀ z ∈ Z, ∑ k ∈ t z, p z k = 1)
    (f : Γ → ℝ → ℝ) (hf : ∀ z ∈ Z, ConvexOn ℝ Set.univ (f z))
    (m a : Γ → ℝ) (hm : ∀ z ∈ Z, 0 ≤ m z)
    (w : Γ → ι → ℝ) (hw : ∀ z ∈ Z, ∀ i ∈ s, 0 ≤ w z i)
    (I : (i : ι) → α i → Γ → Prop) (cap : ι → ℝ)
    (hcap : ∀ i ∈ s, ∀ b : α i, (∑ z ∈ Z, if I i b z then m z *
      mixedFee s (t z) (p z) (r z) (f z) (a z) (w z) i else 0) ≤ cap i)
    (choice : (i : ι) → α i) :
    (∑ z ∈ Z, m z * f z (a z + ∑ i ∈ s, if I i (choice i) z then w z i else 0)) ≤
      (∑ z ∈ Z, m z * f z (a z)) + ∑ i ∈ s, cap i := by
  rw [← sub_le_iff_le_add', ← sum_sub_distrib]
  have h := sum_le_sum fun z hz => mul_le_mul_of_nonneg_left
    (many_orders s (t z) (p z) (r z) (hp z hz) (hs z hz) (hf z hz)
      (a z) (w z) (hw z hz) (fun i => I i (choice i) z)) (hm z hz)
  simp only [mul_sub, mul_sum, mul_ite, mul_zero] at h
  refine h.trans ?_
  rw [sum_comm]
  exact sum_le_sum fun i hi => hcap i hi (choice i)

end
end OddCoverDual
#print axioms OddCoverDual.upper
