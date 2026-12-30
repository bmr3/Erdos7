import Nonzero16

/-! Positive coefficients at the central knob are separated from zero.
We enumerate the two finite books via pairs of indices. The bounds for
the two Boolean components are attained on the same light profile. -/
namespace OddCoverInteger
open Finset OddCoverSlots OddCoverShape
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 18000
set_option Elab.async false

def coeffFloor19 (s : Bool) : ℕ := if s then 25062 else 8070

private theorem light_gap19 : ∀ a b : Fin 7, 0 < b → a ≤ b →
    ∀ (s : Bool) (i : Fin 16),
      let m := rounded (lightBook (pairMask (a,b)) s i) 1 s
      m = 0 ∨ coeffFloor19 s ≤ m := by decide +kernel

private theorem residual_gap19 : ∀ (s : Bool) (i : Fin 6),
    coeffFloor19 s ≤ rounded (residualBook (s,i)) 1 s := by decide +kernel

theorem coeff_gap19 (r : Profile15) (s : Bool) (i : Fin 16) :
    rates16 r 1 s i = 0 ∨ coeffFloor19 s ≤ rates16 r 1 s i := by
  cases r with
  | inl v =>
    obtain ⟨⟨a,b⟩,hp,he⟩ := mem_image.mp v.property
    simp only [rates16,bookEntry,← he,tagMask_eq]
    exact light_gap19 a b (mem_filter.mp hp).2.2 (mem_filter.mp hp).2.1 s i
  | inr t =>
    simp only [rates16,bookEntry]
    split
    · next h =>
      obtain ⟨a,j⟩ := t
      change a = s ∧ _ at h
      obtain ⟨rfl,_⟩ := h
      exact Or.inr (residual_gap19 _ j)
    · left
      cases s <;> decide +kernel

theorem coeff19 (r : Profile15) (a : Bool) (i : Fin 16) :
    rates16 r 1 a i = 0 ∨ 80 ≤ rates16 r 1 a i := by
  have h : 80 ≤ coeffFloor19 a := by cases a <;> decide
  exact (coeff_gap19 r a i).imp_right h.trans

theorem coeff_attained19 : ∃ r : Profile15, ∀ a, rates16 r 1 a 2 = coeffFloor19 a := by
  have hm : ((6,6) : Fin 7 × Fin 7) ∈ lightPairs :=
    mem_filter.mpr ⟨mem_univ _,by decide⟩
  refine ⟨.inl ⟨lightVec (6,6),mem_image.mpr ⟨_,hm,rfl⟩⟩,?_⟩
  simp only [rates16,bookEntry,tagMask_eq]
  decide +kernel

end
end OddCoverInteger
#print axioms OddCoverInteger.coeff19
#print axioms OddCoverInteger.coeff_attained19
