import PriceData21
import Positive19

/-! Identify the 39 coefficient lanes with light and residual profiles. -/
namespace OddCoverBatch21
open Finset OddCoverSlots OddCoverShape OddCoverInteger OddCoverRows18 OddCoverRows19
noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000
set_option Elab.async false
attribute [local irreducible] coeff price

def tag : Profile15 → ℕ
  | .inl v => lightIndex (tagMask v.val)
  | .inr t => 27 + 6*t.1.toNat + t.2.val

private theorem light_lt : ∀ a b : Fin 7, 0 < b → a ≤ b →
    lightIndex (pairMask (a,b)) < 39 := by decide +kernel

lemma tag_lt (r : Profile15) : tag r < 39 := by
  cases r with
  | inl v =>
    obtain ⟨⟨a,b⟩,hp,he⟩ := mem_image.mp v.property
    simp only [tag,← he,tagMask_eq]
    exact light_lt a b (mem_filter.mp hp).2.2 (mem_filter.mp hp).2.1
  | inr t =>
    obtain ⟨s,i⟩ := t
    cases s <;> simp [tag] <;> omega

private theorem light_check : ∀ a b : Fin 7, 0 < b → a ≤ b →
    ∀ (s : Bool) (i : Fin 16), slot (coeff s i) (lightIndex (pairMask (a,b))) =
      rounded (lightBook (pairMask (a,b)) s i) 1 s := by decide +kernel

private theorem rest_check : ∀ (d : Bool) (j : Fin 6) (s : Bool) (i : Fin 16),
    slot (coeff s i) (27 + 6*d.toNat + j.val) =
    rounded (if d = s ∧ i.val = j.val then residualBook (d,j) else (0,0)) 1 s := by
  decide +kernel

theorem coeff_eq (r : Profile15) (s : Bool) (i : Fin 16) :
    slot (coeff s i) (tag r) = rates16 r 1 s i := by
  cases r with
  | inl v =>
    obtain ⟨⟨a,b⟩,hp,he⟩ := mem_image.mp v.property
    simp only [tag,rates16,bookEntry,← he,tagMask_eq]
    exact light_check a b (mem_filter.mp hp).2.2 (mem_filter.mp hp).2.1 s i
  | inr t => exact rest_check t.1 t.2 s i

def rowAmount (s : Bool) (j n : ℕ) :=
  ((List.finRange 16).map fun i => slot (coeff s i) j * (n-(i.val+1))).sum

lemma row_eq (r : Profile15) (s : Bool) (n : ℕ) :
    rowAmount s (tag r) n = amount (part19 r s) n := by
  have h : (List.finRange 16).toFinset = (univ : Finset (Fin 16)) :=
    eq_univ_of_forall fun i => List.mem_toFinset.mpr (List.mem_finRange i)
  unfold rowAmount
  rw [← List.sum_toFinset _ (List.nodup_finRange 16),h]
  simp only [amount,part19,coeff_eq]

end
end OddCoverBatch21
#print axioms OddCoverBatch21.coeff_eq
