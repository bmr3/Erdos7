import LightTags15
import Expand15

/-! An exact basis for all continuation prices. It has 27 normalized
cofactors and 12 residual hinges. No upper rounding is used. -/
namespace OddCoverSlots
open Finset OddCoverLive OddCoverAnalytic OddCoverGroups OddCoverShape OddCoverMixed
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6500

abbrev Profile15 := ↥lightTags ⊕ Residual

theorem profiles_card : Fintype.card Profile15 = 39 := by
  simp [Profile15,Residual,lightTags_card]

lemma last_in (v : Tail7) (h : ¬heavy (tailDigits v) (v 0)) : lastTag v ∈ lightTags := by
  have hd : ¬dormant (tailDigits v) := fun hd => h (Or.inl hd)
  have hs : v 0 + ((normDigits (tailDigits v)).map Digit.e).sum ≤ 2 :=
    Nat.le_of_not_lt (fun hh => h (Or.inr hh))
  exact lastTag_light v hd hs

def unitPrice (r : Profile15) (W : Rule) (z : Grid) : Tariff :=
  match r with
  | .inl u => tailAfter u.val W z
  | .inr t => remPrice t W z

lemma unit_pos (r : Profile15) (W : Rule) (z : Grid) : Positive (unitPrice r W z) := by
  cases r with
  | inl u => exact tailAfter_pos u.val W z
  | inr t => exact Positive.smul (share_nn W z t.1) (Positive.eval (t.2.val+1))

def weight15 (v : Tail7) (r : Profile15) :=
  match r with
  | .inl u => if heavy (tailDigits v) (v 0) then 0
      else if lastTag v = u.val then lastWeight v else 0
  | .inr t => if heavy (tailDigits v) (v 0) then remWeight v t else 0

lemma weight_nn (v : Tail7) (r : Profile15) : 0 ≤ weight15 v r := by
  cases r with
  | inl u => simp only [weight15]; split_ifs <;> first | exact le_rfl | exact lastWeight_nn v
  | inr t => simp only [weight15]; split <;> first | exact le_rfl | exact part_atom_nn _ _ _

theorem basis15 (v : Tail7) (W : Rule) (z : Grid) (f : ℕ → ℝ) :
    tailAfter v W z f = ∑ r : Profile15, weight15 v r * unitPrice r W z f := by
  rw [Fintype.sum_sum_type]
  by_cases h : heavy (tailDigits v) (v 0)
  · simp only [weight15,if_pos h,zero_mul,sum_const_zero,zero_add]
    exact heavy_expand v W z f h
  · simp only [weight15,if_neg h,zero_mul,sum_const_zero,add_zero]
    let t : ↥lightTags := ⟨lastTag v,last_in v h⟩
    rw [sum_eq_single_of_mem t (mem_univ _)]
    · rw [if_pos (show lastTag v = t.val from rfl)]
      exact tailAfter_last v W z f
    · intro u _ hu
      have he : lastTag v ≠ u.val := fun he => hu (Subtype.ext he.symm)
      rw [if_neg he,zero_mul]

end
end OddCoverSlots
#print axioms OddCoverSlots.profiles_card
#print axioms OddCoverSlots.basis15
