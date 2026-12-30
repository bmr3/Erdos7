import Mathlib.Algebra.BigOperators.Fin
import Nonzero16

/-! Compute the sum of all integer slopes once per knob. Replace the
function-subtype enumeration by injective light pairs before reducing.
The endpoint terms and all residual coefficients are included. -/
namespace OddCoverInteger
open Finset OddCoverShape OddCoverSlots OddCoverCoarse
open scoped Classical
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 3200000

def lightWeight17 (k : Fin 3) (m : ℕ) :=
  ∑ i : Fin 16, (rounded (lightBook m false i) k false + rounded (lightBook m true i) k true)

def residualWeight17 (k : Fin 3) (t : Residual) :=
  ∑ i : Fin 16, (rounded (bookEntry (.inr t) false i) k false +
    rounded (bookEntry (.inr t) true i) k true)

def slope17 (k : Fin 3) :=
  firstRate false k + firstRate true k +
    ((∑ p ∈ lightPairs, lightWeight17 k (pairMask p)) + ∑ t, residualWeight17 k t)

theorem slope17_expand (k : Fin 3) :
    slope17 k = firstRate false k + firstRate true k + ∑ r : Profile15,
      ∑ i : Fin 16, (rates16 r k false i + rates16 r k true i) := by
  rw [slope17,Fintype.sum_sum_type]
  have he : (∑ v : ↥lightTags, lightWeight17 k (tagMask v.val)) =
      ∑ p ∈ lightPairs, lightWeight17 k (pairMask p) := by
    rw [sum_coe_sort lightTags (fun v => lightWeight17 k (tagMask v)),lightTags,
      sum_image lightPairs_inj]
    simp only [tagMask_eq]
  rw [← he]
  rfl

theorem massTable_eq17 (I : Finset (Fin 3)) :
    massTable rates16 I = ∑ k ∈ I, slope17 k := by
  simp only [massTable,firstMass,Rates.bound,slope17_expand,sum_add_distrib]
  rw [sum_comm (s := (univ : Finset Profile15)) (t := I),
      sum_comm (s := (univ : Finset Profile15)) (t := I)]

theorem slope17_first : slope17 0 = 1280246925 := by decide +kernel
theorem slope17_middle : slope17 1 = 1377820778 := by decide +kernel
theorem slope17_last : slope17 2 = 1541158670 := by decide +kernel

theorem massTable_center17 : massTable rates16 {1} = 1377820778 := by
  rw [massTable_eq17,sum_singleton,slope17_middle]

theorem massTable_all17 : massTable rates16 univ = 4199226373 := by
  rw [massTable_eq17,Fin.sum_univ_three,slope17_first,slope17_middle,slope17_last]

theorem tail_center17 (n : ℕ) (hn : n = 16 ∨ n = 17) :
    tailBill n 12 9 (massTable rates16 {1}) =
      if n = 16 then 374949 else 378247 := by
  rw [massTable_center17]
  rcases hn with rfl|rfl <;> decide +kernel

theorem tail_all17 (n : ℕ) (hn : n = 16 ∨ n = 17) :
    tailBill n 12 9 (massTable rates16 univ) =
      if n = 16 then 1142742 else 1152794 := by
  rw [massTable_all17]
  rcases hn with rfl|rfl <;> decide +kernel

theorem frame_center17 (F : Frame) :
    tailBill F.active.card 12 9 (massTable rates16 {1}) =
      if F.b = 0 then 378247 else 374949 := by
  rw [Frame.active,form_size _ _ _ F.form,massTable_center17]
  split <;> decide +kernel

theorem frame_all17 (F : Frame) :
    tailBill F.active.card 12 9 (massTable rates16 univ) =
      if F.b = 0 then 1152794 else 1142742 := by
  rw [Frame.active,form_size _ _ _ F.form,massTable_all17]
  split <;> decide +kernel

end
end OddCoverInteger
#print axioms OddCoverInteger.frame_center17
#print axioms OddCoverInteger.frame_all17
#print axioms OddCoverInteger.slope17_first
#print axioms OddCoverInteger.slope17_middle
#print axioms OddCoverInteger.slope17_last
#print axioms OddCoverInteger.tail_center17
#print axioms OddCoverInteger.tail_all17
#print axioms OddCoverInteger.massTable_center17
#print axioms OddCoverInteger.massTable_all17
