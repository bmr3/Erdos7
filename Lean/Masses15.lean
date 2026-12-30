import Basis15
import Fiber15
/-! The coefficients needed by the spatial test are universal constants.
Use a geometric sum on the light part and a finite sum on the remainder. -/
namespace OddCoverSlots
open Finset OddCoverLive OddCoverAnalytic OddCoverGroups OddCoverShape OddCoverMixed OddCoverMargin
open scoped Classical
noncomputable section
set_option maxHeartbeats 350000
set_option maxRecDepth 6500

def tailBox : Finset Tail7 :=
  Fintype.piFinset fun j : Fin 7 => range (compact14 ⟨j.val+2,by omega⟩ + 1)

lemma tail_mem (i : Fin (count compact14)) : tail7 (depths compact14) i ∈ tailBox := by
  simp only [tailBox,Fintype.mem_piFinset,mem_range, Nat.lt_succ_iff]
  intro j
  exact bounded compact14 i ⟨j.val+2,by omega⟩

def profileMass (r : Profile15) :=
  match r with
  | .inl u => lastMass u.val
  | .inr t => ∑ v ∈ tailBox, weight15 v (.inr t)

lemma profile_bound (S : Finset Tail7) (h : S ⊆ tailBox) (r : Profile15) :
    ∑ v ∈ S, weight15 v r ≤ profileMass r := by
  cases r with
  | inl u =>
    have hle (v : Tail7) : weight15 v (.inl u) ≤
        if lastTag v = u.val then lastWeight v else 0 := by
      simp only [weight15]
      split_ifs <;> first | exact le_rfl | exact lastWeight_nn _
    refine (sum_le_sum (s:=S) (fun v _ => hle v)).trans ?_
    rw [← sum_filter]
    exact lastWeight_sum _ u.val (fun _ hv => (mem_filter.mp hv).2)
  | inr t =>
    exact sum_le_sum_of_subset_of_nonneg h (fun v _ _ => weight_nn v _)

lemma profile_nn (r : Profile15) : 0 ≤ profileMass r := by
  have he := profile_bound ∅ (empty_subset _) r
  rw [sum_empty] at he
  exact he

abbrev Data15 := depths compact14
abbrev Label15 := Fin (count compact14)

lemma reps_bound {K : Finset Label15} (hk : Reps Data15 K) (r : Profile15) :
    ∑ i ∈ K, weight15 (tail7 Data15 i) r ≤ profileMass r := by
  have h := profile_bound (K.image (tail7 Data15)) (by
    intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact tail_mem i) r
  rw [sum_image (show Set.InjOn (tail7 Data15) K from fun i hi l hl => hk.separates i hi l hl)] at h
  exact h

def portion (i : Label15) (r : Profile15) :=
  weight15 (tail7 Data15 i) r / profileMass r

def price15 (W : Rule) (r : Profile15) (z : Grid) (f : ℕ → ℝ) :=
  profileMass r * unitPrice r W z f

lemma price_pos (W : Rule) (r : Profile15) (z : Grid) : Positive (price15 W r z) :=
  Positive.smul (profile_nn r) (unit_pos r W z)

lemma portion_nn (i : Label15) (r : Profile15) : 0 ≤ portion i r :=
  div_nonneg (weight_nn _ _) (profile_nn _)

lemma portion_sum {K : Finset Label15} (hk : Reps Data15 K) (r : Profile15) :
    ∑ i ∈ K, portion i r ≤ 1 := by
  unfold portion
  rw [← sum_div]
  rcases (profile_nn r).eq_or_lt with h|h
  · simp [← h]
  exact (div_le_one h).mpr (reps_bound hk r)

theorem compact_basis (i : Label15) (W : Rule) (z : Grid) (f : ℕ → ℝ) :
    compactAfter Data15 W i z f = ∑ r, portion i r * price15 W r z f := by
  rw [compactAfter_eq_tail,basis15]
  refine sum_congr rfl fun r _ => ?_
  unfold portion price15
  rw [← mul_assoc]
  by_cases h : profileMass r = 0
  · have hl := profile_bound {tail7 Data15 i} (singleton_subset_iff.mpr (tail_mem i)) r
    rw [sum_singleton,h] at hl
    simp only [le_antisymm hl (weight_nn _ _),zero_div,zero_mul]
  · rw [div_mul_cancel₀ _ h]

end
end OddCoverSlots
#print axioms OddCoverSlots.compact_basis
#print axioms OddCoverSlots.portion_sum
