import Increment19

/-! An additional comparison for the column factors. A strictly larger
factor (at most 16) absorbs the possible one-unit loss under translation.
At full mass the original sum is integral. -/
namespace OddCoverRows19
set_option maxHeartbeats 1500000

lemma equal_mass (a A B C D X Y Z W α β : ℕ) (ha : 35 ≤ a) (hα : α ≤ 16)
    (hβ : α < β) (hx : X ≤ Z) (hy : Y ≤ W) (hz : Z = 0 ∨ 80 ≤ Z) :
    α * delta a A B X Y ≤ β * delta a C D Z W := by
  rcases hz with hz|hz
  · have h : X = 0 := by omega
    rw [h,hz,delta_zero,delta_zero]
    exact Nat.mul_le_mul hβ.le hy
  have hu := (delta_bounds a A B X Y).1
  have hl := (delta_bounds a C D Z W).2
  have hx' := Nat.mul_le_mul_right a hx
  have hz' := Nat.mul_le_mul_left Z ha
  have he : delta a A B X Y ≤ delta a C D Z W + 1 := by omega
  have hi : α ≤ delta a C D Z W := by omega
  refine (Nat.mul_le_mul_left α he).trans (le_trans ?_
    (Nat.mul_le_mul_right _ (show α+1 ≤ β from hβ)))
  rw [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul]
  exact Nat.add_le_add_left hi _

lemma full_mass (A B X Y : ℕ) : delta 154 A B X Y = X + Y := by
  unfold delta value
  omega

theorem parallel_rise {f : Coefs} (g : Coefs) (hf : ∀ i, f i = 0 ∨ 80 ≤ f i)
    {a n m α β : ℕ} (ha : 35 ≤ a) (hα : α ≤ 16) (hβ : α ≤ β)
    (hs : a = 154 ∨ α < β) (hn : n ≤ m) (t : ℕ) :
    α * bill f g a (n+t) - α * bill f g a n ≤ β * bill f g a (m+t) - β * bill f g a m := by
  rw [← Nat.mul_sub,← Nat.mul_sub,bill_rise,bill_rise]
  rcases hs with rfl|h
  · rw [full_mass,full_mass]
    exact Nat.mul_le_mul hβ (Nat.add_le_add (rise_le f hn t) (rise_le g hn t))
  · exact equal_mass _ _ _ _ _ _ _ _ _ _ _ ha hα h
      (rise_le f hn t) (rise_le g hn t) (rise_gap hf _ _)

end OddCoverRows19
#print axioms OddCoverRows19.parallel_rise
