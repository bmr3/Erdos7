import Separation19
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Ring

/-! Positive-part sums. Their forward increments increase with the
starting point. Any nonzero increment inherits the minimum positive
coefficient, even if the interval crosses several breakpoints. -/
namespace OddCoverRows19
open Finset
set_option maxHeartbeats 1500000

abbrev Coefs := Fin 16 → ℕ

def amount (f : Coefs) (n : ℕ) := ∑ i, f i * (n - (i.val+1))
def rise (f : Coefs) (n t : ℕ) :=
  ∑ i, f i * ((n+t - (i.val+1)) - (n - (i.val+1)))

lemma rise_add (f : Coefs) (n t : ℕ) :
    amount f (n+t) = amount f n + rise f n t := by
  rw [amount,amount,rise,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← Nat.mul_add, Nat.add_sub_of_le (by omega)]

lemma rise_le (f : Coefs) {n m : ℕ} (h : n ≤ m) (t : ℕ) :
    rise f n t ≤ rise f m t :=
  sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (by omega)

lemma rise_gap {f : Coefs} {k : ℕ} (hf : ∀ i, f i = 0 ∨ k ≤ f i) (n t : ℕ) :
    rise f n t = 0 ∨ k ≤ rise f n t := by
  let g (i : Fin 16) := f i * ((n+t - (i.val+1)) - (n - (i.val+1)))
  by_cases h : ∀ i, g i = 0
  · exact Or.inl (sum_eq_zero fun i _ => h i)
  · obtain ⟨i,hi⟩ := not_forall.mp h
    have hs : g i ≤ rise f n t := single_le_sum (f:=g) (fun _ _ => Nat.zero_le _) (mem_univ i)
    refine Or.inr (le_trans ?_ hs)
    unfold g at hi ⊢
    rcases hf i with he|he
    · simp [he] at hi
    · exact he.trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (fun hx => hi (by rw [hx,Nat.mul_zero]))))

def bill (f g : Coefs) (a n : ℕ) := value a (amount f n) (amount g n)

theorem expand (f g : Coefs) (a n : ℕ) :
    ((∑ i, (f i * a + g i * 154)*1000*(n-(i.val+1))) + 154*1000 - 1)/(154*1000)
      = bill f g a n := by
  have he : (∑ i, (f i * a + g i * 154)*1000*(n-(i.val+1))) =
      (amount f n * a + amount g n * 154)*1000 := by
    simp only [amount,sum_mul,← sum_add_distrib,Nat.add_mul]
    refine sum_congr rfl fun i _ => ?_
    ring
  rw [he]
  rfl

theorem bill_rise (f g : Coefs) (a n t : ℕ) :
    bill f g a (n+t) - bill f g a n =
      delta a (amount f n) (amount g n) (rise f n t) (rise g n t) := by
  rw [bill,bill,rise_add,rise_add]
  rfl

theorem compare_rise {f : Coefs} (g : Coefs) (hf : ∀ i, f i = 0 ∨ 9 ≤ f i)
    {a b d n m : ℕ} (ha : 35 ≤ a) (hb : b ≤ 154) (hab : a ≤ b)
    (hd : d = 1 ∨ d = 4) (hs : a+35 ≤ b ∨ d = 4)
    (hn : n ≤ m) (t : ℕ) :
    bill f g a (n+t) - bill f g a n ≤ d * bill f g b (m+t) - d * bill f g b m := by
  rw [← Nat.mul_sub,bill_rise,bill_rise]
  exact sep _ _ _ _ _ _ _ _ _ _ _ ha hb hab hd hs
    (rise_le _ hn t) (rise_le _ hn t) (rise_gap hf _ _)

end OddCoverRows19
#print axioms OddCoverRows19.expand
#print axioms OddCoverRows19.compare_rise
