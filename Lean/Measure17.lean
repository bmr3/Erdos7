import Formula17
import PartPos15

/-! The geometric distribution is represented by exact fractions at
each accessible exponent. The complement is evaluated at state 16. -/
namespace OddCoverLight
open Finset OddCoverSlots OddCoverAnalytic OddCoverGroups OddCoverSplit OddCoverShape
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 6500

lemma ev_denW (p : ℕ) (c : Fr) (hp : 0 < p) (hc : c.n ≤ c.d*p) (j : ℕ) :
    ev (denW p c j) = density15 p (ev c) j := by
  have hcd : (0:ℝ) < c.d := Nat.cast_pos.mpr c.pos
  have hpp : (0:ℝ) < p := Nat.cast_pos.mpr hp
  unfold denW density15
  split
  · rw [ev_make,Nat.cast_sub hc,Nat.cast_mul,ev]
    field_simp
  · rw [ev_make,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub hp,Nat.cast_one,ev]
    field_simp

lemma ev_tailW (p : ℕ) (c : Fr) (j : ℕ) :
    ev (tailW p c j) = survival p (ev c) j := by
  unfold tailW survival
  split
  · exact ev_one
  · rw [ev_make,Nat.cast_mul,Nat.cast_pow,ev,div_eq_mul_inv,mul_inv_rev]
    ring

lemma ev_stepN (p : ℕ) (c : Fr) (hp : 0 < p) (hc : c.n ≤ c.d*p) (d m : ℕ)
    (G : ℕ → Fr) (g : ℕ → ℝ) (hh : ∀ n, ev (G n) = g n) :
    ev (stepN p c d m G) = collapse p (ev c) d m g := by
  rw [stepN,ev_plus,ev_intervalSum,collapse]
  simp only [ev_times,ev_denW p c hp hc,ev_tailW,hh]

lemma ev_blendN (k m s i : ℕ) :
    ev (blendN k m s i) = blend k m s (atom i) := by
  have he (j : ℕ) : ev (atN i j) = atom i j := by
    unfold atN atom
    split <;> simp
  by_cases h : m < k
  · rw [blendN,blend,if_pos h,if_pos h]
    by_cases hs : s = 0
    · rw [if_pos hs,if_pos (Or.inl hs),he]
    rw [if_neg hs]
    by_cases hm : m ≤ 1
    · have hz : frac12 k m = 0 := by
        rcases (show m = 0 ∨ m = 1 by omega) with rfl|rfl <;> simp [frac12]
      rw [if_pos (Or.inr hm),he,hz]
      ring
    have hr : k%m ≤ m-1 := by have := Nat.mod_lt k (by omega : 0 < m);omega
    have hd : (0:ℝ) < ((m-1:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
    rw [if_neg (not_or_intro hs hm),ev_plus,ev_times,ev_times,ev_make,ev_make,he,he,
        frac12,if_neg (by omega : m ≠ 1),Nat.cast_sub hr]
    field_simp
  · rw [blendN,blend,if_neg h,if_neg h,he]

end
end OddCoverLight
#print axioms OddCoverLight.ev_stepN
#print axioms OddCoverLight.ev_blendN
