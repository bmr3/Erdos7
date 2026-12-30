import ResCore17
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
/-! Integer implementation of exact fractions for the residual recursion.
The zero convention for division agrees with the target field. -/
namespace OddCoverResidual
open Finset
set_option maxHeartbeats 800000
set_option maxRecDepth 7000

noncomputable def val (x : Fr) : ℝ := (x.n:ℝ) / x.d

lemma same_val {x y : Fr} (h : same x y = true) : val x = val y := by
  have he : x.n * y.d = y.n * x.d := eq_of_beq h
  apply (div_eq_div_iff (Nat.cast_ne_zero.mpr x.pos.ne') (Nat.cast_ne_zero.mpr y.pos.ne')).mpr
  exact_mod_cast he

@[simp] lemma val_num (x : ℕ) : val (num x) = (x:ℝ) := by simp [num,val]

@[simp] lemma val_add (x y : Fr) : val (add x y) = val x + val y := by
  have hx : (x.d:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr x.pos.ne'
  have hy : (y.d:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr y.pos.ne'
  simp only [val,add]
  push_cast
  field_simp

@[simp] lemma val_sub (x y : Fr) : val (sub x y) = val x - val y := by
  have hx : (x.d:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr x.pos.ne'
  have hy : (y.d:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr y.pos.ne'
  simp only [val,sub]
  push_cast
  field_simp

@[simp] lemma val_mul (x y : Fr) : val (mul x y) = val x * val y := by
  simp only [val,mul]
  push_cast
  rw [div_mul_div_comm]

@[simp] lemma val_quo (x : Fr) (b : ℕ) : val (quo x b) = val x / b := by
  unfold quo
  split
  · simp only [val,Nat.cast_mul]
    rw [div_mul_eq_div_div]
  · next h =>
    simp [Nat.eq_zero_of_not_pos h]

lemma val_interval (l u : ℕ) (f : ℕ → Fr) :
    val (interval l f u) = ∑ i ∈ Ico l u, val (f i) := by
  induction u with
  | zero => simp [interval]
  | succ u ih =>
    by_cases h : l ≤ u
    · rw [interval,if_pos h,val_add,ih,Finset.sum_Ico_succ_top h]
    · rw [interval,if_neg h, Ico_eq_empty_of_le (show u + 1 ≤ l by omega)]
      simp

end OddCoverResidual
#print axioms OddCoverResidual.same_val
#print axioms OddCoverResidual.val_interval
