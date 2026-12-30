import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-! Exact nonnegative fractions for the light profiles. No reduction to
lowest terms is needed. The unused branches of the evaluator contribute
exactly zero and do not increase the denominator. -/
namespace OddCoverLight
open Finset
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6500

structure Fr where
  n : ℕ
  d : ℕ
  pos : 0 < d

def zero : Fr := ⟨0,1,by decide⟩
def one : Fr := ⟨1,1,by decide⟩
def make (n d : ℕ) : Fr := if hd : 0 < d then ⟨n,d,hd⟩ else zero

def plus (p q : Fr) : Fr :=
  if p.n = 0 then q else if q.n = 0 then p else
  ⟨p.n*q.d + q.n*p.d,p.d*q.d,Nat.mul_pos p.pos q.pos⟩

def times (p q : Fr) : Fr :=
  if q.n = 0 then zero else
  ⟨p.n*q.n,p.d*q.d,Nat.mul_pos p.pos q.pos⟩

def ev (p : Fr) : ℝ := (p.n:ℝ)/p.d

@[simp] lemma ev_zero : ev zero = 0 := by simp [ev,zero]
@[simp] lemma ev_one : ev one = 1 := by simp [ev,one]

@[simp] lemma ev_make (n d : ℕ) : ev (make n d) = (n:ℝ)/d := by
  cases d with
  | zero => simp [make]
  | succ d => simp [make,ev]

@[simp] lemma ev_plus (p q : Fr) : ev (plus p q) = ev p + ev q := by
  have hp : (0:ℝ) < p.d := Nat.cast_pos.mpr p.pos
  have hq : (0:ℝ) < q.d := Nat.cast_pos.mpr q.pos
  unfold plus
  split_ifs with h g
  · simp [ev,h]
  · simp [ev,g]
  · simp only [ev,Nat.cast_add,Nat.cast_mul]
    field_simp

@[simp] lemma ev_times (p q : Fr) : ev (times p q) = ev p * ev q := by
  unfold times
  split
  · next h => simp [ev,zero,h]
  · simp only [ev,Nat.cast_mul,div_mul_div_comm]

def intervalSum (d : ℕ) (f : ℕ → Fr) : ℕ → Fr
  | 0 => zero
  | j+1 => if d ≤ j then plus (f j) (intervalSum d f j) else zero

lemma ev_intervalSum (d : ℕ) (f : ℕ → Fr) (b : ℕ) :
    ev (intervalSum d f b) = ∑ j ∈ Ico d b, ev (f j) := by
  induction b with
  | zero => simp [intervalSum]
  | succ b ih =>
    by_cases hb : d ≤ b
    · rw [intervalSum,if_pos hb,ev_plus,ih,Finset.sum_Ico_succ_top hb,add_comm]
    · rw [intervalSum,if_neg hb,ev_zero,Ico_eq_empty_of_le (by omega),sum_empty]

def check (p : Fr) (q : ℕ × ℕ) := decide (p.n * (q.2+1) ≤ q.1*p.d)

lemma ev_check {p : Fr} {q : ℕ × ℕ} (h : check p q = true) :
    ev p ≤ (q.1:ℝ) / (q.2+1:ℕ) := by
  rw [ev,div_le_div_iff₀ (Nat.cast_pos.mpr p.pos) (Nat.cast_pos.mpr (Nat.succ_pos _)),
      ← Nat.cast_mul,← Nat.cast_mul]
  exact Nat.cast_le.mpr (of_decide_eq_true h)

end
end OddCoverLight
#print axioms OddCoverLight.ev_intervalSum
