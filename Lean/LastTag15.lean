import LastDigit15

/-! A normalized cofactor retains every exponent before the last positive
one, and sets the last positive exponent to one. The zero vector remains
fixed. The omitted powers contribute a geometric scalar. -/
namespace OddCoverSlots
open Finset OddCoverLive OddCoverAnalytic OddCoverGroups OddCoverTriple OddCoverShape OddCoverMixed
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000

def lastIdx (v : Tail7) : Fin 7 :=
  if 0 < v 6 then 6 else if 0 < v 5 then 5 else if 0 < v 4 then 4 else
  if 0 < v 3 then 3 else if 0 < v 2 then 2 else if 0 < v 1 then 1 else 0

def primeAt : Fin 7 → ℕ := ![7,11,13,17,19,23,29]

def lastTag (v : Tail7) : Tail7 :=
  fun i => if i = lastIdx v then min 1 (v i) else v i

def lastWeight (v : Tail7) : ℝ :=
  (1/(primeAt (lastIdx v):ℝ))^(v (lastIdx v)-1)

def allDigits (c : ℝ) (v : Tail7) : List Digit := ⟨7,c,v 0⟩ :: tailDigits v

lemma dormant_nil : dormant [] := by simp [dormant]

lemma lastWeight_nn (v : Tail7) : 0 ≤ lastWeight v := by
  unfold lastWeight
  positivity

theorem digits_last (c : ℝ) (v : Tail7) :
    normDigits (allDigits c v) = allDigits c (lastTag v) ∧
    digitWeight (allDigits c v) = lastWeight v := by
  by_cases h6 : 0 < v 6
  · simp [normDigits,digitWeight,allDigits,tailDigits,lastTag,lastWeight,lastIdx,primeAt,
      dormant_cons,dormant_nil,h6,h6.ne',min_eq_left (Nat.succ_le_of_lt h6)]
  replace h6 := Nat.eq_zero_of_not_pos h6
  by_cases h5 : 0 < v 5
  · simp [normDigits,digitWeight,allDigits,tailDigits,lastTag,lastWeight,lastIdx,primeAt,
      dormant_cons,dormant_nil,h6,h5,h5.ne',min_eq_left (Nat.succ_le_of_lt h5)]
  replace h5 := Nat.eq_zero_of_not_pos h5
  by_cases h4 : 0 < v 4
  · simp [normDigits,digitWeight,allDigits,tailDigits,lastTag,lastWeight,lastIdx,primeAt,
      dormant_cons,dormant_nil,h6,h5,h4,h4.ne',min_eq_left (Nat.succ_le_of_lt h4)]
  replace h4 := Nat.eq_zero_of_not_pos h4
  by_cases h3 : 0 < v 3
  · simp [normDigits,digitWeight,allDigits,tailDigits,lastTag,lastWeight,lastIdx,primeAt,
      dormant_cons,dormant_nil,h6,h5,h4,h3,h3.ne',min_eq_left (Nat.succ_le_of_lt h3)]
  replace h3 := Nat.eq_zero_of_not_pos h3
  by_cases h2 : 0 < v 2
  · simp [normDigits,digitWeight,allDigits,tailDigits,lastTag,lastWeight,lastIdx,primeAt,
      dormant_cons,dormant_nil,h6,h5,h4,h3,h2,h2.ne',min_eq_left (Nat.succ_le_of_lt h2)]
  replace h2 := Nat.eq_zero_of_not_pos h2
  by_cases h1 : 0 < v 1
  · simp [normDigits,digitWeight,allDigits,tailDigits,lastTag,lastWeight,lastIdx,primeAt,
      dormant_cons,dormant_nil,h6,h5,h4,h3,h2,h1,h1.ne',min_eq_left (Nat.succ_le_of_lt h1)]
  replace h1 := Nat.eq_zero_of_not_pos h1
  by_cases h0 : 0 < v 0
  · simp [normDigits,digitWeight,allDigits,tailDigits,lastTag,lastWeight,lastIdx,primeAt,
      dormant_cons,dormant_nil,h6,h5,h4,h3,h2,h1,h0,min_eq_left (Nat.succ_le_of_lt h0)]
  replace h0 := Nat.eq_zero_of_not_pos h0
  simp [normDigits,digitWeight,allDigits,tailDigits,lastTag,lastWeight,lastIdx,
    dormant_cons,dormant_nil,h6,h5,h4,h3,h2,h1,h0]

theorem tailLater_last (v : Tail7) (k : Fin 3) (x y : ℝ) (f : ℕ → ℝ) :
    tailLater v k x y f = lastWeight v * tailLater (lastTag v) k x y f := by
  let c := cap7 (knob k)
  have h := discounted_normal (gamma7 (knob k) x y) (allDigits c v) f
  rw [(digits_last c v).1,(digits_last c v).2] at h
  exact h

theorem tailAfter_last (v : Tail7) (W : Rule) (z : Grid) (f : ℕ → ℝ) :
    tailAfter v W z f = lastWeight v * tailAfter (lastTag v) W z f := by
  unfold tailAfter
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [tailLater_last v, mul_left_comm]

end
end OddCoverSlots
#print axioms OddCoverSlots.tailAfter_last
