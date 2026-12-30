import Packed17
import Mathlib.Tactic.Ring

/-! Scalar semantics for the 64-bit lanes of an arbitrary natural number.
No machine integer type or external evaluator occurs in these lemmas. -/
namespace OddCoverPacked
set_option maxHeartbeats 1800000
set_option maxRecDepth 7500

def top (x i : ℕ) := x / B^i

lemma top_zero (x : ℕ) : top x 0 = x := by simp [top]
lemma top_succ (x i : ℕ) : top x (i+1) = top x i / B := by
  simp only [top,Nat.pow_succ,Nat.div_div_eq_div_mul]

lemma slot_eq (x i : ℕ) : slot x i = top x i % B := by
  simp only [slot,top,Nat.shiftRight_eq_div_pow,pow_mul]
  rfl

lemma split_top (x i : ℕ) : top x i = slot x i + B * top x (i+1) := by
  rw [slot_eq,top_succ,Nat.mod_add_div]

lemma slot_lt (x i : ℕ) : slot x i < B := Nat.mod_lt _ (by decide : 0 < B)

lemma affine {x y k i : ℕ} (h : ∀ t ≤ i, k * slot x t + slot y t < B) :
    slot (k*x+y) i = k * slot x i + slot y i := by
  have hq (j : ℕ) (hj : j ≤ i) : top (k*x+y) j = k*top x j + top y j := by
    induction j with
    | zero => simp only [top_zero]
    | succ j ih =>
      specialize ih (by omega)
      rw [top_succ,ih,split_top x j,split_top y j,
        show k*(slot x j+B*top x (j+1))+(slot y j+B*top y (j+1)) =
          k*slot x j+slot y j + B*(k*top x (j+1)+top y (j+1)) by ring,
        Nat.add_mul_div_left _ _ (by decide : 0 < B),Nat.div_eq_of_lt (h j (by omega)),zero_add]
  rw [slot_eq,hq i le_rfl,split_top x i,split_top y i,
    show k*(slot x i+B*top x (i+1))+(slot y i+B*top y (i+1)) =
      k*slot x i+slot y i+B*(k*top x (i+1)+top y (i+1)) by ring,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (h i le_rfl)]

lemma slot_add {x y i : ℕ} (h : ∀ t ≤ i, slot x t + slot y t < B) :
    slot (x+y) i = slot x i + slot y i := by
  simpa only [one_mul] using affine (k:=1) (x:=x) (y:=y) (i:=i) (by simpa using h)

lemma slot_mul {x k i : ℕ} (h : ∀ t ≤ i, k*slot x t < B) :
    slot (k*x) i = k*slot x i := by
  simpa [show ∀ t, slot 0 t = 0 by simp [slot_eq,top]] using
    affine (k:=k) (x:=x) (y:=0) (i:=i) (by simpa [slot_eq,top] using h)

lemma slot_sub {x y i : ℕ} (hxy : y ≤ x) (h : ∀ t ≤ i, slot y t ≤ slot x t) :
    slot (x-y) i = slot x i - slot y i := by
  have hq (j : ℕ) (hj : j ≤ i) : top (x-y) j = top x j - top y j := by
    induction j with
    | zero => simp only [top_zero]
    | succ j ih =>
      rw [top_succ,ih (by omega),split_top x j,split_top y j]
      have h3 : top y (j+1) ≤ top x (j+1) := Nat.div_le_div_right hxy
      have h1 := h j (by omega)
      have h2 := slot_lt x j
      unfold B at h2 ⊢
      omega
  rw [slot_eq,hq i le_rfl,split_top x i,split_top y i]
  have h3 : top y (i+1) ≤ top x (i+1) := Nat.div_le_div_right hxy
  have h1 := h i le_rfl
  have h2 := slot_lt x i
  unfold B at h2 ⊢
  omega

lemma bit_slot (x i j : ℕ) : (slot x i).testBit j =
    (decide (j < 64) && x.testBit (64*i+j)) := by
  rw [slot,show B=2^64 by decide,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]

lemma slot_and (x y i : ℕ) : slot (x &&& y) i = slot x i &&& slot y i := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and,bit_slot,bit_slot,bit_slot,Nat.testBit_and]
  cases decide (j<64) <;> simp

lemma slot_or (x y i : ℕ) : slot (x ||| y) i = slot x i ||| slot y i := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or,bit_slot,bit_slot,bit_slot,Nat.testBit_or]
  cases decide (j<64) <;> simp

lemma slot_right (x s i : ℕ) : slot (x >>> (64*s)) i = slot x (i+s) := by
  rw [slot,slot,← Nat.shiftRight_add,show 64*s+64*i = 64*(i+s) by omega]

lemma slot_left (x s i : ℕ) :
    slot (x <<< (64*s)) i = if s ≤ i then slot x (i-s) else 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [bit_slot,Nat.testBit_shiftLeft]
  split
  · rw [bit_slot,decide_eq_true (by omega : 64*i+j ≥ 64*s),Bool.true_and,
      show 64*i+j-64*s = 64*(i-s)+j by omega]
  · by_cases h : j < 64
    · simp [show ¬64*i+j ≥ 64*s by omega]
    · simp [h]

end OddCoverPacked
