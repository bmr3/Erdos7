import Mathlib.Algebra.Ring.GeomSum
import Lanes17
import Mathlib.Tactic.Ring

/-! Scalar semantics for the 128-bit lanes of an arbitrary natural number.
No machine integer type or external evaluator occurs in these lemmas. -/
namespace OddCoverBatch21
set_option maxHeartbeats 1800000
set_option maxRecDepth 7500

abbrev B : Nat := 340282366920938463463374607431768211456
abbrev Half : Nat := 170141183460469231731687303715884105728
abbrev size : Nat := 3432
def slot (p i : Nat) := (p >>> (128*i)) % B
def fill (d : Nat) := (2^439296-1)/(B-1) * d
def Bounded (x k : ℕ) := ∀ i < size, slot x i < k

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
    (decide (j < 128) && x.testBit (128*i+j)) := by
  rw [slot,show B=2^128 by decide,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]

lemma slot_and (x y i : ℕ) : slot (x &&& y) i = slot x i &&& slot y i := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and,bit_slot,bit_slot,bit_slot,Nat.testBit_and]
  cases decide (j<128) <;> simp

lemma slot_or (x y i : ℕ) : slot (x ||| y) i = slot x i ||| slot y i := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or,bit_slot,bit_slot,bit_slot,Nat.testBit_or]
  cases decide (j<128) <;> simp

lemma slot_right (x s i : ℕ) : slot (x >>> (128*s)) i = slot x (i+s) := by
  rw [slot,slot,← Nat.shiftRight_add,show 128*s+128*i = 128*(i+s) by omega]

lemma slot_left (x s i : ℕ) :
    slot (x <<< (128*s)) i = if s ≤ i then slot x (i-s) else 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [bit_slot,Nat.testBit_shiftLeft]
  split
  · rw [bit_slot,decide_eq_true (by omega : 128*i+j ≥ 128*s),Bool.true_and,
      show 128*i+j-128*s = 128*(i-s)+j by omega]
  · by_cases h : j < 128
    · simp [show ¬128*i+j ≥ 128*s by omega]
    · simp [h]


def units (n : ℕ) := (B^n-1)/(B-1)

lemma units_step (n : ℕ) : units (n+1) = 1+B*units n := by
  have hn : 0 < B^n := Nat.pow_pos (by decide)
  have h (k : ℕ) : (B-1) * units k = B^k-1 := by
    apply Nat.mul_div_cancel'
    exact Nat.sub_one_dvd_pow_sub_one B k
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < B-1)
  rw [h,Nat.left_distrib,Nat.mul_one,mul_left_comm,h,pow_succ']
  have hx := Nat.mul_sub B (B^n) 1
  rw [mul_one] at hx
  unfold B at *
  omega

lemma digits (n d i : ℕ) (hd : d < B) (hi : i < n) : slot (units n * d) i = d := by
  induction i generalizing n with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      rw [units_step,add_mul,one_mul,mul_assoc,slot_eq,top_zero,
        Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hd]
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [units_step,add_mul,one_mul,mul_assoc,slot_eq,top, pow_succ',
        ← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by decide),
        Nat.div_eq_of_lt hd,zero_add]
      exact (slot_eq _ _).symm.trans (ih _ (by omega))

lemma fill_ok (d : ℕ) (hd : d < B) {i : ℕ} (hi : i < size) :
    slot (fill d) i = d := by
  have he : fill d = units size * d := by
    unfold units fill
    rw [show B^size = 2^439296 by decide +kernel]
  rw [he]
  exact digits _ _ _ hd hi

lemma slot_half {i : ℕ} (h : i < size) : slot (fill Half) i = Half :=
  fill_ok _ (by decide) h

lemma masked {x k : ℕ} (h : x &&& fill k = x) (hk : k < B) {i : ℕ} (hi : i < size) :
    slot x i ≤ k := by
  have hh := congrArg (fun z => slot z i) h
  dsimp only at hh
  rw [slot_and,fill_ok _ hk hi] at hh
  exact hh ▸ (show slot x i &&& k ≤ k from Nat.and_le_right)

def payload (x : ℕ) := x &&& fill (Half-1)
def cmpDiff (x y : ℕ) := fill Half + payload x - payload y
def gainMask (d : ℕ) := (Half-1) * ((d >>> 127) &&& fill 1)
def laneMax (x y : ℕ) :=
  let d := cmpDiff x y
  payload y + (d &&& gainMask d)

lemma slot_payload {x i : ℕ} (hx : Bounded x Half) (hi : i < size) :
    slot (payload x) i = slot x i := by
  rw [payload,slot_and,fill_ok (Half-1) (by decide +kernel) hi]
  exact Nat.and_two_pow_sub_one_of_lt_two_pow (n:=127) (hx i hi)

lemma slot_cmp {x y i : ℕ} (hx : Bounded x Half) (hy : Bounded y Half) (hi : i < size) :
    slot (cmpDiff x y) i = Half + slot x i - slot y i := by
  have ht : payload y ≤ fill Half + payload x :=
    le_trans (show payload y ≤ fill (Half-1) from Nat.and_le_right)
      (le_trans (by decide +kernel : fill (Half-1) ≤ fill Half) (Nat.le_add_right _ _))
  have hp (j : ℕ) (hj : j < size) :
      slot (fill Half + payload x) j = Half + slot x j := by
    rw [slot_add,slot_half hj,slot_payload hx hj]
    intro k hk
    have hl : k < size := by omega
    rw [slot_half hl,slot_payload hx hl]
    have hu := hx k hl
    unfold Half B at *
    omega
  rw [cmpDiff,slot_sub ht,hp i hi,slot_payload hy hi]
  intro j hj
  have hl : j < size := by omega
  rw [slot_payload hy hl,hp j hl]
  exact (hy j hl).le.trans (Nat.le_add_right _ _)

lemma slot_flag (d : ℕ) {i : ℕ} (hi : i < size) :
    slot ((d >>> 127) &&& fill 1) i = if Half ≤ slot d i then 1 else 0 := by
  rw [slot_and,fill_ok 1 (by decide +kernel) hi,Nat.and_one_is_mod]
  have he : (slot (d >>> 127) i).testBit 0 = (slot d i).testBit 127 := by
    rw [bit_slot,bit_slot,Nat.testBit_shiftRight]
    simp [Nat.add_comm]
  have hh := slot_lt d i
  rw [Nat.testBit_eq_decide_div_mod_eq (x:=slot d i)] at he
  rw [show 2^127 = (170141183460469231731687303715884105728:ℕ) by decide] at he
  unfold B at hh
  unfold Half
  split
  · rw [Nat.mod_two_eq_one_iff_testBit_zero,he]
    exact decide_eq_true (by omega)
  · rw [Nat.mod_two_eq_zero_iff_testBit_zero,he]
    exact decide_eq_false (by omega)

lemma slot_gainMask (d : ℕ) {i : ℕ} (hi : i < size) :
    slot (gainMask d) i = if Half ≤ slot d i then Half-1 else 0 := by
  rw [gainMask,slot_mul,slot_flag d hi]
  · split <;> simp
  · intro j hj
    rw [slot_flag d (by omega : j < size)]
    split <;> decide

lemma slot_gain {x y i : ℕ} (hx : Bounded x Half) (hy : Bounded y Half) (hi : i < size) :
    slot (cmpDiff x y &&& gainMask (cmpDiff x y)) i = slot x i - slot y i := by
  rw [slot_and,slot_gainMask _ hi,slot_cmp hx hy hi]
  have hx' := hx i hi
  have hy' := hy i hi
  split
  · rw [show Half=2^127 by decide,Nat.and_two_pow_sub_one_eq_mod]
    unfold Half at *
    omega
  · rw [Nat.and_zero]
    omega

theorem slot_laneMax {x y i : ℕ} (hx : Bounded x Half) (hy : Bounded y Half)
    (hi : i < size) : slot (laneMax x y) i = max (slot x i) (slot y i) := by
  unfold laneMax
  dsimp only
  rw [slot_add,slot_payload hy hi,slot_gain hx hy hi]
  · omega
  · intro j hj
    have hl : j < size := by omega
    rw [slot_payload hy hl,slot_gain hx hy hl]
    have hx' := hx j hl
    have hy' := hy j hl
    unfold B Half at *
    omega


end OddCoverBatch21
#print axioms OddCoverBatch21.slot_laneMax
