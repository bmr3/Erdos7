import Init

namespace OddCoverBatch21
set_option maxHeartbeats 1800000
set_option maxRecDepth 7500

abbrev B : Nat := 340282366920938463463374607431768211456
abbrev Half : Nat := 170141183460469231731687303715884105728
abbrev size : Nat := 3432
def slot (p i : Nat) := (p >>> (128*i)) % B
def fill (d : Nat) := (2^439296-1)/(B-1) * d
def Bounded (x k : Nat) := ∀ i < size, slot x i < k

def top (x i : Nat) := x / B^i

theorem top_zero (x : Nat) : top x 0 = x := by simp [top]
theorem top_succ (x i : Nat) : top x (i+1) = top x i / B := by
  simp only [top,Nat.pow_succ,Nat.div_div_eq_div_mul]

theorem slot_eq (x i : Nat) : slot x i = top x i % B := by
  simp only [slot,top,Nat.shiftRight_eq_div_pow,Nat.pow_mul]


theorem split_top (x i : Nat) : top x i = slot x i + B * top x (i+1) := by
  rw [slot_eq,top_succ,Nat.mod_add_div]

theorem slot_lt (x i : Nat) : slot x i < B := Nat.mod_lt _ (by decide : 0 < B)

theorem affine {x y k i : Nat} (h : ∀ t ≤ i, k * slot x t + slot y t < B) :
    slot (k*x+y) i = k * slot x i + slot y i := by
  have hq (j : Nat) (hj : j ≤ i) : top (k*x+y) j = k*top x j + top y j := by
    induction j with
    | zero => simp only [top_zero]
    | succ j ih =>
      specialize ih (by omega)
      rw [top_succ,ih,split_top x j,split_top y j,
        show k*(slot x j+B*top x (j+1))+(slot y j+B*top y (j+1)) =
          k*slot x j+slot y j + B*(k*top x (j+1)+top y (j+1)) by rw [Nat.mul_add k, Nat.mul_left_comm k B, Nat.mul_add B]; ac_rfl,
        Nat.add_mul_div_left _ _ (by decide : 0 < B),Nat.div_eq_of_lt (h j (by omega)),Nat.zero_add]
  rw [slot_eq,hq i (Nat.le_refl _),split_top x i,split_top y i,
    show k*(slot x i+B*top x (i+1))+(slot y i+B*top y (i+1)) =
      k*slot x i+slot y i+B*(k*top x (i+1)+top y (i+1)) by rw [Nat.mul_add k, Nat.mul_left_comm k B, Nat.mul_add B]; ac_rfl,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (h i (Nat.le_refl _))]

theorem slot_add {x y i : Nat} (h : ∀ t ≤ i, slot x t + slot y t < B) :
    slot (x+y) i = slot x i + slot y i := by
  simpa only [Nat.one_mul] using affine (k:=1) (x:=x) (y:=y) (i:=i) (by simpa using h)

theorem slot_mul {x k i : Nat} (h : ∀ t ≤ i, k*slot x t < B) :
    slot (k*x) i = k*slot x i := by
  simpa [show ∀ t, slot 0 t = 0 by simp [slot_eq,top]] using
    affine (k:=k) (x:=x) (y:=0) (i:=i) (by simpa [slot_eq,top] using h)

theorem bit_slot (x i j : Nat) : (slot x i).testBit j =
    (decide (j < 128) && x.testBit (128*i+j)) := by
  rw [slot,show B=2^128 by decide,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]

theorem slot_and (x y i : Nat) : slot (x &&& y) i = slot x i &&& slot y i := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and,bit_slot,bit_slot,bit_slot,Nat.testBit_and]
  cases decide (j<128) <;> simp

def units (n : Nat) := (B^n-1)/(B-1)

theorem units_step (n : Nat) : units (n+1) = 1+B*units n := by
  have hn : 0 < B^n := Nat.pow_pos (by decide)
  have h (k : Nat) : (B-1) * units k = B^k-1 := by
    apply Nat.mul_div_cancel'
    induction k with
    | zero => simp
    | succ k ih =>
      have hp : 0 < B^k := Nat.pow_pos (by decide)
      have eq : B^(k+1)-1 = B*(B^k-1)+(B-1) := by
        rw [Nat.pow_succ',Nat.mul_sub,Nat.mul_one]
        unfold B at *
        omega
      rw [eq]
      exact Nat.dvd_add (Nat.dvd_mul_left_of_dvd ih B) (Nat.dvd_refl _)
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < B-1)
  rw [h,Nat.left_distrib,Nat.mul_one,Nat.mul_left_comm,h,Nat.pow_succ']
  have hx := Nat.mul_sub B (B^n) 1
  rw [Nat.mul_one] at hx
  unfold B at *
  omega

theorem digits (n d i : Nat) (hd : d < B) (hi : i < n) : slot (units n * d) i = d := by
  induction i generalizing n with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      rw [units_step,Nat.add_mul,Nat.one_mul,Nat.mul_assoc,slot_eq,top_zero,
        Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hd]
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [units_step,Nat.add_mul,Nat.one_mul,Nat.mul_assoc,slot_eq,top, Nat.pow_succ',
        ← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by decide),
        Nat.div_eq_of_lt hd,Nat.zero_add]
      exact (slot_eq _ _).symm.trans (ih _ (by omega))


end OddCoverBatch21
