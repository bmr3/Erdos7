import BankData21

/-! Kernel checker for the sums of supplied, individually rounded layer costs. -/
namespace OddCoverReplay24
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000
set_option Elab.async false

abbrev B : Nat := 18446744073709551616
abbrev W : Nat := 4294967295
def digit (x i : Nat) := (x >>> (64*i)) % B
def top (x i : Nat) := x / B^i

theorem digit_top (x i : Nat) : digit x i = top x i % B := by
  simp only [digit,top,Nat.shiftRight_eq_div_pow,Nat.pow_mul]

theorem split (x i : Nat) : top x i = digit x i + B * top x (i+1) := by
  rw [digit_top]
  simp only [top,Nat.pow_succ,← Nat.div_div_eq_div_mul,Nat.mod_add_div]

theorem next_top (x i : Nat) : top x (i+1) = top x i / B := by
  simp only [top,Nat.pow_succ,Nat.div_div_eq_div_mul]

theorem digit_add {x y i : Nat} (h : ∀ t ≤ i, digit x t + digit y t < B) :
    digit (x+y) i = digit x i + digit y i := by
  have hq (j : Nat) (hj : j ≤ i) : top (x+y) j = top x j + top y j := by
    induction j with
    | zero => simp [top]
    | succ j ih =>
      rw [next_top,ih (by omega),split x j,split y j,
        show digit x j + B*top x (j+1) + (digit y j+B*top y (j+1)) =
          digit x j + digit y j + B*(top x (j+1)+top y (j+1)) by unfold B; omega,
        Nat.add_mul_div_left _ _ (by decide : 0 < B),Nat.div_eq_of_lt (h j (by omega)),Nat.zero_add]
  rw [digit_top,hq i (by omega),split x i,split y i,
    show digit x i + B*top x (i+1) + (digit y i+B*top y (i+1)) =
      digit x i + digit y i + B*(top x (i+1)+top y (i+1)) by unfold B; omega,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (h i (by omega))]

theorem bit (x i j : Nat) : (digit x i).testBit j =
    (decide (j < 64) && x.testBit (64*i+j)) := by
  rw [digit,show B=2^64 by decide,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]

theorem da (x y i : Nat) : digit (x &&& y) i = digit x i &&& digit y i := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and,bit,bit,bit,Nat.testBit_and]
  cases decide (j<64) <;> simp

theorem dor (x y i : Nat) : digit (x ||| y) i = digit x i ||| digit y i := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or,bit,bit,bit,Nat.testBit_or]
  cases decide (j<64) <;> simp

def ones (n : Nat) := (B^n-1)/(B-1)
def clean (x : Nat) := x &&& (ones 280 * W)
theorem mask_digits : ∀ i : Fin 280, digit (ones 280 * W) i.val = W := by decide +kernel
theorem clean_ok (x i : Nat) (hi : i < 280) : digit (clean x) i ≤ W := by
  have h := mask_digits ⟨i,hi⟩
  change digit (ones 280 * W) i = W at h
  rw [clean,da,h]
  exact Nat.and_le_right

def bill (xs : List Nat) (i : Nat) := (xs.map fun x => digit (clean x) i).sum
theorem sum_ok (xs : List Nat) (hx : xs.length ≤ 16) (i : Nat) (hi : i < 280) :
    digit (xs.map clean).sum i = bill xs i ∧ bill xs i ≤ xs.length * W := by
  induction xs generalizing i with
  | nil => simp [bill,digit]
  | cons x xs ih =>
    rw [List.length_cons] at hx
    have hh (j : Nat) (hj : j < 280) := ih (by omega) j hj
    have hc (j : Nat) (hj : j ≤ i) : digit (clean x) j + digit (xs.map clean).sum j < B := by
      have hs := hh j (by omega)
      have hk := clean_ok x j (by omega)
      unfold W B at *
      omega
    have hs := hh i hi
    have hk := clean_ok x i hi
    simp only [List.map_cons,List.sum_cons,digit_add hc,List.length_cons,bill] at *
    unfold W at *
    omega

def paid (cap : Nat) (xs : List Nat) : Bool :=
  let s := (xs.map clean).sum
  (xs.length ≤ 15) && (clean (cap-s) + s == cap)

theorem paid_ok (cap : Nat) (xs : List Nat) (h : paid cap xs = true)
    (i : Nat) (hi : i < 280) : bill xs i ≤ digit cap i := by
  simp only [paid,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  have z := sum_ok ((cap-(xs.map clean).sum)::xs) (by simp; omega) i hi
  simp only [List.map_cons,List.sum_cons,h.2,bill] at z
  rw [z.1]
  exact Nat.le_add_left _ _

theorem ones_digits : ∀ i : Fin 280, digit (ones 280) i.val = 1 := by decide +kernel
theorem broadcast (a i : Nat) (ha : a ≤ W) (hi : i < 280) :
    digit (a * ones 280) i = a := by
  have step (j : Nat) (hj : j < 280) :
      a * top (ones 280) j = a+B*(a*top (ones 280) (j+1)) := by
    have e : digit (ones 280) j = 1 := ones_digits ⟨j,hj⟩
    rw [split (ones 280) j,e,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm a B]
  have hb : a < B := by unfold W B at *; omega
  have h (j : Nat) (hj : j < 280) : top (a*ones 280) j = a*top (ones 280) j := by
    induction j with
    | zero => simp [top]
    | succ j ih =>
      rw [next_top,ih (by omega),step j (by omega),Nat.add_mul_div_left _ _ (by decide : 0 < B),
        Nat.div_eq_of_lt hb,Nat.zero_add]
  rw [digit_top,h i hi,step i hi,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hb]

def allowance (t g j : Nat) := digit (clean (OddCoverSum21.select t g)) j

structure Entry where
  tag : Nat
  g : Nat
  aux : Nat
  key : Nat
  amounts : List Nat

def cap (coupled : Bool) (e : Entry) :=
  if coupled then allowance e.tag e.g e.aux * ones 280
  else clean (OddCoverSum21.select e.tag e.g ||| e.aux)

def test (c : Bool) (e : Entry) : Bool :=
  (e.amounts.length == (if c then 4 else 13)) &&
  (if c then decide (e.aux < 140) else true) && paid (cap c e) e.amounts

def Valid (c : Bool) (e : Entry) : Prop :=
  e.amounts.length = (if c then 4 else 13) ∧
  if c then e.aux < 140 ∧ ∀ j < 280, bill e.amounts j ≤ allowance e.tag e.g e.aux
  else ∀ j < 140, digit e.aux j = 0 → bill e.amounts j ≤ allowance e.tag e.g j

theorem sound (c : Bool) (e : Entry) (h : test c e = true) : Valid c e := by
  simp only [test,Bool.and_eq_true,beq_iff_eq] at h
  refine ⟨h.1.1,?_⟩
  have u := paid_ok (cap c e) e.amounts h.2
  cases c with
  | true =>
    have hx : e.aux < 140 := by simpa using h.1.2
    refine ⟨hx,fun j hj => ?_⟩
    have v := u j hj
    change bill e.amounts j ≤ digit (allowance e.tag e.g e.aux * ones 280) j at v
    unfold allowance at v
    rw [broadcast _ _ (clean_ok _ _ (by omega : e.aux < 280)) hj] at v
    exact v
  | false =>
    intro j hj hz
    have v := u j (by omega)
    change bill e.amounts j ≤ digit (clean (OddCoverSum21.select e.tag e.g ||| e.aux)) j at v
    rw [clean,da,dor,hz,Nat.or_zero] at v
    unfold allowance clean
    rw [da]
    exact v

theorem block (c : Bool) (xs : List Entry) (h : xs.all (test c) = true) :
    ∀ e ∈ xs, Valid c e :=
  fun e he => sound c e (List.all_eq_true.mp h e he)

def repeatCol (x : Nat) := x * (ones 140 / ones 28)
def repeatRow (x : Nat) := x * ones 28

end OddCoverReplay24
#print axioms OddCoverReplay24.block

namespace OddCoverReplay24
theorem combine {c : Bool} {xs : List Entry} {ys : List (List Entry)}
    (hx : ∀ e ∈ xs, Valid c e) (hy : ∀ z ∈ ys, ∀ e ∈ z, Valid c e) :
    ∀ z ∈ (xs::ys), ∀ e ∈ z, Valid c e := by
  intro z hz
  rcases List.mem_cons.mp hz with e|h
  · exact e.symm ▸ hx
  · exact hy z h
end OddCoverReplay24
