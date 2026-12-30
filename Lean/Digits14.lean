import Packed13
import Branch13

/-! Scalar decoding of the packed reserve identities. -/
namespace OddCoverReserve
open OddCoverWords OddCoverTerminal
set_option maxHeartbeats 700000
set_option Elab.async false
set_option maxRecDepth 12288

abbrev B : Nat := 1208925819614629174706176

def pack (b : Nat) : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => f 0 + b * pack b n (fun i => f (i+1))

lemma pack_step (b n : Nat) (f : Nat → Nat) : pack b (n+1) f = f 0 + b * pack b n (fun i => f (i+1)) := by rw [pack]

lemma pack_ext {n b : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i = g i) :
    pack b n f = pack b n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [pack, pack, h _ (Nat.succ_pos _), ih (f:=fun i => f (i+1)) (g:=fun i => g (i+1))
      (fun i hi => h _ (Nat.succ_lt_succ hi))]

lemma pack_add (b n : Nat) (f g : Nat → Nat) :
    pack b n (fun i => f i + g i) = pack b n f + pack b n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [pack,pack_step b _ f,pack_step b _ g,
      ih (fun i => f (i+1)) (fun i => g (i+1)), Nat.mul_add, Nat.add_add_add_comm]

lemma pack_mul (b n : Nat) (f : Nat → Nat) (a : Nat) :
    pack b n (fun i => f i * a) = pack b n f * a := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack,pack_step b _ f,ih (fun i => f (i+1)),Nat.add_mul,Nat.mul_assoc]

lemma pack_zero (b n : Nat) : pack b n (fun _ => 0) = 0 := by
  induction n <;> simp_all [pack]

lemma pack_chunk (b m n : Nat) (f : Nat → Nat) :
    pack b (m+n) f = pack b m f + b^m * pack b n (fun i => f (m+i)) := by
  induction m generalizing f with
  | zero => simp [pack]
  | succ m ih =>
    rw [Nat.succ_add,pack, pack_step b _ f,ih (fun i => f (i+1)),
      Nat.mul_add, ← Nat.add_assoc, ← Nat.mul_assoc, ← Nat.pow_succ']
    simp only [Nat.succ_add,Nat.succ_eq_add_one]

attribute [local irreducible] pack
lemma pack_tensor (n : Nat) (f g : Nat → Nat) :
    pack (B^28) n f * pack B 28 g = pack B (28*n) (fun i => f (i/28)*g (i%28)) := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih =>
    rw [Nat.mul_succ, Nat.add_comm (28*n), pack_chunk B 28 (28*n), pack_step (B^28) n f, Nat.add_mul,
      Nat.mul_assoc, ih (fun i => f (i+1))]
    apply congrArg₂ Nat.add
    · rw [Nat.mul_comm, ← pack_mul]
      apply pack_ext
      intro i hi
      rw [Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi, Nat.mul_comm]
    · apply congrArg (fun x => B^28 * x)
      apply pack_ext
      intro i _
      rw [Nat.add_div_left i (by decide : 0 < 28), Nat.add_mod_left]

lemma pack_inj (n : Nat) (f g : Nat → Nat)
    (hf : ∀ i, i < n → f i < B) (hg : ∀ i, i < n → g i < B)
    (he : pack B n f = pack B n g) :
    ∀ i, i < n → f i = g i := by
  induction n generalizing f g with
  | zero => simp
  | succ n ih =>
    rw [pack_step,pack_step] at he
    have h0 := congrArg (fun a => a%B) he
    simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (hf 0 (Nat.succ_pos n)),
      Nat.mod_eq_of_lt (hg 0 (Nat.succ_pos n))] at h0
    rw [h0] at he
    have h1 := Nat.eq_of_mul_eq_mul_left (by decide : 0 < B) (Nat.add_left_cancel he)
    rintro (_|j) hj
    · exact h0
    · exact ih _ _ (fun i hi => hf (i+1) (Nat.succ_lt_succ hi))
        (fun i hi => hg (i+1) (Nat.succ_lt_succ hi)) h1 _ (Nat.lt_of_succ_lt_succ hj)

lemma ones140 : ones 1 140 = pack B 140 (fun _ => 1) := by decide +kernel

lemma pack_const (a : Nat) : ones 1 140 * a = pack B 140 (fun _ => a) := by
  rw [ones140,← pack_mul]
  simp only [Nat.one_mul]

lemma asMask (n z : Nat) :
    ((z >>> 48) &&& pack B n (fun _ => 4294967295)) =
      pack B n (fun i => funds (readAt i z)) := by
  induction n generalizing z with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack_step,pack_step B n (fun i => funds (readAt i z))]
    let a := z >>> 48
    let c := pack B n (fun _ => 4294967295)
    have hlow : ((a &&& (4294967295 + B*c)) % B) = funds z := by
      rw [show B = 2^80 by decide,Nat.and_mod_two_pow, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by decide : 4294967295 < 2^80),
        show 4294967295 = 2^32-1 by decide, Nat.and_two_pow_sub_one_eq_mod,
        Nat.mod_mod_of_dvd _ (by decide : 2^32 ∣ 2^80)]
      simp only [a,Nat.shiftRight_eq_div_pow,funds]
    have hhigh : (a &&& (4294967295 + B*c)) / B = (nextWord z >>> 48) &&& c := by
      rw [show B = 2^80 by decide,Nat.and_div_two_pow,
        Nat.add_mul_div_left _ _ (by decide : 0 < 2^80),
        Nat.div_eq_of_lt (by decide : 4294967295 < 2^80), Nat.zero_add]
      simp only [a,Nat.shiftRight_eq_div_pow,nextWord,Nat.div_div_eq_div_mul]
    change a &&& (4294967295+B*c) = funds z + B * pack B n (fun i => funds (readAt i (nextWord z)))
    rw [← ih,← hhigh,← hlow,Nat.mod_add_div]

lemma planeDigit_eq (z : Nat) :
    planeDigit z = pack B 140 (fun i => funds (readAt i z)) := by
  rw [planeDigit,pack_const,asMask]

end OddCoverReserve
#print axioms OddCoverReserve.planeDigit_eq
#print axioms OddCoverReserve.pack_tensor
