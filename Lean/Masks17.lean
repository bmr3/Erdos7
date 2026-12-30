import Lanes17
namespace OddCoverPacked

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

def checked (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => f n && checked f n

theorem checked_true {f : ℕ → Bool} {k : ℕ} (h : checked f k = true) {i : ℕ} (hi : i < k) :
    f i = true := by
  induction k with
  | zero => omega
  | succ n ih =>
    rw [checked,Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hlt
    · exact h.1
    · exact ih h.2 hlt

def fillCheck (d : ℕ) := checked (fun i => slot (fill d) i == d) 140

lemma fill_ok (d : ℕ) (h : fillCheck d = true) {i : ℕ} (hi : i < 140) :
    slot (fill d) i = d := eq_of_beq (checked_true h hi)

lemma slot_bias {i : ℕ} (hi : i < 140) : slot (fill Bias) i = Bias :=
  fill_ok _ (by decide +kernel) hi

lemma slot_half {i : ℕ} (hi : i < 140) : slot (fill Half) i = Half :=
  fill_ok _ (by decide +kernel) hi

lemma slot_extra {i : ℕ} (hi : i < 140) :
    slot (fill (Half-75*Bias)) i = Half-75*Bias :=
  fill_ok _ (by decide +kernel) hi

lemma slot_bound {d x i : ℕ} (hi : i < 140) (hc : fillCheck d = true)
    (h : x &&& fill d = x) : slot x i ≤ d := by
  have ht := congrArg (fun z => slot z i) h
  dsimp only at ht
  rw [slot_and,fill_ok _ hc hi] at ht
  exact ht ▸ (show slot x i &&& d ≤ d from Nat.and_le_right)

def Axis (s d : ℕ) := s = 28 ∧ d = 5 ∨ s = 7 ∧ d = 4 ∨ s = 1 ∧ d = 7

def laneMask (s d i : ℕ) := if i/s%d = 0 then B-1 else 0

def verifyMask (s d : ℕ) :=
  checked (fun i => slot (pattern s d) i == laneMask s d i) 140

lemma mask_ok {s d : ℕ} (h : Axis s d) : verifyMask s d = true := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel

lemma slot_mask {s d i : ℕ} (h : Axis s d) (hi : i < 140) :
    slot (pattern s d) i = laneMask s d i := eq_of_beq (checked_true (mask_ok h) hi)

lemma mask_shift {s d i k : ℕ} (h : Axis s d) (hk : k < d) (hi : s*k ≤ i) :
    ((i-s*k)/s%d = 0 ↔ k = i/s%d) := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

lemma slot_shifted {s d i k z a : ℕ}
    (h : Axis s d) (hi : i < 140) (hk : k < d) (hb : s*k ≤ i) :
    slot ((z >>> (64*(s*a))) &&& pattern s d) (i-s*k) =
      if k = i/s%d then slot z (i-s*k+s*a) else 0 := by
  rw [slot_and,slot_mask h (by omega),laneMask,slot_right]
  simp only [mask_shift h hk hb]
  split
  · rw [show B = 2^64 by decide,Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt (slot_lt ..)
  · exact Nat.and_zero _

end OddCoverPacked
#print axioms OddCoverPacked.mask_ok
