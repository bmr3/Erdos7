import Masks17

/-! The three coordinates can be fixed independently in one packed word. -/
namespace OddCoverPacked
set_option maxHeartbeats 1500000
set_option maxRecDepth 7500

lemma copy_bit (s y n i j : ℕ) :
    (slot (copy s y n) i).testBit j = true ↔
      ∃ k < n, s*k ≤ i ∧ (slot y (i-s*k)).testBit j = true := by
  induction n generalizing i with
  | zero => simp [copy,slot_eq,top]
  | succ n ih =>
    rw [copy,slot_or,slot_left,Nat.testBit_or,Bool.or_eq_true]
    by_cases hs : s ≤ i
    · rw [if_pos hs,ih]
      constructor
      · rintro (h|⟨k,hk,hb,h⟩)
        · exact ⟨0,by omega,by simp,by simpa using h⟩
        · refine ⟨k+1,by omega,by rw [Nat.mul_succ];omega,?_⟩
          rwa [Nat.mul_succ,show i-(s*k+s) = i-s-s*k by omega]
      · rintro ⟨k,hk,hb,h⟩
        cases k with
        | zero => exact Or.inl (by simpa using h)
        | succ k =>
          rw [Nat.mul_succ] at hb h
          exact Or.inr ⟨k,by omega,by omega,by rwa [show i-s-s*k=i-(s*k+s) by omega]⟩
    · rw [if_neg hs]
      constructor
      · rintro (h|h)
        · exact ⟨0,by omega,by simp,by simpa using h⟩
        · simp at h
      · rintro ⟨k,hk,hb,h⟩
        cases k with
        | zero => exact Or.inl (by simpa using h)
        | succ k => rw [Nat.mul_succ] at hb;omega

def replaceAt (s d a i : ℕ) := i-s*(i/s%d)+s*a

lemma slot_spread {s d : ℕ} (h : Axis s d) (a x : ℕ) {i : ℕ} (hi : i < 140) :
    slot (spread s d a x) i = slot x (replaceAt s d a i) := by
  apply Nat.eq_of_testBit_eq
  intro j
  apply Bool.eq_iff_iff.mpr
  rw [spread,copy_bit]
  constructor
  · rintro ⟨k,hk,hb,he⟩
    rw [slot_shifted h hi hk hb] at he
    split at he
    · next ht => rw [ht] at he;exact he
    · simp at he
  · intro hx
    have hh : s*(i/s%d) ≤ i := by
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
    have hk : i/s%d < d := Nat.mod_lt _ (by unfold Axis at h;omega)
    exact ⟨_,hk,hh,by rw [slot_shifted h hi hk hh,if_pos rfl];exact hx⟩

lemma replace_lt {s d a i : ℕ} (h : Axis s d) (ha : a < d) (hi : i < 140) :
    replaceAt s d a i < 140 := by
  unfold replaceAt
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

def Bounded (x t : ℕ) := ∀ i < 140, slot x i < t

lemma slot_bcast {s d a i x m t : ℕ} (h : Axis s d) (ha : a < d)
    (hx : Bounded x t) (ht : (m+1)*t ≤ B) (hi : i < 140) :
    slot (bcast s d a m x) i = m*slot x (replaceAt s d a i) + slot x i := by
  rw [bcast, affine,slot_spread h a x hi]
  intro j hj
  have h' : j < 140 := by omega
  rw [slot_spread h a x h']
  have hb := hx _ (replace_lt h ha h')
  rw [Nat.succ_mul] at ht
  exact lt_of_lt_of_le (Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left m hb.le) (hx _ h')) ht

lemma Bounded.bcast {s d a x m t : ℕ} (hx : Bounded x t) (h : Axis s d)
    (ha : a < d) (ht : (m+1)*t ≤ B) : Bounded (OddCoverPacked.bcast s d a m x) ((m+1)*t) := by
  intro i hi
  rw [slot_bcast h ha hx ht hi,Nat.succ_mul]
  exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left m (hx _ (replace_lt h ha hi)).le) (hx _ hi)

end OddCoverPacked
#print axioms OddCoverPacked.slot_bcast
