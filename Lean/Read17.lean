import Outer17
import AllVectors17
import Word12

/-! Lossless change of radix for the reserves already certified in the
word tables. Each reserve fits into a single output lane. -/
namespace OddCoverVectors
open OddCoverPacked
set_option maxHeartbeats 2000000

def loadFunds : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, z => OddCoverWords.funds z + B * loadFunds n (OddCoverWords.nextWord z)

lemma readFunds {i n : Nat} (hi : i < n) (z : Nat) :
    slot (loadFunds n z) i = OddCoverWords.funds (OddCoverWords.readAt i z) := by
  induction n generalizing i z with
  | zero => omega
  | succ n ih =>
    have h : OddCoverWords.funds z < B :=
      lt_trans (Nat.mod_lt _ (by decide : 0 < 4294967296)) (by decide)
    cases i with
    | zero =>
      rw [loadFunds,slot_eq,top_zero,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]
      rfl
    | succ i =>
      have step (x : Nat) : top x (i+1) = top (x / B) i := by
        simp only [top,Nat.div_div_eq_div_mul,pow_succ',Nat.mul_comm]
      rw [loadFunds,slot_eq,step,Nat.add_mul_div_left _ _ (by decide : 0 < B),
        Nat.div_eq_of_lt h,zero_add,← slot_eq,ih (Nat.lt_of_succ_lt_succ hi)]
      rfl

theorem Attained.apply {e : Entry} (he : Attained e) (i : Fin 140) {a r : ℕ}
    (ha : a ≤ slot (cost e.packed) i.val) (hr : slot (funds e.packed) i.val ≤ r) :
    e.info.lower ≤ r ∧ 120000*a ≤ e.info.upper*r := by
  have h := he.upper i.val i.isLt
  exact ⟨h.2.1.trans hr,(Nat.mul_le_mul_left _ ha).trans
    (h.2.2.trans (Nat.mul_le_mul_left _ hr))⟩

theorem Attained.sharp {e : Entry} (he : Attained e) (u : ℕ)
    (h : ∀ i < 140, 120000*slot (cost e.packed) i ≤ u*slot (funds e.packed) i) :
    e.info.upper ≤ u := by
  obtain ⟨i,hi,hlt⟩ := he.critical
  apply Nat.le_of_not_gt
  intro hh
  exact (not_lt_of_ge ((h i hi).trans (Nat.mul_le_mul_right _ (by omega)))) hlt

end OddCoverVectors
#print axioms OddCoverVectors.Attained.sharp
