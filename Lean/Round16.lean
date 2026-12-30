import MixRates16

/-! A rational upper estimate is stored as a numerator and one less than
the positive denominator. The offsets below are certified by Offset16. -/
namespace OddCoverInteger
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverGroups OddCoverSlots OddCoverCoarse
  OddCoverAnalytic
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 6500

def evalPair (q : ℕ × ℕ) : ℝ := (q.1:ℝ) / (q.2+1:ℕ)

def fracDen (k : Fin 3) := 35 - 7*k.val
def fracNum (k : Fin 3) (a : Bool) := if a then 6 else fracDen k - 6

lemma frac_pos (k : Fin 3) : 0 < fracDen k := by unfold fracDen;omega

lemma frac_eq (k : Fin 3) (a : Bool) :
    fraction7 k a = (fracNum k a:ℝ) / fracDen k := by
  cases a <;> fin_cases k <;> norm_num [fraction7,cap7,knob,fracNum,fracDen]

def rounded (q : ℕ × ℕ) (k : Fin 3) (a : Bool) :=
  up (1000000000 * fracNum k a * q.1 * Offsets.denominator k)
    (fracDen k * (q.2+1) * (Offsets.denominator k - Offsets.numerator k))

lemma round_le (q : ℕ × ℕ) (k : Fin 3) (a : Bool) {b : ℝ} (hb : b ≤ evalPair q) :
    1000000000 * (fraction7 k a * b) / (1-universal (knob k)) ≤ (rounded q k a:ℝ) := by
  have hp := frac_pos k
  have hs := Nat.sub_pos_of_lt (Offsets.smaller k)
  rw [frac_eq]
  refine le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (by positivity)) (by norm_num))
    (sub_nonneg.mpr (universal_small k).le)) ?_
  have hd : 0 < fracDen k * (q.2+1) * (Offsets.denominator k - Offsets.numerator k) :=
    Nat.mul_pos (Nat.mul_pos hp (Nat.succ_pos _)) hs
  let n := 1000000000 * fracNum k a * q.1 * Offsets.denominator k
  have hh : (n:ℝ) ≤ (↑(fracDen k * (q.2+1) * (Offsets.denominator k - Offsets.numerator k)) : ℝ)
      * (rounded q k a : ℝ) := by
    rw [← Nat.cast_mul]
    exact Nat.cast_le.mpr (up_le n _ hd)
  rw [Offsets.factor,evalPair]
  rw [mul_comm _ (rounded q k a:ℝ)] at hh
  refine le_trans ?_ ((div_le_iff₀ (Nat.cast_pos.mpr hd)).mpr hh)
  simp only [n,Nat.cast_mul,Nat.cast_ofNat]
  exact le_of_eq (by field_simp)

end
end OddCoverInteger
#print axioms OddCoverInteger.round_le
