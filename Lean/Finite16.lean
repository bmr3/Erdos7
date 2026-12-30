import Gate16
import Convex16

/-! The integer table is only required at loads 0 through 199. Beyond this
window, a positive tariff on a ramp is bounded by its value at the
constant one times the load. This supplies an extension valid at every
load, with a global linear upper bound on each of the 41 arrays. -/
namespace OddCoverCoarse
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverGroups OddCoverSlots OddCoverInteger
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 6500
variable {F : Frame} {A : PriceArrays} {D M : ℕ} {W : Rule}
    {L : Grid → Tariff} {a : ℝ} {P : Price} {B : ℕ}

structure SlopeCaps16 where
  low : ℕ
  high : ℕ
  rest : Profile15 → ℕ

variable {b : SlopeCaps16}

def extendPrice16 (P : Price) (B : ℕ) : Price :=
  fun z n => if n < 200 then P z n else B*n

@[simp] lemma extendPrice16_lt (P : Price) (B : ℕ) (z : Grid) {n : ℕ} (hn : n < 200) :
    extendPrice16 P B z n = P z n := if_pos hn

def extendArrays16 (A : PriceArrays) (b : SlopeCaps16) : PriceArrays :=
  ⟨extendPrice16 A.low b.low, extendPrice16 A.high b.high,
    fun r => extendPrice16 (A.rest r) (b.rest r)⟩

structure PriceWindow16 (F : Frame) (L : Grid → Tariff) (a : ℝ)
    (P : Price) (D B : ℕ) : Prop where
  window : ∀ z ∈ F.active, ∀ n : ℕ, n < 200 →
    (D:ℝ) * (a * L z (ramp n)) ≤ (P z n : ℝ) ∧ P z n ≤ B*n
  slope : ∀ z ∈ F.active, (D:ℝ) * (a * L z (fun _ => 1)) ≤ (B:ℝ)

lemma PriceWindow16.major (h : PriceWindow16 F L a P D B) (hL : ∀ z, Positive (L z))
    (ha : 0 ≤ a) : Major F (scaledTariff a L) (extendPrice16 P B) D := by
  refine to_major L hL a ha ?_
  intro z hz n
  by_cases hn : n < 200
  · rw [extendPrice16_lt _ _ _ hn]
    exact (h.window z hz n hn).1
  rw [extendPrice16,if_neg hn,Nat.cast_mul]
  have he := (hL z).slope_bound n (Nat.cast_nonneg n)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he ha)
    (Nat.cast_nonneg D)).trans ?_
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (h.slope z hz) (Nat.cast_nonneg n)

lemma PriceWindow16.cap (h : PriceWindow16 F L a P D B) :
    PriceCap F (extendPrice16 P B) B := by
  intro z hz n
  by_cases hn : n < 200
  · rw [extendPrice16_lt _ _ _ hn]
    exact (h.window z hz n hn).2
  rw [extendPrice16,if_neg hn]

structure FiniteArrays16 (F : Frame) (W : Rule) (A : PriceArrays) (b : SlopeCaps16)
    (D M : ℕ) : Prop where
  total : b.low + b.high + (∑ r, b.rest r) ≤ M
  low : PriceWindow16 F (firstTariff W) (6/7) A.low D b.low
  high : PriceWindow16 F (firstTariff W) (1/7) A.high D b.high
  rest : ∀ r, PriceWindow16 F (fullPrice W r) 1 (A.rest r) D (b.rest r)

theorem FiniteArrays16.sound (h : FiniteArrays16 F W A b D M) :
    GoodArrays F W (extendArrays16 A b) D ∧ ArrayCaps F (extendArrays16 A b) M := by
  exact ⟨⟨h.low.major (first_pos W) (by norm_num),h.high.major (first_pos W) (by norm_num),
    fun r => (h.rest r).major (full_pos W r) zero_le_one⟩,
    b.low,b.high,b.rest,h.total,h.low.cap,h.high.cap,fun r => (h.rest r).cap⟩

end
end OddCoverCoarse
#print axioms OddCoverCoarse.FiniteArrays16.sound
