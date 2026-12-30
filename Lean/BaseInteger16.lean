import Scale16
import Weighted16

/-! The unconditioned coarse table can be evaluated entirely on integers,
provided that the 41 arrays dominate their intended scalar tariffs. -/
namespace OddCoverCoarse
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverGroups OddCoverClip OddCoverSlots
open OddCoverInteger
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 6500
variable {F : Frame} {a : ℝ} {L : Grid → Tariff} {P : Price} {D : ℕ}

def rawShort (F : Frame) (U V : ℕ) (P : Price) (q : Quad) (r : Places) :=
  ∑ u ∈ range U, ∑ v ∈ range V, OddCoverInteger.first
    (leadingSite F r) 0 (vertexCode r) P q u v

def rawPeak (F : Frame) (U V : ℕ) (P : Price) (r : Places) :=
  univ.sup (fun q : Quad => rawShort F U V P q r)

lemma raw_short_le (h : Major F (scaledTariff a L) P D) (U V : ℕ) (q : Quad) (r : Places) :
    D * (a * baseShort F U V L q r) ≤ (rawShort F U V P q r:ℝ) := by
  simp only [baseShort,rawShort,mul_sum,Nat.cast_sum]
  refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
  exact (mul_le_mul_of_nonneg_left (base_scale F (a:=a) L q r u v) (Nat.cast_nonneg D)).trans
    (h.first_le (leadingSite F r) 0 (vertexCode r) q u v)

lemma raw_peak_le (h : Major F (scaledTariff a L) P D) (U V : ℕ) (r : Places) :
    D * (a * basePeak F U V L r) ≤ (rawPeak F U V P r:ℝ) := by
  obtain ⟨q,hq,eq⟩ := exists_mem_eq_sup' (univ_nonempty : (univ : Finset Quad).Nonempty)
    (fun q => baseShort F U V L q r)
  unfold basePeak
  rw [eq]
  exact (raw_short_le h U V q r).trans (Nat.cast_le.mpr (le_sup (f:=fun q => rawShort F U V P q r) hq))

structure PriceArrays where
  low : Price
  high : Price
  rest : Profile15 → Price

structure GoodArrays (F : Frame) (W : Rule) (A : PriceArrays) (D : ℕ) : Prop where
  low : Major F (scaledTariff (6/7) (firstTariff W)) A.low D
  high : Major F (scaledTariff (1/7) (firstTariff W)) A.high D
  rest : ∀ r, Major F (scaledTariff 1 (fullPrice W r)) (A.rest r) D

def rawPrior (F : Frame) (U V : ℕ) (A : PriceArrays) (j : Quad) (r : Places) (tail : ℕ) :=
  rawShort F U V A.low j r + rawPeak F U V A.high r +
    (∑ b, rawPeak F U V (A.rest b) r) + tail

def slopeAll (F : Frame) (W : Rule) :=
  slope F (firstTariff W) + ∑ b, slope F (fullPrice W b)

theorem raw_prior_le {W : Rule} {A : PriceArrays} (h : GoodArrays F W A D)
    (U V : ℕ) (j : Quad) (r : Places) (tail : ℕ)
    (ht : D * (slopeAll F W * edgeTail F.active.card U V) ≤ (tail:ℝ)) :
    D * basePrior F U V W j r ≤ (rawPrior F U V A j r tail:ℝ) := by
  have hb (b : Profile15) :
      D * basePeak F U V (fullPrice W b) r ≤ (rawPeak F U V (A.rest b) r:ℝ) := by
    simpa only [one_mul] using raw_peak_le (h.rest b) U V r
  have hle := add_le_add (add_le_add (add_le_add (raw_short_le h.low U V j r)
    (raw_peak_le h.high U V r)) (sum_le_sum (s:=univ) (fun b _ => hb b))) ht
  simp only [rawPrior,Nat.cast_add,Nat.cast_sum]
  refine le_trans (le_of_eq ?_) hle
  simp only [basePrior,sum_add_distrib,slopeAll,← sum_mul,← mul_sum]
  ring

end
end OddCoverCoarse
#print axioms OddCoverCoarse.raw_prior_le
