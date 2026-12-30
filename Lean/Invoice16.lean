import Envelope16
import Edge16
namespace OddCoverInteger
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverGroups OddCoverCoarse OddCoverSlots
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 7000
variable {F : Frame} {W : Rule} {A : PriceArrays} {D M : ℕ}

def higher (S : Site F) (s U V : ℕ) (k : Fin 140) (P : Price) (l : Option Quad) :=
  let m := peakN S s U V k P
  match l with
  | none => m
  | some z => creditCost m (cap S s U V k P z)

def billN (S : Site F) (s U V : ℕ) (k : Fin 140) (A : PriceArrays)
    (M : ℕ) (j : Quad) (l : Option Quad) :=
  cap S s U V k A.low j + higher S s U V k A.high l +
    (∑ r, peakN S s U V k (A.rest r)) + tailBill F.active.card U V M

lemma higher_le (h : GoodArrays F W A D) (S : Site F) (s U V : ℕ) (k : Fin 140)
    (l : Quad) (o : Option Quad) (ho : o = some l ∨ o = none) :
    D * (6/49 * short S s U V k (firstTariff W) l +
         1/49 * shortPeak S s U V k (firstTariff W)) ≤
      (higher S s U V k A.high o:ℝ) := by
  rcases ho with rfl | rfl
  · exact high_le h.high S s U V k l
  · have h1 := cap_le h.high (by norm_num) S s U V k l
    have h2 := peakN_le h.high (by norm_num) S s U V k
    have h3 : (cap S s U V k A.high l:ℝ) ≤ (peakN S s U V k A.high:ℝ) :=
      Nat.cast_le.mpr (le_sup (f:=cap S s U V k A.high) (mem_univ l))
    simp only [higher]
    linarith only [h1,h2,h3]

theorem billN_le (h : GoodArrays F W A D) (hm : D * slopeAll F W ≤ (M:ℝ))
    (S : Site F) (s U V : ℕ) (k : Fin 140)
    (j l : Quad) (o : Option Quad) (ho : o = some l ∨ o = none) :
    D * fullCost S s U V W j l k ≤ (billN S s U V k A M j o : ℝ) := by
  have hb (r : Profile15) :
      D * shortPeak S s U V k (fullPrice W r) ≤ (peakN S s U V k (A.rest r):ℝ) := by
    simpa only [one_mul] using peakN_le (h.rest r) zero_le_one S s U V k
  have hi := add_le_add (add_le_add (add_le_add (cap_le h.low (by norm_num) S s U V k j)
    (higher_le h S s U V k l o ho)) (sum_le_sum (s:=univ) (fun r _ => hb r))) (tailBill_le hm U V)
  simp only [billN,Nat.cast_add,Nat.cast_sum]
  refine le_trans (le_of_eq ?_) hi
  simp only [fullCost,firstPeaks,sum_add_distrib,slopeAll,← sum_mul,← mul_sum]
  ring

end
end OddCoverInteger
#print axioms OddCoverInteger.billN_le
