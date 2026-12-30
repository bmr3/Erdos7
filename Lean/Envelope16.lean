import Refine16
import BaseInteger16
/-! Both integer bounds apply to the full sum over layers. The second
one maximizes over the observed cell only after summation. -/
namespace OddCoverInteger
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverGroups OddCoverCoarse OddCoverSlots
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 6500
variable {F : Frame} {a : ℝ} {T : Grid → Tariff} {P : Price} {D : ℕ}

def firstSum (S : Site F) (s U V : ℕ) (k : Fin 140) (P : Price) (q : Quad) :=
  ∑ u ∈ range U, ∑ v ∈ range V, first S s k P q u v

def secondSum (S : Site F) (s U V : ℕ) (k : Fin 140) (P : Price) (q : Quad) :=
  F.active.sup (fun y => ∑ u ∈ range U, ∑ v ∈ range V, second S s k P q u v y)

def cap (S : Site F) (s U V : ℕ) (k : Fin 140) (P : Price) (q : Quad) :=
  min (firstSum S s U V k P q) (secondSum S s U V k P q)

def peakN (S : Site F) (s U V : ℕ) (k : Fin 140) (P : Price) :=
  univ.sup (cap S s U V k P)

lemma cap_le (h : Major F (scaledTariff a T) P D) (ha : 0 ≤ a)
    (S : Site F) (s U V : ℕ) (k : Fin 140) (q : Quad) :
    D * (a * short S s U V k T q) ≤ (cap S s U V k P q:ℝ) := by
  have hn := Nat.cast_nonneg (α:=ℝ) D
  refine (mul_le_mul_of_nonneg_left (short_scale S s U V k T q ha) hn).trans ?_
  unfold cap Site.shortBound
  rw [Nat.cast_min]
  refine le_min ((mul_le_mul_of_nonneg_left (min_le_left _ _) hn).trans ?_)
    ((mul_le_mul_of_nonneg_left (min_le_right _ _) hn).trans ?_)
  · simp only [firstSum,mul_sum,Nat.cast_sum]
    exact sum_le_sum fun u _ => sum_le_sum fun v _ => h.first_le S s k q u v
  · unfold secondSum
    refine sup_nat _ _ _ fun y hy => ?_
    simp only [mul_sum,Nat.cast_sum]
    exact sum_le_sum fun u _ => sum_le_sum fun v _ => h.second_le S s k q u v y hy

lemma peakN_le (h : Major F (scaledTariff a T) P D) (ha : 0 ≤ a)
    (S : Site F) (s U V : ℕ) (k : Fin 140) :
    D * (a * shortPeak S s U V k T) ≤ (peakN S s U V k P : ℝ) := by
  obtain ⟨q,hq,e⟩ := exists_mem_eq_sup' (univ_nonempty : (univ : Finset Quad).Nonempty)
    (short S s U V k T)
  unfold shortPeak
  rw [e]
  exact (cap_le h ha S s U V k q).trans
    (Nat.cast_le.mpr (le_sup (f:=cap S s U V k P) hq))

def creditCost (M z : ℕ) := M - (6 * (M-z))/7

lemma credit_le (M z : ℕ) (hz : z ≤ M) :
    6/7*(z:ℝ) + 1/7*(M:ℝ) ≤ (creditCost M z:ℝ) := by
  have hn : 6*z+M ≤ 7*creditCost M z := by unfold creditCost;omega
  have hr : 6*(z:ℝ) + M ≤ 7*(creditCost M z:ℝ) := by exact_mod_cast hn
  linarith only [hr]

lemma high_le (h : Major F (scaledTariff (1/7) T) P D)
    (S : Site F) (s U V : ℕ) (k : Fin 140) (l : Quad) :
    D * (6/49 * short S s U V k T l + 1/49 * shortPeak S s U V k T) ≤
      (creditCost (peakN S s U V k P) (cap S s U V k P l) : ℝ) := by
  have h1 := cap_le h (by norm_num) S s U V k l
  have h2 := peakN_le h (by norm_num) S s U V k
  refine le_trans ?_ (credit_le _ _ (le_sup (f:=cap S s U V k P) (mem_univ l)))
  linarith only [h1,h2]

end
end OddCoverInteger
#print axioms OddCoverInteger.cap_le
#print axioms OddCoverInteger.high_le
