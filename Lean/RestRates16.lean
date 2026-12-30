import MixRates16
import FirstRates16

/-! One comparison for each of the 3 × 2 × 16 coefficients of a continuation
profile suffices for every weight and every allowed pair of scores. -/
namespace OddCoverInteger
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverGroups OddCoverSlots OddCoverCoarse
  OddCoverAnalytic
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 6500
variable {F : Frame} {W : Rule} {w : Weights16} {I : Finset (Fin 3)} {z : Grid}
    {C : Rates} {r : Profile15}

lemma Accuracy.rate (h : Accuracy r C) (hw : WeightMatch F W w)
    (hz : z ∈ F.active) (i : Fin 16) (k : Fin 3) :
    1000000000 *
      (mix W z k * factor7 k (W.x z).val (W.y z).val false * baseAt r false i +
       mix W z k * factor7 k (W.x z).val (W.y z).val true * baseAt r true i) ≤
       ((C.prices W w z).num k i:ℝ) / (C.prices W w z).den k := by
  let d := denom7 k
  let m := multiplier7 k (W.x z) (W.y z)
  have hd : (0:ℝ) < d := Nat.cast_pos.mpr (dpos k)
  have he := add_le_add
    (mul_le_mul_of_nonneg_right (h k false i) (Nat.cast_nonneg (α:=ℝ) m))
    (mul_le_mul_of_nonneg_right (h k true i) (Nat.cast_nonneg (α:=ℝ) d))
  have HH := mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α:=ℝ) (w z k))
  simp only [Rates.prices,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,mix,hw z hz k,
    factor7,gamma_eq,Bool.false_eq_true,if_false,if_true]
  rw [le_div_iff₀ (mul_pos hd (by norm_num : (0:ℝ) < 1000))]
  apply le_trans _ HH
  simp only [fraction7,if_true,Bool.false_eq_true,if_false]
  have hu := (sub_pos.mpr (universal_small k)).ne'
  dsimp only [m,d] at *
  exact le_of_eq (by field_simp)

theorem Accuracy.atomic (h : Accuracy r C) (hw : WeightMatch F W w)
    (hi : UsesKnobs F w I) :
    AtomBound F (fullPrice W r) 1 1000000000 (C.bound I) (C.prices W w) := by
  refine ⟨?_,fun z hz => C.bound_mass W w z I (hw.cap hz) (hi z hz)⟩
  intro z hz i
  rw [one_mul,decomposeAt]
  simp only [share,sum_mul,Hinges.coeff]
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [Fintype.sum_bool,add_comm]
  exact h.rate hw hz i k

abbrev TableRates := Profile15 → Rates

def priceTable (W : Rule) (w : Weights16) (T : TableRates) : PriceArrays :=
  ⟨firstPrice false w,firstPrice true w, fun r z => ((T r).prices W w z).cost⟩

def massTable (T : TableRates) (I : Finset (Fin 3)) :=
  firstMass false I + firstMass true I + ∑ r, (T r).bound I

theorem WeightMatch.table {T : TableRates} (hw : WeightMatch F W w)
    (hi : UsesKnobs F w I) (ha : ∀ r, Accuracy r (T r)) :
    GoodArrays F W (priceTable W w T) 1000000000 ∧
    ArrayCaps F (priceTable W w T) (massTable T I) := by
  have hl := hw.first_sound hi false
  have hh := hw.first_sound hi true
  have hr (r : Profile15) :=
    ((ha r).atomic hw hi).sound (full_pos W r) (support_full W r) zero_le_one
  exact ⟨⟨hl.1,hh.1,fun r => (hr r).1⟩,
    firstMass false I,firstMass true I,fun r => (T r).bound I,
    le_rfl,hl.2,hh.2,fun r => (hr r).2⟩

end
end OddCoverInteger
#print axioms OddCoverInteger.Accuracy.atomic
#print axioms OddCoverInteger.WeightMatch.table
