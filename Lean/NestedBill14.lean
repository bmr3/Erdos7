import Cascade14
import Upper14

/-! One spatial inequality for all marginal charges at once. No data from
the external price computation appear in this comparison. -/
namespace OddCoverShape
open Finset OddCoverLive OddCoverMixed OddCoverAnalytic OddCoverReserve
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000
variable {n a b : ℕ} {d t : Table n} {F : Frame}

def Rule.rate (W : Rule) (z : Grid) (d : Table n) (w : Fin n → ℝ) :=
  ∑ i, W.w z i * (marginal7 d w (knob i) (knob_le i) (W.x z).val (W.y z).val /
    (1-universal (knob i)))

theorem rate_dom (R : Region F d t a b) (ha : 1 ≤ a) (s : ℕ) {z : Grid}
    (hz : z ∈ F.active) (hd : ∀ i, d i 0 ≤ a+3) (he : ∀ i, d i 1 ≤ b+2) (W : Rule) :
    Dom R s z
      (fun p => W.rate z d (weights d t p.1 p.2))
      (fun u v => W.rate z d (nestedWeights d t F z u v)) := by
  unfold Rule.rate
  refine Dom.sum _ fun i _ => Dom.mul (W.nn z i) (Dom.div (sub_nonneg.mpr (universal_small i).le) ?_)
  exact price_dom R ha s hz hd he (knob_le i)
    (by exact_mod_cast (show (W.x z).val ≤ 4 by omega))
    (by exact_mod_cast (show (W.y z).val ≤ 4 by omega))

def Region.vertexBill (R : Region F d t a b) (s : ℕ) (W : Rule) (k : Fin 140) :=
  ∑ z ∈ F.active, layerCharge R.toSite s z a b
    (fun u v => W.rate z d (nestedWeights d t F z u v)) k

theorem Region.bill_eq (R : Region F d t a b) (s : ℕ) (W : Rule) :
    R.bill s W = ∑ z ∈ F.active, R.cellCost s z
      (fun p => W.rate z d (weights d t p.1 p.2)) := by
  rw [Region.bill,window,sum_biUnion]
  · refine sum_congr rfl fun z hz => ?_
    unfold Region.cellCost
    refine sum_congr rfl fun p hp => ?_
    simp only [marginalBill,OddCoverAnalytic.normalize,Region.mix,F.loc_cell d t a b s z hp,Rule.rate,
      mul_sum,mul_assoc]
  · intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro p hi hj
    exact hij ((F.loc_cell d t a b s i hi).symm.trans (F.loc_cell d t a b s j hj))

theorem Region.bill_le_vertices (R : Region F d t a b) (ha : 1 ≤ a)
    (hd : ∀ i, d i 0 ≤ a+3) (he : ∀ i, d i 1 ≤ b+2) (s : ℕ) (W : Rule) :
    R.bill s W ≤ ∑ k, R.coeff k * R.vertexBill s W k := by
  rw [R.bill_eq]
  simp only [Region.vertexBill,mul_sum]
  conv_rhs => rw [sum_comm]
  exact sum_le_sum fun z hz => rate_dom R ha s hz hd he W

end
end OddCoverShape
#print axioms OddCoverShape.rate_dom
#print axioms OddCoverShape.Region.bill_eq
#print axioms OddCoverShape.Region.bill_le_vertices
