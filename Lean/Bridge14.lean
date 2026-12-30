import Quantitative14
import RowGap14

/-! Quantitative use of the audited rows. A witness controls the actual
marginal bill and needs no correspondence between row and layout beyond
the inequalities below. The universal existence of witnesses is open. -/
namespace OddCoverQuantitative
open Finset OddCoverLive OddCoverMixed OddCoverMargin OddCoverIntegral OddCoverAnalytic
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 5500
variable {n : ℕ} {d t : Table n} {a b : ℕ}

structure Spatial (d t : Table n) (a b : ℕ) where
  s : ℕ
  U : Finset Point
  m : Mix
  ready : Prepared d t a b s U
  discrete : Discrete m U
  row : ℕ
  belongs : row ∈ OddCoverAudit.rows
  scale : Fin 140 → ℝ
  nonneg : ∀ i, 0 ≤ scale i
  upper : (∑ z ∈ U, marginalBill (normalize m) d t z) ≤ ∑ i, scale i * amount row i
  lower : (∑ i, scale i * supportMass row i) ≤ reserve a b s U m
  floor : 100 * (3^a * 5^b : ℝ) ≤ reserve a b s U m

theorem Spatial.relative (R : Spatial d t a b) :
    (∑ z ∈ R.U, marginalBill (normalize R.m) d t z) ≤
      (49999999 / 50000000) * reserve a b R.s R.U R.m := by
  refine R.upper.trans (le_trans ?_ (mul_le_mul_of_nonneg_left R.lower (by norm_num)))
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (OddCoverGap.uniform R.belongs i).2.2.2 (R.nonneg i)

theorem Spatial.test (R : Spatial d t a b) (hi : Function.Injective d)
    (ha : ∀ k, d k 0 ≤ a+3) (hb : ∀ k, d k 1 ≤ b+2) :
    size (a+3) (b+2) * (1 / 703125000) <
      ∑ z ∈ box (a+3) (b+2), best d t z := by
  have h := aggregate_gap a b R.s R.U R.m hi ha hb R.ready R.discrete
  have he : size (a+3) (b+2) = 675 * (3^a * 5^b : ℝ) := by
    unfold size
    rw [pow_add,pow_add]
    ring
  rw [he]
  change _ < ∑ z ∈ plane a b, best d t z
  linarith only [h,R.relative,R.floor]

def SpatialTest (H : Height) (a b : ℕ) : Prop :=
  ∀ P : Positions H, Nonempty (Spatial (depths H) (anchors H P) a b)

theorem full_of_spatial {H : Height} (ha : H 0 = a+3) (hb : H 1 = b+2)
    (h : SpatialTest H a b) : FullTest H (1 / 703125000) := by
  intro P
  obtain ⟨R⟩ := h P
  unfold OddCoverMargin.score
  rw [ha,hb]
  exact R.test (inj_depths H) (fun i => (bounded H i 0).trans_eq ha)
    (fun i => (bounded H i 1).trans_eq hb)

theorem goal_of_spatial (h : SpatialTest fine 26 18) : Goal13 := by
  intro P
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by norm_num : (1:ℝ)/5000000000000 ≤ 1/703125000)
    (by unfold size; positivity)) (full_of_spatial rfl rfl h P)

end
end OddCoverQuantitative
#print axioms OddCoverQuantitative.Spatial.test
#print axioms OddCoverQuantitative.goal_of_spatial
