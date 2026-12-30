import Attach14
import Compact14

/-! A conditioned entry pays for a fixed positive fraction of the plane.
The estimate uses the same scales as the region, independent of the cost. -/
namespace OddCoverShape
open Finset OddCoverLive OddCoverMixed OddCoverReserve OddCoverAnalytic OddCoverQuantitative
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000

variable {n a b s : ℕ} {d t : Table n} {F : Frame} {e : Entry} {row : ℕ}

theorem Region.coeff_sum (R : Region F d t a b) :
    ∑ i, R.coeff i = 15 * ((3:ℝ)^a * 5^b) := by
  have h := R.weighted (fun _ => 1)
  simp only [mul_one,R.probability] at h
  rw [h,cellArea,pow_succ,pow_succ]
  ring

theorem Region.table_floor (R : Region F d t a b) (h : R.toSite.Matches s e)
    (hv : Valid e row) (hr : row ∈ OddCoverAudit.rows) (X Y : Grid → Fin 5) :
    125 * (3^a * 5^b : ℝ) ≤
    reserve a b s (window a b s d t F) (R.mix s (tableRule h hv X Y)) := by
  rw [R.reserve_table h hv X Y]
  have hsum := sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left (OddCoverGap.uniform hr i).2.1 (R.coeff_nn i)
  rw [← sum_mul, R.coeff_sum] at hsum
  linarith only [hsum]

lemma Region.discrete (R : Region F d t a b) (s : ℕ) (W : Rule) :
    Discrete (R.mix s W) (window a b s d t F) :=
  fun p _ => ⟨W.x (F.loc p),W.y (F.loc p),rfl,rfl⟩

def Region.bill (R : Region F d t a b) (s : ℕ) (W : Rule) :=
  ∑ p ∈ window a b s d t F, marginalBill (normalize (R.mix s W)) d t p

def Region.paid (R : Region F d t a b) (h : R.toSite.Matches s e)
    (hv : Valid e row) : Prop :=
  ∃ X Y, R.bill s (tableRule h hv X Y) ≤ ∑ k, R.coeff k * amount row k

theorem Region.of_paid (R : Region F d t a b) (hc : Clean d t F)
    (h : R.toSite.Matches s e) (hv : Valid e row) (hr : row ∈ OddCoverAudit.rows)
    (hu : R.paid h hv) : Nonempty (Spatial d t a b) := by
  obtain ⟨X,Y,ht⟩ := hu
  have hx := R.table_floor h hv hr X Y
  have hh : (0:ℝ) ≤ 3^a * 5^b := by positivity
  exact ⟨⟨s,window a b s d t F,R.mix s (tableRule h hv X Y),prepared_window a b s hc,
    R.discrete s _,row,hr,R.coeff,R.coeff_nn,ht,(R.reserve_table h hv X Y).ge,
    (mul_le_mul_of_nonneg_right (by norm_num : (100:ℝ) ≤ 125) hh).trans hx⟩⟩

end
end OddCoverShape
#print axioms OddCoverShape.Region.coeff_sum
#print axioms OddCoverShape.Region.table_floor
#print axioms OddCoverShape.Region.of_paid
