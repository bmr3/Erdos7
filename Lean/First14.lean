import Conditioned14
import Floor14
import Early14

/-! Convert vertex-wise upper ratios into an actual early-stage test.
The row in ratio mode may have different maximizing inputs at its
different vertices. Its support field is used only as a denominator. -/
namespace OddCoverShape
open OddCoverWords Finset OddCoverLive OddCoverMixed OddCoverReserve OddCoverAnalytic OddCoverQuantitative
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000
variable {n a b : ℕ} {d t : Table n} {F : Frame} {row : ℕ}

def Frame.number (F : Frame) : Fin 6 :=
  ⟨F.shape,by unfold Frame.shape shapeNo; split_ifs <;> decide⟩

def Frame.early (F : Frame) (mode : Bool) :=
  (EarlyRows12.data[firstSlot F.number.val mode]?).getD 0

theorem Frame.early_mem (F : Frame) (mode : Bool) : F.early mode ∈ OddCoverAudit.rows := by
  obtain ⟨z,hz,hm,_⟩ := early_assignment F.number mode
  rw [Frame.early,hz,Option.getD_some]
  simp only [OddCoverAudit.rows,List.mem_append]
  exact .inl (.inl (.inl (.inl (.inl (.inl (.inl hm))))))

def Region.share (R : Region F d t a b) (W : Rule) (k : Fin 140) :=
  R.funds 0 W (vertexCode.symm k).1 (vertexCode.symm k).2

def Region.earlyScale (R : Region F d t a b) (W : Rule) (row : ℕ) (k : Fin 140) :=
  R.coeff k * R.share W k / supportMass row k

theorem Region.rescale (R : Region F d t a b) (W : Rule)
    (hr : row ∈ OddCoverAudit.rows) :
    ∑ k, R.earlyScale W row k * supportMass row k =
    reserve a b 0 (window a b 0 d t F) (R.mix 0 W) := by
  calc
    _ = ∑ k, R.coeff k * R.share W k := by
      refine sum_congr rfl fun k _ => div_mul_cancel₀ _ ?_
      exact (lt_of_lt_of_le (by norm_num : (0:ℝ) < 25/3) (OddCoverGap.uniform hr k).2.1).ne'
    _ = _ := by
      rw [R.weighted, R.reserve_eq]
      simp only [Region.share,Equiv.symm_apply_apply]

def Region.firstPaid (R : Region F d t a b) : Prop :=
  ∃ (mode : Bool) (W : Rule), (∀ z ∈ F.active, W.mass z = 1) ∧
    R.bill 0 W ≤ ∑ k, R.earlyScale W (F.early mode) k * amount (F.early mode) k

theorem Region.of_first (R : Region F d t a b) (hc : Clean d t F)
    (h : R.firstPaid) : Nonempty (Spatial d t a b) := by
  obtain ⟨mode,W,hw,hu⟩ := h
  have hr := F.early_mem mode
  have hn (i : Fin 140) : 0 ≤ R.earlyScale W (F.early mode) i :=
    div_nonneg (mul_nonneg (R.coeff_nn i)
      ((by norm_num : (0:ℝ) ≤ 20/3).trans (R.funds_floor W hw _ _)))
      ((by norm_num : (0:ℝ) ≤ 25/3).trans (OddCoverGap.uniform hr i).2.1)
  exact ⟨⟨0,window a b 0 d t F,R.mix 0 W,prepared_window a b 0 hc,
    R.discrete 0 W,_,hr,_,hn,hu,(R.rescale W hr).le,R.reserve_floor W hw⟩⟩

end
end OddCoverShape
#print axioms OddCoverShape.Region.rescale
#print axioms OddCoverShape.Region.of_first
