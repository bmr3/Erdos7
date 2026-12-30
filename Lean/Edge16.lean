import BaseInteger16

/-! A single integer ceiling covers the two geometric tails and the
common sum of tariffs. Both stage-zero and conditioned witnesses use
the same expression. -/
namespace OddCoverCoarse
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverGroups OddCoverTail OddCoverInteger
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 6500

def edgeNum (n U V : ℕ) :=
  (8*n + 239 + 42*U)*5^V + (8*n + 239 + 76*V)*3^U

def edgeDen (U V : ℕ) := 8*3^U*5^V

def tailBill (n U V M : ℕ) := up (M * edgeNum n U V) (edgeDen U V)

lemma edgeDen_pos (U V : ℕ) : 0 < edgeDen U V := by
  unfold edgeDen
  positivity

theorem edge_eq (n U V : ℕ) :
    edgeTail n U V = (edgeNum n U V:ℝ) / edgeDen U V := by
  simp only [edgeTail,width,edgeNum,edgeDen,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    div_pow,one_pow]
  field_simp
  ring

lemma edge_nonneg (n U V : ℕ) : 0 ≤ edgeTail n U V := by
  rw [edge_eq]
  positivity

theorem tailBill_bound (n U V M : ℕ) :
    (M:ℝ) * edgeTail n U V ≤ (tailBill n U V M : ℝ) := by
  rw [edge_eq,← mul_div_assoc,← Nat.cast_mul,
    div_le_iff₀ (Nat.cast_pos.mpr (edgeDen_pos U V)),mul_comm (tailBill n U V M:ℝ),
    ← Nat.cast_mul]
  exact Nat.cast_le.mpr (up_le _ _ (edgeDen_pos U V))

theorem tailBill_le {F : Frame} {W : Rule} {D M : ℕ}
    (h : D * slopeAll F W ≤ (M:ℝ)) (U V : ℕ) :
    (D:ℝ) * (slopeAll F W * edgeTail F.active.card U V) ≤
      (tailBill F.active.card U V M:ℝ) := by
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right h (edge_nonneg _ _ _)).trans (tailBill_bound _ _ _ _)

end
end OddCoverCoarse
#print axioms OddCoverCoarse.tailBill_le
