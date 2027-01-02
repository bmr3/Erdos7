import AllZero26
import Initial26

namespace LocalBridge26
open Finset OddCoverReplay24 OddCoverReplay25 OddCoverShape OddCoverGroups OddCoverInteger
open OddCoverRows18 OddCoverSymmetry25 OddCoverCols20 OddCoverBridge26 OddCoverSlots
open Gather26
noncomputable section
open scoped Classical
set_option maxHeartbeats 6000000
set_option maxRecDepth 50000
set_option Elab.async false
attribute [local irreducible] OddCoverBatch21.price OddCoverSum21.select frame16 IndependentData

theorem split_zero {xs : List Entry} (hx : xs ∈ IndependentData)
    {e : Entry} (he : e ∈ xs) (hg : e.g = 0)
    {j : ℕ} (hj : j < 140) {b : Fin 2} (hb : e.key = b.val) :
    SplitPieces e j b := by
  obtain ⟨i,c,rfl⟩ := Zero26.locate hx he hg
  have h := readings.moved c i
  simp only [verifyTransfer,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at h
  have hc : c = b := Fin.ext (h.1.1.1.2.symm.trans hb)
  subst b
  exact pieces all_vertical all_horizontal readings j hj c i

theorem zero_budget {r : Profile15} {w : ℕ} (hw : (0,w) ∈ plans19 r)
    (p : Places) (b : Fin 2) :
    branchBill 0 (rate 0 (lane (slotIndex r)) p) b ≤ OddCoverSum21.budget r 0 p := by
  have hall (q : Places) : branchBill 0 (rate 0 (lane (slotIndex r)) q) b ≤
      allowance (code r) 0 (address q) := by
    have h := zero_paid _ (on_plan hw) (address q) (address_lt q) b
    rwa [primary,source,decode_address] at h
  rw [pay_eq]
  unfold budgetAt
  apply Finset.le_inf'
  intro q _
  split
  · next he =>
    obtain ⟨T,hT⟩ := normalize_action 0 q
    have ht := T.branch_eq (lane (slotIndex r)) q b
    rw [hT,he] at ht
    rw [← ht]
    exact hall q
  · exact hall p

theorem zero_mark {r : Profile15} {w : ℕ} (hw : (0,w) ∈ plans19 r)
    (p : Places) (q : Quad) :
    markedBill 0 (rate 0 (lane (slotIndex r)) p) q ≤ OddCoverSum21.budget r 0 p :=
  (marked_le_branch _ _ q).trans (zero_budget hw p q.1)

theorem zero_initial {r : Profile15} {w : ℕ} (hw : (0,w) ∈ plans19 r)
    (p : Places) (b : Fin 2) (q : Quad) :
    (OddCoverAxes.cut 1 11 8 (cached 0 (initialTable r 0) q)).eval p ≤ OddCoverSum21.budget r 0 p ∧
    (OddCoverAxes.cut 1 11 8 (restricted 0 (initialTable r 0) (keptAt 0 w) b)).eval p ≤
      OddCoverSum21.budget r 0 p :=
  ⟨(cache_le (charges_initial r 0) q p).trans (zero_mark hw p q),
    (kept_le (charges_initial r 0) (keptAt 0 w) b p).trans (zero_budget hw p b)⟩

end
end LocalBridge26
#print axioms LocalBridge26.split_zero
#print axioms LocalBridge26.zero_budget
#print axioms LocalBridge26.zero_initial
