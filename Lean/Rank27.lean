import ToInitial27
import CostsDefs27
import MiddleGap27

/-! The two routes use the exact historical types. In an isolated build
the dependencies on RowClose21, Closure20, Closure21 and Closure23 are
explicit arguments. The full-tree proof instantiates these arguments. -/
namespace OddCoverIntegration27
open Finset OddCoverPacked OddCoverClosure20 OddCoverClosure21 OddCoverClosure23
open OddCoverDirect20 OddCoverReplay25 OddCoverBridge26
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 50000
set_option Elab.async false

abbrev ColumnsTransfer :=
  Separate OddCoverSum21.budget ↔ OddCoverBatch21.Columns OddCoverSum21.budget

abbrev InitialTransfer := Initial23 → Costs20 proposed20

abbrev Rank20 := Costs20 proposed20 → Later20 →
  ∀ {L : ℕ} {a : Fin L → ℤ} {m : Fin L → ℕ}, OddCoverBridge.Cover a m →
    10 ≤ (univ.lcm m).primeFactors.card

abbrev Rank23 := Initial23 → Later21 →
  ∀ {L : ℕ} {a : Fin L → ℤ} {m : Fin L → ℕ}, OddCoverBridge.Cover a m →
    10 ≤ (univ.lcm m).primeFactors.card

theorem initial_and_later20 (hi : InitialBills) (hs : SplitOrigins) (hl : Stage26.Bills)
    (columns_iff : ColumnsTransfer) : Initial23 ∧ Later20 :=
  ⟨to_initial23 hi hs columns_iff, to_later20 hl⟩

/-- Exact direct bills bypass the extra prefix and corner estimates. -/
theorem rank_exact27 (hi : InitialBills) (hs : SplitOrigins) (hl : Stage26.Bills)
    (columns_iff : ColumnsTransfer) (initial_sound : InitialTransfer) (rank_ten20 : Rank20)
    {L : ℕ} {a : Fin L → ℤ} {m : Fin L → ℕ} (c : OddCoverBridge.Cover a m) :
    10 ≤ (univ.lcm m).primeFactors.card := by
  obtain ⟨h,k⟩ := initial_and_later20 hi hs hl columns_iff
  exact rank_ten20 (initial_sound h) k c

/-- Using the revision 23 endpoint itself requires the extra middle margin. -/
theorem rank_via23 (hi : InitialBills) (hs : SplitOrigins) (hl : Stage26.Bills)
    (hm : MiddleMargin) (columns_iff : ColumnsTransfer) (rank_ten23 : Rank23)
    {L : ℕ} {a : Fin L → ℤ} {m : Fin L → ℕ} (c : OddCoverBridge.Cover a m) :
    10 ≤ (univ.lcm m).primeFactors.card :=
  rank_ten23 (to_initial23 hi hs columns_iff) (to_later21 hl hm) c

end
end OddCoverIntegration27
#print axioms OddCoverIntegration27.initial_and_later20
#print axioms OddCoverIntegration27.rank_exact27
#print axioms OddCoverIntegration27.rank_via23
#check OddCoverIntegration27.rank_exact27
#check OddCoverIntegration27.rank_via23
