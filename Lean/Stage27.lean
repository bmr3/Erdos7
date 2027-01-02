import First27
import Discount27
import Zipped27
import ColumnsTransfer27

/-! Initial23 has no remaining hypotheses. The direct and prefix routes
retain the exact open spatial comparisons. Original closure lemmas are
arguments in this isolated environment. -/
namespace Stage27
open OddCoverClosure23 OddCoverClosure21 OddCoverDirect20 OddCoverIntegration27 Finset
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 55000
set_option Elab.async false

theorem initial : Initial23 := History27.initial Exact27.initialBills

theorem bills (h : Later27.OpenSpatial) : Stage26.Bills :=
  Later27.zipped High27.paid h

theorem later20 (h : Later27.OpenSpatial) : Later20 := to_later20 (bills h)
theorem later21 (h : Later27.OpenSpatial) (hm : MiddleMargin) : Later21 :=
  to_later21 (bills h) hm

theorem rank20 (h : Later27.OpenSpatial) (hi : InitialTransfer) (rank_ten20 : Rank20)
    {L : ℕ} {a : Fin L → ℤ} {m : Fin L → ℕ} (c : OddCoverBridge.Cover a m) :
    10 ≤ (univ.lcm m).primeFactors.card :=
  rank_ten20 (hi initial) (later20 h) c

theorem rank23 (h : Later27.OpenSpatial) (hm : MiddleMargin) (rank_ten23 : Rank23)
    {L : ℕ} {a : Fin L → ℤ} {m : Fin L → ℕ} (c : OddCoverBridge.Cover a m) :
    10 ≤ (univ.lcm m).primeFactors.card :=
  rank_ten23 initial (later21 h hm) c
end
end Stage27

#print axioms Stage27.initial
#print axioms Stage27.bills
#print axioms Stage27.later20
#print axioms Stage27.later21
#print axioms Stage27.rank20
#print axioms Stage27.rank23
#check Stage27.initial
#check Stage27.rank23
