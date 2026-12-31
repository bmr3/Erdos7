import Closure21
import EdgeFinal23

/-! The ordinary and secondary continuations have the same status as in
revision 21. The initial low ledger no longer requires an edge premise. -/
namespace OddCoverClosure23
open Finset OddCoverMixed OddCoverClosure21 OddCoverClosure20
noncomputable section

structure Initial23 : Prop where
  common : Common OddCoverSum21.budget
  columns : OddCoverBatch21.Columns OddCoverSum21.budget

theorem initial21 (h : Initial23) : Initial21 :=
  ⟨OddCoverEdgeBound23.lowRows, OddCoverEdgeBound23.lowCols, h.common, h.columns⟩

theorem layouts23 (h : Initial23) (k : Later21) : CoversLayouts OddCoverAudit.rows :=
  layouts21 (initial21 h) k

theorem rank_ten23 (h : Initial23) (k : Later21)
    {L : ℕ} {a : Fin L → ℤ} {m : Fin L → ℕ} (c : OddCoverBridge.Cover a m) :
    10 ≤ (univ.lcm m).primeFactors.card :=
  rank_ten21 (initial21 h) k c

end
end OddCoverClosure23
#print axioms OddCoverClosure23.initial21
#print axioms OddCoverClosure23.layouts23
#print axioms OddCoverClosure23.rank_ten23
#check OddCoverClosure23.rank_ten23
