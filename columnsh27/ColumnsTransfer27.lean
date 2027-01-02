import HistoryColumns27
import Independent27
import Rank27

/-! At the exact budget of FinalSum21 both predicates hold independently.
This specializes to the obligation in Rank27, with no arbitrary budget. -/
namespace History27
open OddCoverReplay24 OddCoverReplay25 OddCoverBridge26 OddCoverClosure20
open OddCoverClosure23 OddCoverIntegration27
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 60000
set_option Elab.async false

theorem separate_of_split (H : CommonCorner26.Splits IndependentData) :
    Separate OddCoverSum21.budget := by
  have h : SplitOrigins :=
    fun xs hx e he j hj hz b hb => split_piece_bound (allIndependent xs hx e he)
      (H xs hx e he j hj hz b hb)
  rintro r ⟨g,w⟩ hw x hx y hy hn b
  have h0 := separate_jobs (P:=originalTable) h prices r (g,w) hw x hx y hy hn b
  exact h0

theorem columns : OddCoverBatch21.Columns OddCoverSum21.budget :=
  columns_of_split Exact27.paid

theorem separate : Separate OddCoverSum21.budget :=
  separate_of_split Exact27.paid

theorem columnsTransfer : ColumnsTransfer := ⟨fun _ => columns, fun _ => separate⟩

theorem splitOrigins : SplitOrigins :=
  fun xs hx e he j hj hz b hb => split_piece_bound (allIndependent xs hx e he)
    (Exact27.paid xs hx e he j hj hz b hb)

theorem initial (hi : InitialBills) : Initial23 :=
  to_initial23 hi splitOrigins columnsTransfer

end
end History27
#print axioms History27.columnsTransfer
#print axioms History27.initial
