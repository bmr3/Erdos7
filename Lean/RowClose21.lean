import RowExact21
import RowRunStep21

/-! The only remaining independently maximized layers have vertical
depth zero. All tables include the branch index. -/
namespace OddCoverBatch21
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverGroups OddCoverSlots
  OddCoverCoarse OddCoverInteger OddCoverSummary OddCoverPacked OddCoverBits20
  OddCoverRows18 OddCoverRows19 OddCoverAxes
open scoped Classical
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
open OddCoverClosure20 OddCoverFree21
attribute [local irreducible] price tag rowOffer result rowResult valid maps18 plain19 selected20

theorem rows_exact {r : Profile15} {g w : ℕ} (hw : (g,w) ∈ plans19 r)
    (b : Fin 2) (x : Row) :
    (cut 1 11 8 (reachLayer r g w b)).rows x = slot (rowResult g b.val x.val) (tag r) := by
  apply rows_of_check hw
  unfold plans19 at hw
  split at hw
  · exact List.all_eq_true.mp rowPlain _ hw
  · exact List.all_eq_true.mp rowMapped _ hw

theorem columns_iff (A : Budget) : Separate A ↔ Columns A := by
  rw [split_iff]
  have he (r : Profile15) (z : ℕ × ℕ) (hz : z ∈ plans19 r) (b : Fin 2) (p : Places) :
      edges r z.1 z.2 b p = lastColumn r z.1 z.2 b p := by
    simp only [edges,lastColumn,rows_exact (g:=z.1) (w:=z.2) hz]
  constructor
  · intro h r z hz x hx y hy hn b
    rw [← he r z hz]
    exact h r z hz x hx y hy hn b
  · intro h r z hz x hx y hy hn b
    rw [he r z hz]
    exact h r z hz x hx y hy hn b

end
end OddCoverBatch21
#print axioms OddCoverBatch21.rows_exact
#print axioms OddCoverBatch21.columns_iff
