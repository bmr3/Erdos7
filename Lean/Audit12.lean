import EarlyRows12
import ProjectionRows12
import TerminalRows12
import Ordinary0Rows12
import Ordinary1Rows12
import Ordinary2Rows12
import Ordinary3Rows12
import Ordinary4Rows12
import FromRows12

/-! The checker proves all lane inequalities. Its input is data.
The connection from arbitrary layouts to these rows is still an explicit hypothesis. -/
namespace OddCoverAudit
open OddCoverMixed OddCoverWords OddCoverBridge Finset

def rows := EarlyRows12.data ++ ProjectionRows12.data ++ TerminalRows12.data ++ Ordinary0Rows12.data ++ Ordinary1Rows12.data ++ Ordinary2Rows12.data ++ Ordinary3Rows12.data ++ Ordinary4Rows12.data

theorem valid : rows.all (check 140) = true := by
  simp only [rows, List.all_append, EarlyRows12.valid, ProjectionRows12.valid, TerminalRows12.valid, Ordinary0Rows12.valid, Ordinary1Rows12.valid, Ordinary2Rows12.valid, Ordinary3Rows12.valid, Ordinary4Rows12.valid, Bool.and_self]

theorem count : rows.length * 140 = 282660 := by
  simp only [rows, List.length_append, EarlyRows12.size, ProjectionRows12.size, TerminalRows12.size, Ordinary0Rows12.size, Ordinary1Rows12.size, Ordinary2Rows12.size, Ordinary3Rows12.size, Ordinary4Rows12.size]

theorem strict {z : ℕ} (hz : z ∈ rows) (i : Fin 140) :
    120000 * bill (readAt i.val z) < 1000000000 * funds (readAt i.val z) :=
  checked (List.all_eq_true.mp valid _ hz) i.isLt

/-- Conditional on the remaining analytic and geometric realization. -/
theorem rank_ten_of_realization (h : CoversLayouts rows)
    {L : ℕ} {a : Fin L → ℤ} {m : Fin L → ℕ} (c : Cover a m) :
    10 ≤ (univ.lcm m).primeFactors.card :=
  from_rows valid h c

end OddCoverAudit
#print axioms OddCoverAudit.count
#print axioms OddCoverAudit.strict
#print axioms OddCoverAudit.rank_ten_of_realization
#check OddCoverAudit.rank_ten_of_realization
