import EdgeBound23
import EdgePass23

/-! The first two fields of Initial21, with the original quantifiers. -/
namespace OddCoverEdgeBound23
open OddCoverCorners21 OddCoverPacked
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 25000
attribute [local irreducible] banks groups17

theorem lowRows : ∀ g ∈ groups17, ∀ x, (pieces g).rows x ≤ rowCap g x := by
  intro g hg x
  rw [groups_eq] at hg
  exact (rows g x).trans_eq (OddCoverEdge23.all_rows g hg x)

theorem lowCols : ∀ g ∈ groups17, ∀ y, (pieces g).cols y ≤ colCap g y := by
  intro g hg y
  rw [groups_eq] at hg
  exact (cols g y).trans_eq (OddCoverEdge23.all_cols g hg y)

end
end OddCoverEdgeBound23
#check OddCoverEdgeBound23.lowRows
#check OddCoverEdgeBound23.lowCols
#print axioms OddCoverEdgeBound23.lowRows
#print axioms OddCoverEdgeBound23.lowCols
