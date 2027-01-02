import Factor25
import AttachTight25

namespace OddDirect25
set_option maxHeartbeats 10000000
set_option maxRecDepth 40000
set_option Elab.async false

theorem tightGridPaid :
    gridSum tight + others tightRecord 39 ≤ costCap tightVector 39 := by
  rw [grid_eq tight (by decide +kernel) (by decide +kernel)]
  exact tightLinked

theorem tightGeometricPaid (coarse : Nat) :
    min coarse (geometric tight) + others tightRecord 39 ≤ costCap tightVector 39 := by
  rw [geometric_eq tight (by decide +kernel) (by decide +kernel)]
  exact Nat.le_trans (Nat.add_le_add_right (Nat.min_le_right _ _) _) tightLinked

end OddDirect25
#print axioms OddDirect25.tightGridPaid
#print axioms OddDirect25.tightGeometricPaid
