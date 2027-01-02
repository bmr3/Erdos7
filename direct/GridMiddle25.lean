import Factor25
import AttachMiddle25

namespace OddDirect25
set_option maxHeartbeats 10000000
set_option maxRecDepth 40000
set_option Elab.async false

theorem middleGridPaid :
    gridSum middle + others middleRecord 22 ≤ costCap middleVector 22 := by
  rw [grid_eq middle (by decide +kernel) (by decide +kernel)]
  exact middleLinked

theorem middleGeometricPaid (coarse : Nat) :
    min coarse (geometric middle) + others middleRecord 22 ≤ costCap middleVector 22 := by
  rw [geometric_eq middle (by decide +kernel) (by decide +kernel)]
  exact Nat.le_trans (Nat.add_le_add_right (Nat.min_le_right _ _) _) middleLinked

end OddDirect25
#print axioms OddDirect25.middleGridPaid
#print axioms OddDirect25.middleGeometricPaid
