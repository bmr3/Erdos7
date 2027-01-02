import Charges25Main17
import AllVectors17
import AttachMiddle25
import Tight25
namespace OddDirect25
open OddCoverPacked OddCoverTotals25 OddCoverVectors
set_option maxHeartbeats 20000000
set_option maxRecDepth 40000
set_option Elab.async false

def tightRecord := ticket rowsMain17 48
def tightVector := vector vectorMain 898

theorem tightMatch : addressCheck tight tightRecord tightVector := by
  unfold addressCheck
  decide +kernel

theorem tightLinked :
    secondSum tight + others tightRecord 39 ≤ costCap tightVector 39 := by
  have hc : lowCharge tightRecord 39 = 1989939193 := by decide +kernel
  have ht := tightMatch.2.2.2.2
  change lowCharge tightRecord 39 + others tightRecord 39 = costCap tightVector 39 at ht
  rw [← ht,hc]
  exact Nat.add_le_add_right tightPaid _

end OddDirect25
#print axioms OddDirect25.tightLinked
