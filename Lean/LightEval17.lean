import Formula17
import Nonzero16

/-! Direct kernel evaluation at all nonzero entries of the light book.
The list and its mask interpretation come from Nonzero16. No external
rational evaluator is used in the proof. -/
namespace OddCoverLight
open Finset OddCoverSlots OddCoverShape OddCoverInteger
noncomputable section
set_option maxHeartbeats 10000000
set_option maxRecDepth 23000

def result (x : Index16) : Fr :=
  let v := lightVec x.1
  let p := primeAt (lastIdx v)
  times (make p (p-1)) (partN v x.2.1 (x.2.2.val+1))

def accepted (x : Index16) :=
  check (result x) (lightBook (pairMask x.1) x.2.1 x.2.2)

end
end OddCoverLight
