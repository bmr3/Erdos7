import ToInitial27
import SparseInitial26
namespace History27
open Finset OddCoverShape OddCoverGroups OddCoverSlots OddCoverCoarse OddCoverInteger
open OddCoverSummary OddCoverPacked OddCoverRows18 OddCoverClosure20 OddCoverClosure23
open OddCoverReplay24 OddCoverReplay25 OddCoverBridge26 OddCoverSymmetry25
open scoped Classical
set_option maxHeartbeats 8000000
set_option maxRecDepth 60000
set_option Elab.async false

def subtotal (g b x i : ℕ) := OddCoverBatch21.slot (OddCoverBatch21.rowResult g b x) i +
  OddCoverBatch21.slot (OddCoverBatch21.result g b) i

def verified (e : Entry) :=
  let i := plane e.tag
  let data := clean ((e.amounts[12]?).getD 0)
  (List.finRange 5).all fun y =>
    let c := subtotal e.g e.key y.val i
    (List.finRange 5).all fun x =>
      !(twins19 e.g x y) || (List.range 28).all fun k =>
        decide (c ≤ digit data (28*x.val+k))

theorem every : IndependentData.all (fun xs => xs.all verified) = true := by native_decide
end History27
#print axioms History27.every
