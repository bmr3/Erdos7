import Packed17

/-! Exact maxima of a list of 140 ratios. The words contain a cost and
a reserve at each vertex. Two witnesses select a critical ratio and a
minimum reserve. No order on the other 139 values is assumed. -/
namespace OddCoverVectors
open OddCoverPacked
set_option maxRecDepth 13000
set_option maxHeartbeats 2500000

structure Field where
  key : Nat
  lower : Nat
  upper : Nat
deriving DecidableEq

structure Entry where
  info : Field
  witnesses : Nat
  packed : Nat

def cost (z : Nat) := (z >>> 21) &&& fill (2^37-1)
def funds (z : Nat) := z &&& fill (2^21-1)

def dominates (x y : Nat) :=
  decide (y ≤ x + fill Half) && (((x + fill Half - y) &&& fill Half) == fill Half)

def controls (a r u b : Nat) :=
  (a &&& fill (2^37-1) == a) && (r &&& fill (2^21-1) == r) &&
  decide (u < 2^30 ∧ 800000 ≤ b ∧ b < 2^21) &&
  dominates (u*r) (120000*a) && dominates r (fill b)

def verify (e : Entry) :=
  let a := cost e.packed
  let r := funds e.packed
  let u := e.info.upper
  let b := e.info.lower
  let i := e.witnesses%140
  let j := e.witnesses/140
  controls a r u b &&
    decide (j < 140 ∧ slot r j = b ∧ (u-1) * slot r i < 120000 * slot a i)

end OddCoverVectors
