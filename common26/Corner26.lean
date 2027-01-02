import Patterns26
import LocalMax25
import PartOrigins25

namespace CommonCorner26
open OddCoverReplay24 OddCoverReplay25 OddCoverShape OddCoverGroups OddCoverInteger
open OddCoverRows18 OddCoverSymmetry25 Local25 Finset
noncomputable section
set_option maxRecDepth 40000
set_option maxHeartbeats 1500000
set_option Elab.async false

def mask (b : Fin 2) (z : Grid) := patterns (20*b.val + 4*z.1.val + z.2.val)
def mix (m : Five) (f : ℕ → ℕ) :=
  f 1*m.a + f 2*m.b + f 3*m.c + f 4*m.d + f 5*m.e
abbrev K : Nat := 1099511627775
def below (f : ℕ → ℕ) :=
  decide (f 1 ≤ K) && decide (f 2 ≤ K) && decide (f 3 ≤ K) &&
  decide (f 4 ≤ K) && decide (f 5 ≤ K) && decide (f 6 ≤ K)

def info (e : Entry) (z : Grid) :=
  let m := mask (frame16 (e.g/560)).b z
  let f := primary e.tag e.g e.key 0 0 z
  (below f,mix m f,mix m (fun n => f (n+1)))
abbrev L : Nat := 4503599627370495
def lim (x y : Nat) :=
  let d := y-x
  decide (x ≤ y) && ((d &&& (ones 280*L)) == d)
def verify (xs : List (Bool × Nat × Nat)) (D : Nat) :=
  let s := (xs.map (fun r => r.2.1)).sum
  decide (xs.length ≤ 20) && xs.all Prod.fst && lim s D &&
    xs.all fun r => lim r.2.2 (r.2.1 + (D-s))
def check (e : Entry) :=
  verify ((cells25 e.g).map (info e)) (120*clean ((e.amounts[0]?).getD 0))
end
end CommonCorner26
