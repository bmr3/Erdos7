import Batch27

namespace Exact27
open OddCoverShape OddCoverGroups OddCoverRows18 OddCoverInteger OddCoverReplay24
open OddCoverReplay25
set_option maxRecDepth 60000
set_option maxHeartbeats 1500000
set_option Elab.async false

def ceiling (D : Caps) (b : Fin 2) (i q x l : Nat) :=
  up (OddCoverBatch21.slot (cap D b q x) (39*l+i)) (denX (ux q l) * denY (vy q l))
def border (D : Caps) (b : Fin 2) (i j : Nat) : Nat → Nat
  | 0 => ceiling D b i 0 j 0
  | 1 => ceiling D b i 14 (j%28) 0
  | u+2 => ceiling D b i 1 (j%28) u
def acc (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => acc f n + f n
def vertical (D : Caps) (b : Fin 2) (i x : Nat) :=
  acc (ceiling D b i 2 x) 8 + acc (fun u => acc (ceiling D b i (u+3) 0) 8) 11

def link (D : Caps) (e : Entry) (b : Fin 2) :=
  let i := plane e.tag
  let v := ((List.range 5).map (vertical D b i)).toArray
  let y := ((List.range 28).map fun j =>
    ((List.range 11).map fun u => border D b i j (u+1)).toArray).toArray
  let fields := e.amounts.map clean
  decide (i < 39) &&
    (List.range 140).all fun j =>
      decide (border D b i j 0 ≤ digit ((fields[0]?).getD 0) j) &&
      decide ((v[(decodeV16 j).1.val]?).getD 0 ≤ digit ((fields[12]?).getD 0) j) &&
      (List.range 11).all fun u =>
        decide ((((y[j%28]?).getD #[])[u]?).getD 0 ≤ digit ((fields[u+1]?).getD 0) j)

def packedLink (z : Nat × Caps) :=
  IndependentData.all fun xs => xs.all fun e => if e.g == z.1 then
    (List.finRange 2).all (fun b => e.key != b.val || link z.2 e b)
  else true
end Exact27
