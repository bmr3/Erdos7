import BaseData17

/-! Check the immediately preceding integer as well. The data are
the same as for testWord, including the vertex and choice of table. -/
namespace OddCoverPacked

def lowerTest (w : Nat) : Bool :=
  let z := w % 262144
  !(check (costWord (z/140*2+w/262144000000000%2)) (fuelWord (z/39200))
    (w/262144%1000000000-1) (z%140))

def lowerScan : Nat → Nat → Bool
  | 0,_ => true
  | m+1,z => lowerTest (z%524288000000000) && lowerScan m (z/524288000000000)

def lowerVerify : List (Nat × Nat) → Bool
  | [] => true
  | (m,z)::xs => lowerScan m z && lowerVerify xs

end OddCoverPacked
