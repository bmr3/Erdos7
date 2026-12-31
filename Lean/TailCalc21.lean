import TailData21
import Vector17
namespace OddCoverTails21
open OddCoverPacked OddCoverVectors
set_option maxHeartbeats 20000000
set_option maxRecDepth 22000
set_option Elab.async false

def field (s : Nat) (x y z : Bool) (k : Nat) :=
  geo s (6*(!x).toNat + 12*(!y).toNat + 24*(!z).toNat + k)

def valid (s : Nat) (x y z : Bool) (k : Nat) :=
  let w := field s x y z k
  (w &&& fill 63 == w) && dominates w (geo s k) &&
    (x || spread 28 5 0 w == w) && (y || spread 7 4 0 w == w) && (z || spread 1 7 0 w == w)

def masks (s : Nat) :=
  [false,true].all fun x => [false,true].all fun y => [false,true].all fun z =>
    (List.range 6).all (valid s x y z)

def affine (s u v : Nat) (x y z : Bool) :=
  let f := field s x y z
  f (if u = 1 then if v = 1 then 0 else 1 else if v = 1 then 2 else 3) +
    (u-2)*f 4 + (v-2)*f 5 + fill ((u+1)*(v+1))

def mixN (n : Nat) (f : Bool → Nat) := f true + n*f false
def project (s u v : Nat) :=
  mixN u fun x => mixN v fun y => mixN v fun z => affine s u v x y z
def denom (i j : Nat) := (i+2)*((j+2)*((j+2)*(3^(i+2)*5^(j+2))))
def cap (d : Nat) := 2^(54-d.log2)-1
def layer (s i j : Nat) :=
  let d := denom i j
  let w := fees s (8*i+j)
  decide (0 < d ∧ cap d ≤ 2^54 ∧ d*cap d < Half) &&
    (w &&& fill (cap d) == w) &&
    dominates (d*w) (1729570368*project s (i+1) (j+1))

def test (s : Nat) := masks s &&
  (List.range 11).all fun i => (List.range 8).all (layer s i)
theorem ok0 : test 0 = true := by decide +kernel
theorem ok1 : test 1 = true := by decide +kernel
theorem ok2 : test 2 = true := by decide +kernel
theorem ok3 : test 3 = true := by decide +kernel
theorem ok4 : test 4 = true := by decide +kernel
theorem ok5 : test 5 = true := by decide +kernel
theorem ok6 : test 6 = true := by decide +kernel
theorem ok7 : test 7 = true := by decide +kernel
theorem ok8 : test 8 = true := by decide +kernel
theorem ok9 : test 9 = true := by decide +kernel
theorem ok10 : test 10 = true := by decide +kernel
theorem ok11 : test 11 = true := by decide +kernel
end OddCoverTails21
