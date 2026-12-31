import HingeCache17
import Rules16
import ResCenter17
/-! Positive-positive layers of a stage-zero central first tariff.
For u,v positive the layer weight is constant across the active cells.
Evaluate a projected affine majorant at four base points and extend
it with the two maximal slopes of that same projection. -/
namespace OddCoverPrefix21
open Finset OddCoverLive OddCoverShape OddCoverGroups
  OddCoverInteger OddCoverCoarse OddCoverSummary OddCoverAxes
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option Elab.async false

def cellsOf (F : Frame) :=
  (List.finRange 5 ×ˢ List.finRange 4).filter fun z =>
    decide ((branch z.1,z.2) ≠ (F.b,0) ∧ z ≠ (F.r,F.c))

def intercept (F : Frame) (b : Fin 2) (r : Cube) :=
  total (cellsOf F) fun z => Quad.score (b,r) F z - 1
def xSlope (F : Frame) (r : Cube) :=
  total (cellsOf F) (onRow r.1 (fun _ => 1))
def ySlope (F : Frame) (r : Cube) :=
  total (cellsOf F) (onCol r.2.1 (fun _ => 1)) +
    total (cellsOf F) (onBlock F r.2.2 (fun _ => 1))
def affine (F : Frame) (b : Fin 2) (u v : ℕ) (r : Cube) :=
  intercept F b r + u*xSlope F r + v*ySlope F r

def address (q : Quad) := 140*q.1.val+28*q.2.1.val+7*q.2.2.1.val+q.2.2.2.val
def read (t : Nat) (q : Quad) := (t >>> (12*address q)) &&& 4095
def lin (t : Nat) (b : Fin 2) (u v : ℕ) (r : Cube) :=
  let h := read t (b,r)
  h%16 + u*(h/16%16) + v*(h/256)

def geoCheck (F : Frame) (t : Nat) (n m : Nat) :=
  (List.range m).all fun j =>
    let q := decodeQ16 (j+n)
    let h := read t q
    h%16 == intercept F q.1 q.2 && h/16%16 == xSlope F q.2 && h/256 == ySlope F q.2

def plane (t : Nat) (q : Quad) (x y z : Bool) (u v : Nat) :=
  let h := fun i j => filter3 (lin t q.1 i j) x y z q.2
  let a := if u = 1 then if v = 1 then h 1 1 else h 1 2
    else if v = 1 then h 2 1 else h 2 2
  a + (u-2)*filter3 (fun r => read t (q.1,r)/16%16) x y z q.2 +
    (v-2)*filter3 (fun r => read t (q.1,r)/256) x y z q.2 + (u+1)*(v+1)

def proj (t : Nat) (q : Quad) (u v : ℕ) :=
  joinN u fun x => joinN v fun y => joinN v fun z => plane t q x y z u v

def cost (t : Nat) (q : Quad) (rate : ℕ) :=
  sumN (fun i => sumN (fun j =>
    up (8*rate*proj t q (i+1) (j+1))
      ((i+2)*((j+2)*((j+2)*(3^(i+2)*5^(j+2)))))) 8) 11

def good (t : Nat) (F : Frame) := geoCheck F t 0 280 = true
def check (table : ℕ → ℕ) (item : ℕ × ℕ) :=
  cost (table (item.1/280)) (decodeQ16 (item.1%280)) 216196296 == item.2

end
end OddCoverPrefix21
