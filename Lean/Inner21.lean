import Routes20
import Reduced20
import Result21

namespace OddCoverBatch21
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverGroups OddCoverSlots
  OddCoverCoarse OddCoverInteger OddCoverSummary OddCoverPacked OddCoverBits20
  OddCoverRows18 OddCoverRows19 OddCoverAxes
open scoped Classical
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000

def idx (e f k a : ℕ) :=
  if a = 0 then 48 else 24*e+12*f+4*k+(if a = 35 then 0 else if a = 77 then 1 else if a = 119 then 2 else 3)

def grid := (List.finRange 5).flatMap fun i => (List.finRange 4).map fun c => (i,c)
def pattern (g : ℕ) (b : Fin 2) (s : Places) (z : Grid) :=
  idx (if b = branch z.1 then 1 else 0) (if s.1 = z.1 then 1 else 0)
    ((if s.2.1 = z.2 then 1 else 0) + (if s.2.2 = (frame16 (g/560)).block z then 1 else 0))
    (mass g z.1 z.2)

def maximum {α : Type} (l : List α) (f : α → ℕ) :=
  l.foldr (fun x n => laneMax (f x) n) 0

def score (g : ℕ) (b : Fin 2) (s : Places) :=
  let f := fun z => offer (pattern g b s z)
  (grid.map fun z => (f z).1).sum + maximum grid (fun z => (f z).2)

def marks (g w : ℕ) :=
  (kept w 0).flatMap fun i => (chosen g (sideOf g) (0,0)).map fun y => (i,y)

def optimum (g w : ℕ) (b : Fin 2) := maximum (marks g w) (score g b)

abbrev R : ℕ := 19342813113834066795298816
abbrev K : ℕ := 17592186044416
abbrev M : ℕ := 34359738368
def block (x k : ℕ) := (x >>> (128*(39*k))) &&& (units 39 * (B-1))
def round39 (x d : ℕ) :=
  (((R/d)*x + units 39 * (R-1)) >>> 84) &&& (units 39 * (K-1))

def weight (u : ℕ) := if u = 0 then 16 else 8
def level (x u v : ℕ) :=
  round39 (weight u * block x (8*u+v)) (denX (1+u)*denY (v+1))
def combine (x : ℕ) := sumN (fun u => sumN (level x u) 8) 11

def test (z : ℕ × ℕ) :=
  (combine (optimum z.1 z.2 0) == result z.1 0) &&
  (combine (optimum z.1 z.2 1) == result z.1 1)

end
end OddCoverBatch21
