import Interior21
namespace OddCoverPrefix21.Corner
open OddCoverShape OddCoverGroups OddCoverInteger OddCoverAxes
set_option maxHeartbeats 5000000
set_option maxRecDepth 22000
set_option Elab.async false
noncomputable section
def weight (F : Frame) (l p : Cube) (z : Grid) :=
  let c := F.block z
  (4-((if l.1 = z.1 then 2 else 0) + (if p.1 = z.1 then 1 else 0))) *
  (16-((if l.2.1 = z.2 then 4 else 0) + (if l.2.2 = c then 4 else 0) +
    (if p.2.1 = z.2 then 1 else 0) + (if p.2.2 = c then 1 else 0)))

def units (F : Frame) (q : Quad) (l p : Cube) :=
  let w := weight F l p
  total (cellsOf F) (fun z => w z*(q.score F z-1)) +
    tableMax (cellsOf F) (touch F w q)

def check (k t : ℕ) :=
  (List.range 140).all fun j =>
    units (frame16 (k/39200)) (decodeQ16 (k/140%280)) (decodeV16 (k%140)) (decodeV16 j) ==
      (t >>> (10*j)) &&& 1023
def hot (F : Frame) (q : Quad) :=
  (cellsOf F).filter fun z => 0 < q.score F z
def support (F : Frame) (q : Quad) :=
  (cellsOf F).filter fun z => 1 < q.score F z
def fast (F : Frame) (q : Quad) (l p : Cube) :=
  total (support F q) (fun z => weight F l p z * (q.score F z - 1)) +
    tableMax (hot F q) (weight F l p)
def test (k t : ℕ) :=
  (List.range 140).all fun j =>
    fast (frame16 (k/39200)) (decodeQ16 (k/140%280)) (decodeV16 (k%140)) (decodeV16 j) ==
      (t >>> (10*j)) &&& 1023
