import Mixture14
import Cache17

/-! Numerical calculator for bounding a hinge using four marginals.
The formulas for the two numerator and denominator pairs below are
bridged to the integer layers in PeakBound17. -/
namespace OddCoverAxes
open Finset OddCoverShape OddCoverLive
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000

abbrev Weight := Grid → ℕ

structure Marginals where
  row : ℕ
  col : ℕ
  block : ℕ
  cell : ℕ

def Marginals.bound (B : Marginals) (u v : ℕ) :=
  (u+1)*B.row + v*B.col + (v+1)*B.block + B.block + (u+1)*(v+1)*B.cell

def onRow (i : Row) (w : Weight) (z : Grid) := if i = z.1 then w z else 0
def onCol (i : Col) (w : Weight) (z : Grid) := if i = z.2 then w z else 0
def onBlock (F : Frame) (i : Block) (w : Weight) (z : Grid) :=
  if i = F.block z then w z else 0

def total (s : List Grid) (f : Weight) := s.foldr (fun z n => f z + n) 0

def marg (b : Fin 2) (l : List Grid) (w : Weight) : Marginals where
  row := line fun i => total l (onRow i w)
  col := line fun i => total l (onCol i w)
  block := line (n:=7) fun i =>
    total l (fun z => if i = blockNumber b (branch z.1,z.2) then w z else 0)
  cell := tableMax l w

def topX (x : ℕ) : ℕ → ℕ
  | 0 => 4-x
  | 1 => 4
  | _+2 => 2

def topY (y : ℕ) : ℕ → ℕ
  | 0 => 16-y
  | _+1 => 4

def bottomX : ℕ → ℕ
  | 0 => 6
  | 1 => 18
  | n+2 => 3^(n+3)

def bottomY : ℕ → ℕ
  | 0 => 20
  | n+1 => 5^(n+2)

def integerDen (u v : ℕ) := (u+1)*((v+1)*((v+1)*(bottomX u * bottomY v)))

def rounded (n d : ℕ) := (n+d-1)/d

def rowUnit (p : Cube) (z : Grid) := if p.1 = z.1 then 3 else 0
def colUnit (b : Fin 2) (p : Cube) (z : Grid) :=
  (if p.2.1 = z.2 then 5 else 0) +
  (if p.2.2 = blockNumber b (branch z.1,z.2) then 5 else 0)

def weightAt (b : Fin 2) (w : Weight) (u v : ℕ) (p : Cube) : Weight :=
  fun z => topX (rowUnit p z) u * topY (colUnit b p z) v * w z

def limitLayer (b : Fin 2) (l : List Grid) (w : Weight) : LayerTable :=
  fun u v p => rounded ((u+1)*((v+1)*((v+1)*(marg b l (weightAt b w u v p)).bound u v)))
    (integerDen u v)

def sliceTest (A B : Slices) : Bool :=
  ((List.finRange 5).all fun x =>
    A.rows x == B.rows x &&
    (List.finRange 4).all fun y =>
      (List.finRange 7).all fun z => A.corners (x,y,z) == B.corners (x,y,z)) &&
  ((List.finRange 4).all fun y =>
      (List.finRange 7).all fun z => A.cols (y,z) == B.cols (y,z)) &&
  (A.tail == B.tail)

theorem sliceTest_eq {A B : Slices} (h : sliceTest A B = true) (p : Cube) :
    A.eval p = B.eval p := by
  simp only [sliceTest,List.all_eq_true,Bool.and_eq_true,beq_iff_eq,List.mem_finRange,
    true_implies] at h
  obtain ⟨⟨hr,hc⟩,ht⟩ := h
  obtain ⟨x,y,z⟩ := p
  simp only [Slices.eval,(hr x).1,(hr x).2 y z,hc y z,ht]

structure Fields where
  b : Fin 2
  r : Row
  c : Col
  l : List Grid
  codeA : ℕ
  codeB : ℕ
  codeC : ℕ
  tail : ℕ

def unpack (w n : ℕ) := (w / 4294967296^n) % 4294967296

def Fields.totals (a : Fields) : Slices where
  corners p := unpack a.codeA (28*p.1.val + 7*p.2.1.val + p.2.2.val)
  rows x := unpack a.codeB x.val
  cols y := unpack a.codeC (7*y.1.val + y.2.val)
  tail := a.tail

def Fields.pass (a : Fields) : Prop :=
  cells a.b a.r a.c ⊆ a.l.toFinset ∧
  sliceTest (cut 1 11 8 (limitLayer a.b a.l (fun _ => 36032716))) a.totals = true

end
end OddCoverAxes
#print axioms OddCoverAxes.sliceTest_eq
