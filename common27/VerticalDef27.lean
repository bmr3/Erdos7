import ShadowProof26

/-! The layer u=0, v>0. The target row suffices. For the fixed mark,
column, block, or both can move, but the mark's row must stay fixed. -/
namespace Vertical27
open OddCoverShape OddCoverGroups OddCoverInteger OddCoverRows18 OddCoverAxes
open OddCoverBatch21 OddCoverSymmetry25 Finset Wide26
noncomputable section
set_option maxHeartbeats 4800000
set_option maxRecDepth 42000
set_option Elab.async false
abbrev Book := ℕ → Panel26.Book
def read (A : List ℕ) (i : ℕ) := (A[i]?).getD 0
def window (T : Book) (m t : ℕ) :=
  (List.range 8).all fun j =>
    let n := Panel26.arg 0 t (j+1)
    Panel26.slice (T m t).1 j == price m n &&
    Panel26.slice (T m t).2 j == price m (n+(j+2))
def correct (T : Book) := Masked26.weights.all fun m => (List.range 12).all (window T m)
def item (g : ℕ) (x : Row) (b : Fin 2) (T : Book) (s : Places) (z : Grid) : Triple :=
  (topX (if x = z.1 then 3 else 0) 0 * 4, T (mass g z.1 z.2) (Masked26.code g b s z))
structure Test where
  g : ℕ
  x : Row
  b : Fin 2
  r : Row
  point : List ℕ
  col : List ℕ
  block : List ℕ
  full : ℕ
  witness : Places
  cell : Grid
  low : ℕ

def mark (w : Test) (k : ℕ) : Places := (w.r,(decodeV16 k).2)
def upper (T : Book) (w : Test) (k : ℕ) :=
  let s := mark w k
  let D := read w.point k
  fits D && subok D (read w.col s.2.1.val) && subok D (read w.block s.2.2.val) &&
    subok D w.full && checkBill ((Local25.cells25 w.g).map (item w.g w.x w.b T s)) D
def lower (T : Book) (w : Test) :=
  let zs := Local25.cells25 w.g
  let f := item w.g w.x w.b T w.witness
  let ts := zs.map f
  let t := f w.cell
  decide zs.Nodup && decide (w.cell ∈ zs) && decide (ts.length ≤ 20) &&
    ts.all small && fits w.low &&
    subok (w.low + before t) ((ts.map before).sum + after t)
def good (T : Book) (w : Test) :=
  Masked26.valid w.g && lower T w && (List.range 28).all (upper T w)

def id (s : Places) := 7*s.2.1.val+s.2.2.val
def ceiling (w : Test) (s : Places) (v l : ℕ) :=
  slot (read w.point (id s)) l + v*slot (read w.col s.2.1.val) l +
    v*(slot (read w.block s.2.2.val) l + v*slot w.full l)
def saving (w : Test) (s : Places) (i j : ℕ) :=
  let v := j+1
  let l := 39*j+i
  ((v+1)*((v+1)*slot w.low l) - ceiling w s v l) / coarseDen 0 v

def total (w : Test) (s : Places) (i : ℕ) :=
  ((List.range 8).map (saving w s i)).sum
end
end Vertical27
