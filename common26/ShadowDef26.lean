import EdgeWide26
import PanelProof26
namespace Masked26
open OddCoverShape OddCoverGroups OddCoverInteger OddCoverRows18 OddCoverAxes
open OddCoverBatch21 OddCoverSymmetry25 Finset EdgeWide26
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 40000
set_option Elab.async false
abbrev Book := ℕ → Panel26.Book
def weights : List ℕ := [0,35,77,119,154]
def checkPair (m a b k n v : ℕ) : Bool :=
  Local25.fits (price m n) && Local25.fits (price m v) &&
  a == k * price m n && b == k * price m v
def tab (T : Book) (m : ℕ) (t : ℕ) :=
  (List.range 12).all fun u =>
    let n := Panel26.arg u t 0
    checkPair m (Panel26.slice (T m t).1 u) (Panel26.slice (T m t).2 u)
      (topX 0 u) n (n+(u+1))
def code (g : ℕ) (b : Fin 2) (s : Places) (z : Grid) : ℕ :=
  (if b = branch z.1 then 6 else 0) +
  (if s.1 = z.1 then 3 else 0) +
  (if s.2.1 = z.2 then 1 else 0) +
  (if s.2.2 = (frame16 (g/560)).block z then 1 else 0)
def mult (g : ℕ) (p : Places) (z : Grid) :=
  topY (colUnit (frame16 (g/560)).b p z) 0
def item (g : ℕ) (p : Places) (b : Fin 2) (T : Book) (s : Places) (z : Grid) : Triple :=
  (mult g p z, T (mass g z.1 z.2) (code g b s z))
def valid (g : ℕ) :=
  (Local25.cells25 g).all fun z => weights.contains (mass g z.1 z.2)
def verify (g : ℕ) (p : Places) (b : Fin 2) (T : Book) (D : ℕ) :=
  Local25.marks.all fun s => checkBill ((Local25.cells25 g).map (item g p b T s)) D
end
end Masked26
