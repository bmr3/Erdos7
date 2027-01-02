import EdgeWide26
import Panel26

namespace Border26
open OddCoverShape OddCoverGroups OddCoverInteger OddCoverRows18 OddCoverAxes
open OddCoverBatch21 OddCoverSymmetry25 Finset EdgeWide26
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 40000
set_option Elab.async false

abbrev Book := Bool → Panel26.Book

def checkPair (a b k m n : ℕ) : Bool :=
  Local25.fits (price 154 m) && Local25.fits (price 154 n) &&
  a == k * price 154 m && b == k * price 154 n

def tab (T : Book) (x : Bool) (t : ℕ) :=
  (List.range 12).all fun u =>
    let n := Panel26.arg u t 0
    checkPair (Panel26.slice (T x t).1 u) (Panel26.slice (T x t).2 u)
      (topX (if x then 3 else 0) u) n (n+(u+1))

def mult (p : Places) (z : Grid) := topY (colUnit (frame16 0).b p z) 0

def item (p : Places) (b : Fin 2) (T : Book) (s : Places) (z : Grid) : Triple :=
  (mult p z, T (p.1 == z.1) (Panel26.code b s z))

def verify (p : Places) (b : Fin 2) (T : Book) (D : ℕ) :=
  Local25.marks.all fun s => checkBill ((Local25.cells25 0).map (item p b T s)) D
end
end Border26
