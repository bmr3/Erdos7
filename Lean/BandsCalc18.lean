import MargData17

/-! Finite calculator for the central high price. All projections precede
rounding. A single index is kept while summing the four slices. -/
namespace OddCoverAxes.Scan18
open OddCoverShape OddCoverLive
noncomputable section

abbrev Index := Fin 2 × Fin 2 × Fin 3 × Fin 2

def pool {n m : ℕ} (tag : Fin n → Fin m) (i : Fin m) (f : Fin n → ℕ) :=
  line fun j => if tag j = i then f j else 0

def tagC (a : Fields) (c : Col) : Fin 3 := if c = 0 then 0 else if c = a.c then 1 else 2
def tagK (a : Fields) (k : Block) : Fin 2 := if k.val < 3 + a.b.val then 0 else 1
def blk (a : Fields) (z : Grid) := blockNumber a.b (branch z.1,z.2)

def hits (a : Fields) (b : Fin 2) (c : Col) (k : Block) : Bool :=
  a.l.any fun z => decide (k = blk a z ∧ (b = branch z.1 ∨ c = z.2))

def rows (a : Fields) (w : Weight) (d : Fin 2) :=
  pool branch d fun r => total a.l (onRow r w)

def cols (a : Fields) (w : Weight) (h : Fin 3) :=
  pool (tagC a) h fun c => total a.l (onCol c w)

def blocks (a : Fields) (w : Weight) (k : Block) :=
  total a.l fun z => if k = blk a z then w z else 0

def linked (a : Fields) (w : Weight) (b : Fin 2) (h : Fin 3) (e : Fin 2) :=
  pool (tagC a) h fun c => pool (tagK a) e fun k =>
    if hits a b c k then blocks a w k else 0

def other (a : Fields) (w : Weight) (b : Fin 2) (h : Fin 3) :=
  pool (tagC a) h fun c => tableMax a.l fun z =>
    if b ≠ branch z.1 ∧ c = z.2 then w z else 0

def same (a : Fields) (w : Weight) (b : Fin 2) (h : Fin 3) :=
  pool (tagC a) h fun c => total a.l fun z =>
    if b = branch z.1 ∧ c = z.2 then w z else 0

def peak (a : Fields) (w : Weight) (u v : ℕ) (b d : Fin 2) (h : Fin 3) (e : Fin 2) :=
  let x := rows a w d
  let m := tableMax a.l w
  let y := high ((v+1)*linked a w b h e) (m + v*pool (tagK a) e (blocks a w))
  ((if b = d then x else other a w b h) + same a w b h) +
    u*x + v*cols a w h + y + m*((u+1)*(v+1))

def combine (n : ℕ) (g : Bool → ℕ) :=
  if n = 0 then g true else g true + n*g false

def tensor (a : Fields) (w : Weight) (j : Index) (u v : ℕ) :=
  combine u fun x => combine v fun y => combine v fun z =>
    axis z j.2.2.2 fun e => axis y j.2.2.1 fun h => axis x j.2.1 fun d =>
      peak a w u v j.1 d h e

def layer (a : Fields) (j : Index) : LayerTable :=
  fun u v p => rounded
    (tensor a (weightAt a.b (fun _ => 36032716) (min u 2) (min v 1) p) j u v)
    (integerDen u v)

def cap (a : Fields) (p : Cube) :=
  unpack a.codeA (28*p.1.val + 7*p.2.1.val + p.2.2.val)

def fits (a : Fields) (j : Index) : Bool :=
  let B := cut 1 11 8 (layer a j)
  (List.finRange 5).all fun x => (List.finRange 4).all fun y =>
    (List.finRange 7).all fun z => decide (B.eval (x,y,z) ≤ cap a (x,y,z))

def pass (a : Fields) (b : Fin 2) : Bool :=
  (List.finRange 2).all fun d => (List.finRange 3).all fun h =>
    (List.finRange 2).all fun e => fits a (b,d,h,e)

end
end OddCoverAxes.Scan18
