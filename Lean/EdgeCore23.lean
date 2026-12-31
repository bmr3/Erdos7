import CornerData21
import Packed17

/-! Upper bills for both low edges. Allow the heaviest cell to be touched. -/
namespace OddCoverEdge23
open OddCoverPacked OddCoverCorners21
set_option maxRecDepth 40000
set_option maxHeartbeats 40000000
set_option Elab.async false
abbrev R := Fin 5
abbrev Y := Fin 4 × Fin 7
abbrev Z := R × Fin 4
abbrev V := R × Y
abbrev Q := Fin 2 × V
abbrev Shape := Fin 2 × Z

def shape (s : Nat) : Shape :=
  if s = 0 then (0,2,0) else if s = 1 then (0,2,1) else if s = 2 then (1,0,0)
  else if s = 3 then (1,0,1) else if s = 4 then (1,2,1) else (0,0,1)

def branch (i : R) : Fin 2 := if i.val < 2 then 0 else 1

def block (f : Shape) (z : Z) : Fin 7 :=
  let i := 4*(branch z.1).val + z.2.val
  ⟨if i < 4*f.1.val then i else i-1, by dsimp [i]; split <;> omega⟩

def cells (f : Shape) : List Z :=
  ((List.finRange 5).flatMap fun i => (List.finRange 4).map fun j => (i,j)).filter fun z =>
    decide ((branch z.1,z.2) ≠ (f.1,0) ∧ z ≠ f.2)

def score (f : Shape) (q : Q) (z : Z) : Nat :=
  (if q.1 = branch z.1 then 1 else 0) +
  (if q.2.1 = z.1 then 1 else 0) +
  (if q.2.2.1 = z.2 then 1 else 0) +
  (if q.2.2.2 = block f z then 1 else 0)

def decode (n : Nat) : Q :=
  (⟨n / 140 % 2,by omega⟩, ⟨n / 28 % 5,by omega⟩, ⟨n / 7 % 4,by omega⟩, ⟨n%7,by omega⟩)

def total (l : List Z) (w : Z → Nat) := l.foldr (fun z n => w z + n) 0
def rx (i : R) (z : Z) := 4 - (if i = z.1 then 3 else 0)
def cy (f : Shape) (j : Y) (z : Z) :=
  16 - ((if j.1 = z.2 then 5 else 0) + (if j.2 = block f z then 5 else 0))

def offset (f : Shape) (w : Z → Nat) (q : Q) :=
  total (cells f) fun z => w z * (score f q z - 1)

def rowSlope (f : Shape) (i : R) (j : Y) :=
  total (cells f) (fun z => if j.1 = z.2 then rx i z else 0) +
  total (cells f) (fun z => if j.2 = block f z then rx i z else 0)

def colSlope (f : Shape) (j : Y) (x : R) :=
  total (cells f) fun z => if x = z.1 then cy f j z else 0

def rowTerm (f : Shape) (i : R) (b : Fin 2) (v : Nat) (p : V) :=
  offset f (rx i) (b,p) + v * rowSlope f i p.2 + 4 * (v+1)

def colTerm (f : Shape) (j : Y) (b : Fin 2) (u : Nat) (p : V) :=
  offset f (cy f j) (b,p) + u * colSlope f j p.1 + 16 * (u+1)

def line {n : Nat} (h : Fin n → Nat) :=
  (List.finRange n).foldr (fun i x => if h i ≤ x then x else h i) 0

def colProject (h : V → Nat) (u : Nat) (p : V) :=
  h p + u * line (fun x => h (x,p.2))

def rowProject (h : V → Nat) (v : Nat) (p : V) :=
  let t := fun z => line (fun y => h (p.1,y,z))
  h p + v * (t p.2.2 + line (fun z => h (p.1,p.2.1,z)) + v * line t)

def up (n d : Nat) := (n+d-1)/d
def rowCost (f : Shape) (q : Q) (i : R) (v : Nat) :=
  up ((4*216196296)*rowProject (rowTerm f i q.1 v) v q.2)
    ((v+1)*((v+1)*(6*5^(v+1))))

def colCost (f : Shape) (q : Q) (j : Y) (u : Nat) :=
  up ((2*216196296)*colProject (colTerm f j q.1 u) u q.2)
    ((u+1)*(3^(u+1)*20))

def acc (h : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => acc h n + h n

def rows (g : Nat) (i : R) :=
  acc (fun v => rowCost (shape (g/560)) (decode (g/2%280)) i (v+1)) 8
def cols (g : Nat) (j : Y) :=
  acc (fun u => colCost (shape (g/560)) (decode (g/2%280)) j (1+u)) 11

def rowLimit (g : Nat) (i : R) :=
  slot ((banks g).1 &&& fill (2^37-1)) (28*i.val)
def colLimit (g : Nat) (j : Y) :=
  slot ((banks g).2.1 &&& fill (2^37-1)) (7*j.1.val+j.2.val)

def checkRows (g : Nat) :=
  (List.finRange 5).all fun i => rows g i == rowLimit g i
def checkCols (g : Nat) :=
  (List.finRange 4).all fun i =>
    (List.finRange 7).all fun j => cols g (i,j) == colLimit g (i,j)
def groupsMask : Nat := 0x2aaa2a28a8a0001a952a14a850002a9515145450000000000000000000000000000000155515145450001555151454500015551514545000000000000000002aaa28a8a150002aaa2864915000000000000000002aaa28a8915000000000000000001aaa28a851500019aa1454515000000000000000002aaa28a8a2a00000000000000000000000000000002aaa28a8a150002aaa28a85150002aaa2898a1500000000000000000000000000000002aa618545150002aaa18a852a0002aaa28a8a2a0000000000000000000000000000000000028a8205000000028a8105000000028a81050000000000000000000000000000000000028a4105000000028a8109000000028a8109000000000000000002a992a18a850002a992614a85000000000000000001995151454500000000000000000155515145450001555151454500000000000000000195515145450000000000000000000002a1828100000002a1824100000000000000000000029141410000000000000000000001514141000000015141410000000000000000000001914141

def members : Nat → List Nat
  | 0 => []
  | n+1 => if groupsMask.testBit n then n :: members n else members n

def groups17 := members 3360
end OddCoverEdge23
