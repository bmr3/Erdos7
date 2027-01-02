import Std
/- Exact direct geometry for a single hinge, fixed first mark, no secondary cuts. -/
namespace OddDirect25
set_option maxRecDepth 40000
set_option maxHeartbeats 15000000
set_option Elab.async false

structure Instance where
  shape : Nat
  mark : Nat
  lead : Nat
  vtx : Nat
  weights : Nat
  rate : Nat

def cells (s : Nat) := (List.range 20).filter fun z =>
  let b := if z / 4 < 2 then 0 else 1
  let x := if s == 0 || s == 1 || s == 5 then 0 else 1
  let missing := if s == 0 then 8 else if s == 1 || s == 4 then 9 else if s == 2 then 0 else 1
  !((b == x && z%4 == 0) || z == missing)

def addr (a : Instance) (z : Nat) := ((cells a.shape).idxOf z)
def w (a : Instance) (z : Nat) := (a.weights >>> (30*addr a z + 10)) % 1024
def row (p z : Nat) := if p % 140 / 28 == z/4 then 1 else 0
def col (s p z : Nat) :=
  let t := (if z/4 < 2 then 0 else 4) + z%4
  let x := if s == 0 || s == 1 || s == 5 then 0 else 4
  let i := t - (if x < t then 1 else 0)
  (if p%28 / 7 == z%4 then 1 else 0) + (if p%7 == i then 1 else 0)

def weight (a : Instance) (u v z : Nat) :=
  let x := row a.vtx z + 2*row a.lead z
  let y := col a.shape a.vtx z + 4*col a.shape a.lead z
  (if u == 0 then 4 - x else if u == 1 then 4 else 2) *
    (if v == 0 then 16 - y else 4)

def den (u v : Nat) :=
  (if u == 0 then 6 else if u == 1 then 18 else 3^(u+1)) *
    (if v == 0 then 20 else 5^(v+1))

def size (u v : Nat) := (u+1)*(v+1)
def rounded (n d : Nat) := (n+d-1)/d

def score (s p z : Nat) :=
  (if p / 140 == (if z/4 < 2 then 0 else 1) then 1 else 0) + row p z + col s p z

def load (a : Instance) (u v r z : Nat) :=
  1 + score a.shape a.mark z + u*row r z + v*col a.shape r z

def tariff (a : Instance) (z n : Nat) := (a.rate * w a z * (n-2) + 999) / 1000
def val (a : Instance) (u v r z d : Nat) :=
  weight a u v z * tariff a z (load a u v r z + d)
def jump (a : Instance) (u v r z d : Nat) :=
  val a u v r z d - val a u v r z 0

def vmax {α : Type} (l : List α) (f : α → Nat) :=
  l.foldr (fun x y => (f x).max y) 0

def total (a : Instance) (u v r : Nat) :=
  ((cells a.shape).map fun z => val a u v r z 0).sum
def gain (a : Instance) (u v r : Nat) :=
  vmax (cells a.shape) fun z => jump a u v r z (size u v - 1)

def secondary (a : Instance) (u v r y : Nat) :=
  total a u v r + max (jump a u v r y (size u v)) (jump a u v r y 1 + gain a u v r)

def second (a : Instance) (u v y : Nat) :=
  rounded (vmax (List.range 140) fun r => secondary a u v r y) (den u v)
def packed (k z : Nat) := (k >>> (64*z)) % (2^64)

def checks (a : Instance) (u v K : Nat) : Bool :=
  (List.range 140).all fun r =>
    let m := total a u v r
    let h := gain a u v r
    (cells a.shape).all fun y =>
      decide (m + max (jump a u v r y (size u v)) (jump a u v r y 1 + h)
        ≤ packed K y * den u v)
def tight : Instance := ⟨3,187,49,39,0x36800000afc00002af00000d9800002a800000ae8000035600000ac400002a600000fa000002d100000c1c00003e800000fa0000035d00000fa000,216196296⟩
end OddDirect25
