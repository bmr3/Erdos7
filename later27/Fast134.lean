import Init
namespace Later27
structure Sums where
  arms : List Nat
  rows : List Nat
  cols : List Nat
  blocks : List Nat
  R : Nat
  D : Nat
  B : Nat
  hit : Nat

def Sums.arm (t : Sums) (i : Fin 2) := (t.arms[i.val]?).getD 0
def Sums.row (t : Sums) (i : Fin 5) := (t.rows[i.val]?).getD 0
def Sums.col (t : Sums) (i : Fin 4) := (t.cols[i.val]?).getD 0
def Sums.block (t : Sums) (i : Fin 7) := (t.blocks[i.val]?).getD 0

def center (t : Sums) (q : Fin 2 × Fin 5 × Fin 4 × Fin 7) :=
  t.arm q.1 + t.row q.2.1 + t.col q.2.2.1 + t.block q.2.2.2

def bias (t : Sums) (u v : Nat) :=
  t.R*u + (t.D+t.B)*v + t.hit*((u+1)*(v+1))

structure Six (α : Type) where
  f0 : α
  f1 : α
  f2 : α
  f3 : α
  f4 : α
  f5 : α

def Six.make {α : Type} (f : Nat → Nat → α) :=
  Six.mk (f 0 0) (f 0 1) (f 1 0) (f 1 1) (f 2 0) (f 2 1)
def Six.map {α β : Type} (h : Six α) (f : α → β) :=
  Six.mk (f h.f0) (f h.f1) (f h.f2) (f h.f3) (f h.f4) (f h.f5)
def Six.atUV {α : Type} (h : Six α) (u v : Nat) :=
  match u,v with
  | 0,0 => h.f0
  | 0,_+1 => h.f1
  | 1,0 => h.f2
  | 1,_+1 => h.f3
  | _+2,0 => h.f4
  | _+2,_+1 => h.f5

abbrev Face := Six Nat
def below (x y : Face) :=
  decide (x.f0 ≤ y.f0) && decide (x.f1 ≤ y.f1) && decide (x.f2 ≤ y.f2) &&
  decide (x.f3 ≤ y.f3) && decide (x.f4 ≤ y.f4) && decide (x.f5 ≤ y.f5)

def front : List Face → List Face
  | [] => []
  | x::xs =>
    let ys := front xs
    if ys.any (below x) then ys else x :: ys.filter fun y => !(below y x)

namespace Direct
abbrev Cell := (Fin 5 × Fin 4) × Fin 7
abbrev Loc := Fin 5 × Fin 4 × Fin 7
abbrev Point := Fin 2 × Loc

def fx (x : Nat) : Nat → Nat
  | 0 => 4-x
  | 1 => 4-3*(x-4)
  | _+2 => 2
def fy (y : Nat) : Nat → Nat
  | 0 => 16-y
  | _+1 => 4

def weight (l p : Loc) (u v : Nat) (z : Cell) :=
  let x := (if l.1 = z.1.1 then 2 else 0) + (if p.1 = z.1.1 then 1 else 0)
  let y := (if l.2.1 = z.1.2 then 4 else 0) + (if l.2.2 = z.2 then 4 else 0) +
    (if p.2.1 = z.1.2 then 1 else 0) + (if p.2.2 = z.2 then 1 else 0)
  fx x u * fy y v

def data {n : Nat} (f : Cell → Fin n) (xs : List Cell) (w : Cell → Nat) :=
  (List.finRange n).map fun i =>
    (xs.map fun z => if i = f z then w z else 0).sum

def sums (xs : List Cell) (l p : Loc) (u v : Nat) :=
  let w := weight l p u v
  let a := data (fun z => if z.1.1.val < 2 then (0:Fin 2) else 1) xs w
  let r := data (fun z => z.1.1) xs w
  let c := data (fun z => z.1.2) xs w
  let b := data Prod.snd xs w
  Sums.mk a r c b (r.foldr Nat.max 0) (c.foldr Nat.max 0)
    (b.foldr Nat.max 0) ((xs.map w).foldr Nat.max 0)

def dx : Nat → Nat
  | 0 => 6
  | 1 => 18
  | n+2 => 3^(n+3)
def dy : Nat → Nat
  | 0 => 20
  | n+1 => 5^(n+2)
def round (a d : Nat) := (a+d-1)/d

def cost (L : Six Sums) (x : Face) :=
  ((List.range 12).map fun u => ((List.range 9).map fun v =>
    round ((x.atUV u v + bias (L.atUV u v) u v)*41309500) (dx u*dy v)).sum).sum

def test (xs : List Cell) (l p : Loc) (marks : List Point) (amt : Nat) :=
  let L := Six.make (sums xs l p)
  (front (marks.map fun q => L.map (fun t => center t q))).all fun x =>
    decide (cost L x ≤ amt)

end Direct
end Later27
