import FastMark27
namespace High27
open FastMark27 (Loc dx dy join upper get)
abbrev Point := Fin 2 × Loc
structure C where
  r : Fin 5
  c : Fin 4
  k : Fin 7
  b : Fin 2
  x0 : Nat
  x1 : Nat
  y : Nat
  pr : Array Nat

@[inline] def hx (z : C) : Nat → Nat
  | 0 => z.x0 | 1 => z.x1 | _+2 => 2
@[inline] def hy (z : C) : Nat → Nat
  | 0 => z.y | _+1 => 4
@[inline] def price (z : C) (u v n : Nat) := hx z u * hy z v * get z.pr n
@[inline] def increment (z : C) (u v n d : Nat) :=
  price z u v (n+d) - price z u v n
@[inline] def load (q : Point) (s : Loc) (u v : Nat) (z : C) :=
  1 + (if q.1 = z.b then 1 else 0) + (if s.1 = z.r then u+1 else 0) +
    (if s.2.1 = z.c then v+1 else 0) + (if s.2.2 = z.k then v+1 else 0)
@[inline] def rest (q : Point) (s : Loc) (u v : Nat) (z : C) :=
  1 + ((if q.1 = z.b then 1 else 0) + (if q.2.1 = z.r then 1 else 0) +
    (if q.2.2.1 = z.c then 1 else 0) + (if q.2.2.2 = z.k then 1 else 0)) +
    (if s.1 = z.r then u else 0) + (if s.2.1 = z.c then v else 0) +
    (if s.2.2 = z.k then v else 0)

def run (f : C → Nat) (u v d : Nat) : List C → Nat → Nat → Nat × Nat
  | [],a,b => (a,b)
  | z::zs,a,b => run f u v d zs (a + price z u v (f z)) (max b (increment z u v (f z) d))
def coarse (q : Point) (xs : List C) (ms : List Loc) (u v : Nat) :=
  let ns := ms.map fun s =>
    let t := run (load q s u v) u v ((u+1)*(v+1)) xs 0 0
    (s,t.1+t.2)
  let a := join u fun i => join v fun j => join v fun k => upper q.2 i j k ns 0
  let d := (u+1)*((v+1)*((v+1)*(dx u*dy v)))
  (a+d-1)/d
def rangeSum (f : Nat → Nat → Nat) := FastMark27.sum (fun u => FastMark27.sum (f u) 9) 12
abbrev Row := Loc × Nat × Nat
def layer (q : Point) (xs : List C) (ms : List Loc) (u v : Nat) : List Row :=
  ms.map fun s => (s,run (rest q s u v) u v ((u+1)*(v+1)-1) xs 0 0)
def refineRow (q : Point) (u v : Nat) (y : C) : List Row → Nat → Nat
  | [],m => m
  | t::ts,m =>
    let n := rest q t.1 u v y
    let a := (u+1)*(v+1)-1
    let z := t.2.1 + max (increment y u v n (1+a)) (increment y u v n 1 + t.2.2)
    refineRow q u v y ts (max m z)
def table (q : Point) (xs : List C) (ms : List Loc) :=
  ((List.range 108).map fun n => layer q xs ms (n/9) (n%9)).toArray
def refined (q : Point) (t : Array (List Row)) (y : C) (u v : Nat) :=
  let d := dx u * dy v
  (refineRow q u v y ((t[u*9+v]?).getD []) 0 + d-1)/d

def passes (q : Point) (xs : List C) (ms : List Loc) (a h l : Nat) :=
  decide (7*a + h + 6*rangeSum (coarse q xs ms) ≤ 7*l) ||
  (let t := table q xs ms
   xs.all fun y => decide (7*a + h + 6*rangeSum (refined q t y) ≤ 7*l))
end High27
