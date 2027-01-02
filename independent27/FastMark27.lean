import Init
namespace FastMark27
abbrev Loc := Fin 5 × Fin 4 × Fin 7
structure Cell where
  r : Fin 5
  c : Fin 4
  k : Fin 7
  t : Nat
  x : Nat
  y : Nat
  pr : Array Nat
@[inline] def get (a : Array Nat) (i : Nat) := if h : i < a.size then a[i] else 0
@[inline] def fx (x : Nat) : Nat → Nat
  | 0 => x | 1 => 4 | _+2 => 2
@[inline] def fy (y : Nat) : Nat → Nat
  | 0 => y | _+1 => 4
@[inline] def cell (u v : Nat) (s : Loc) (z : Cell) :=
  let n := z.t + (if s.1 = z.r then u+1 else 0) +
    (if s.2.1 = z.c then v+1 else 0) + (if s.2.2 = z.k then v+1 else 0)
  let w := fx z.x u * fy z.y v
  let a := w * get z.pr n
  (a,w * get z.pr (n+(u+1)*(v+1)) - a)
def score (u v : Nat) (s : Loc) : List Cell → Nat → Nat → Nat
  | [],a,b => a+b
  | z::zs,a,b =>
    let p := cell u v s z
    score u v s zs (a+p.1) (max b p.2)
@[inline] def fits (q : Loc) (a b c : Bool) (s : Loc) :=
  (!a || s.1 == q.1) && (!b || s.2.1 == q.2.1) && (!c || s.2.2 == q.2.2)
def upper (q : Loc) (a b c : Bool) : List (Loc × Nat) → Nat → Nat
  | [], k => k
  | z::zs, k => upper q a b c zs (if fits q a b c z.1 then max k z.2 else k)
@[inline] def join (n : Nat) (f : Bool → Nat) := f true + n * f false
def one (q : Loc) (xs : List Cell) (marks : List Loc) (u v : Nat) :=
  let ns := marks.map fun s => (s,score u v s xs 0 0)
  join u fun a => join v fun b => join v fun c => upper q a b c ns 0
def dx : Nat → Nat
  | 0 => 6 | 1 => 18 | n+2 => 3^(n+3)
def dy : Nat → Nat
  | 0 => 20 | n+1 => 5^(n+2)
def cost (q : Loc) (xs : List Cell) (marks : List Loc) (u v : Nat) :=
  let d := (u+1)*((v+1)*((v+1)*(dx u * dy v)))
  (one q xs marks u v + d-1)/d
def sum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => sum f n + f n
def total (q : Loc) (xs : List Cell) (marks : List Loc) :=
  let f := cost q xs marks
  sum (fun v => f 0 (v+1)) 8 + sum (fun u => f (u+1) 0) 11 +
  sum (fun u => sum (fun v => f (u+1) (v+1)) 8) 11
end FastMark27
