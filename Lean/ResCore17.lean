/-! Kernel evaluator for the completed residual coefficients.
A layer holds 48 proposed numerators with a shared denominator.
Each product and exponent state is checked by exact cross multiplication.
The interpretation of this evaluator is in ResFrac17, ResRule17 and ResDP17. -/
namespace OddCoverResidual
set_option maxRecDepth 8000

structure Fr where
  n : Int
  d : Nat
  pos : 0 < d

def num (x : Nat) : Fr := ⟨x,1,by decide⟩
def add (x y : Fr) : Fr :=
  ⟨x.n * y.d + y.n * x.d,x.d * y.d,Nat.mul_pos x.pos y.pos⟩
def sub (x y : Fr) : Fr :=
  ⟨x.n * y.d - y.n * x.d,x.d * y.d,Nat.mul_pos x.pos y.pos⟩
def mul (x y : Fr) : Fr :=
  ⟨x.n * y.n,x.d * y.d,Nat.mul_pos x.pos y.pos⟩
def quo (x : Fr) (b : Nat) : Fr :=
  if h : 0 < b then ⟨x.n,x.d * b,Nat.mul_pos x.pos h⟩ else num 0

def same (x y : Fr) : Bool := x.n * y.d == y.n * x.d

def interval (l : Nat) (f : Nat → Fr) : Nat → Fr
  | 0 => num 0
  | k+1 => if l ≤ k then add (interval l f k) (f k) else num 0

def dens (p : Nat) (c : Fr) (j : Nat) :=
  if j = 0 then sub (num 1) (quo c p)
  else quo (mul c (sub (num p) (num 1))) (p^(j+1))

def surv (p : Nat) (c : Fr) (j : Nat) :=
  if j = 0 then num 1 else quo c (p^j)

def col (p : Nat) (c : Fr) (d m : Nat) (f : Nat → Fr) :=
  add (interval d (fun j => mul (dens p c j) (f (m*(j+1)))) (15/m))
    (mul (surv p c (max d (15/m))) (f 16))

def mass (p : Nat) (c : Fr) (m : Nat) :=
  sub (sub (quo c (p-1)) (quo c p))
    (interval 2 (fun j => mul (num (j-1)) (dens p c j)) (15/m))

def col2 (p : Nat) (c : Fr) (m : Nat) (f : Nat → Fr) :=
  add (interval 2 (fun j => mul (mul (num (j-1)) (dens p c j)) (f (m*(j+1)))) (15/m))
    (mul (mass p c m) (f 16))

def joint (p : Nat) (c : Fr) (d m : Nat) (f : Nat → Nat → Fr) :=
  add (add (col p c d m (f 0)) (col p c 1 m (f 1))) (col2 p c m (f 2))

def unit (i j : Nat) := if i = j then num 1 else num 0

def portion (k m : Nat) := if m = 1 then num 0 else quo (num (k%m)) (m-1)

def mix (k m s i : Nat) :=
  if m < k then
    if s = 0 then unit i (k/m)
    else add (mul (sub (num 1) (portion k m)) (unit i (k/m)))
      (mul (portion k m) (unit i (k/m+1)))
  else unit i 1

structure Layer where
  denPred : Nat
  bits : Nat
  word : Nat

def empty : Layer := ⟨0,1,0⟩

def read (z : Layer) (m s : Nat) : Fr :=
  ⟨((z.word / 2 ^ (z.bits * (s*16 + (m-1)))) % 2 ^ z.bits : Nat),
    z.denPred+1, Nat.succ_pos _⟩

def through (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => f n && through f n

def lim (p : Nat) : Nat :=
  if p = 11 then 4 else if p = 13 then 4 else if p = 17 then 6 else
  if p = 19 then 8 else if p = 23 then 12 else 16

def step (p : Nat) (c : Fr) (i : Nat) (z : Layer) (m s : Nat) :=
  add (if 2 ≤ s then quo (mix (lim p) m s i) (p-1-lim p) else num 0)
    (joint p c 0 m (fun e a => read z a (min 2 (s+e))))

def check (p : Nat) (c : Fr) (i : Nat) (z y : Layer) :=
  through (fun s => through
    (fun m => same (read y (m+1) s) (step p c i z (m+1) s)) 16) 3

def finalCost (b : Bool) (z : Layer) :=
  if b then joint 7 (num 7) 1 1 (fun e m => read z m e)
  else read z 1 0

def target (q : Nat × Nat) : Fr := ⟨q.1,q.2+1,Nat.succ_pos _⟩

structure Batch where
  w1 : Layer
  w2 : Layer
  w3 : Layer
  w4 : Layer
  w5 : Layer
  w6 : Layer
  t0 : Nat × Nat
  t1 : Nat × Nat

def verify (j : Nat) (b : Batch) :=
  check 29 (quo (num 7) 3) j empty b.w6 &&
  check 23 (quo (num 11) 5) j b.w6 b.w5 &&
  check 19 (quo (num 9) 5) j b.w5 b.w4 &&
  check 17 (quo (num 8) 5) j b.w4 b.w3 &&
  check 13 (quo (num 3) 2) j b.w3 b.w2 &&
  check 11 (quo (num 5) 3) j b.w2 b.w1 &&
  same (finalCost false b.w1) (target b.t0) &&
  same (finalCost true b.w1) (target b.t1)

end OddCoverResidual
