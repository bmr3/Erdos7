import Fraction17

/-! Evaluator for the 27 normalized light profiles. The first paying
coordinate encountered from the right is terminal. Its geometric factor
is kept here and cancelled only by the external last-coordinate mass. -/
namespace OddCoverLight
noncomputable section

structure AxisN where
  p : ℕ
  c : Fr
  k : ℕ
  e : ℕ

def denW (p : ℕ) (c : Fr) (j : ℕ) : Fr :=
  if j = 0 then make (c.d*p-c.n) (c.d*p)
  else make (c.n*(p-1)) (c.d*p^(j+1))

def tailW (p : ℕ) (c : Fr) (j : ℕ) : Fr :=
  if j = 0 then one else make c.n (c.d*p^j)

def stepN (p : ℕ) (c : Fr) (d m : ℕ) (G : ℕ → Fr) :=
  plus (intervalSum d (fun j => times (denW p c j) (G (m*(j+1)))) (15/m))
    (times (tailW p c (max d (15/m))) (G 16))

def atN (i j : ℕ) : Fr := if i = j then one else zero

def blendN (k m s i : ℕ) : Fr :=
  if m < k then
    if s = 0 ∨ m ≤ 1 then atN i (k/m)
    else plus (times (make (m-1-k%m) (m-1)) (atN i (k/m)))
              (times (make (k%m) (m-1)) (atN i (k/m+1)))
  else atN i 1

def award (q : AxisN) (m s i : ℕ) :=
  if 0 < q.e then
    times (make (q.p-1) (q.p^(q.e-1+1)*(q.p-1-q.k))) (blendN q.k m s i)
  else zero

def bill : List AxisN → ℕ → ℕ → ℕ → Fr
  | [],_,_,_ => zero
  | q::qs,m,s,i =>
    if qs.any (fun t => decide (0 < t.e)) then
      stepN q.p q.c q.e m (fun n => bill qs n (s+q.e) i)
    else award q m s i

def data (v : Fin 7 → ℕ) : List AxisN :=
  [⟨11,make 5 3,4,v 1⟩,⟨13,make 3 2,4,v 2⟩,⟨17,make 8 5,6,v 3⟩,
   ⟨19,make 9 5,8,v 4⟩,⟨23,make 11 5,12,v 5⟩,⟨29,make 7 3,16,v 6⟩]

def partN (v : Fin 7 → ℕ) (a : Bool) (i : ℕ) : Fr :=
  if a then stepN 7 (make 7 1) (max 1 (v 0)) 1 (fun m => bill (data v) m (v 0) i)
  else if v 0 = 0 then bill (data v) 1 0 i else zero

end
end OddCoverLight
