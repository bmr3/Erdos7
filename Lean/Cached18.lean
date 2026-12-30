import BandsCalc18
namespace OddCoverAxes.Scan18
open OddCoverShape OddCoverLive
noncomputable section
structure Tile where
  X : Fin 2 → ℕ
  C : Fin 3 → ℕ
  K : Fin 2 → ℕ
  O : Fin 2 → Fin 3 → ℕ
  S : Fin 2 → Fin 3 → ℕ
  L : Fin 2 → Fin 3 → Fin 2 → ℕ
  M : ℕ

def tile (a : Fields) (w : Weight) : Tile where
  X := rows a w
  C := cols a w
  K e := pool (tagK a) e (blocks a w)
  O := other a w
  S := same a w
  L := linked a w
  M := tableMax a.l w

def read (n i : ℕ) := ((n >>> (10*i)) &&& 1023)*36032716

def load (n : ℕ) : Tile where
  X d := read n d.val
  C h := read n (2+h.val)
  K e := read n (5+e.val)
  M := read n 7
  O b h := read n (8+3*b.val+h.val)
  S b h := read n (14+3*b.val+h.val)
  L b h e := read n (20+6*b.val+2*h.val+e.val)

def equal (a b : Tile) : Bool :=
  a.M == b.M &&
  ((List.finRange 3).all fun h => a.C h == b.C h) &&
  ((List.finRange 2).all fun d => a.X d == b.X d && a.K d == b.K d &&
    (List.finRange 3).all fun h => a.S d h == b.S d h && a.O d h == b.O d h &&
      (List.finRange 2).all fun e => a.L d h e == b.L d h e)

def tilePeak (A : Tile) (u v : ℕ) (b d : Fin 2) (h : Fin 3) (e : Fin 2) :=
  let x := A.X d
  let y := high ((v+1)*A.L b h e) (A.M + v*A.K e)
  ((if b = d then x else A.O b h) + A.S b h) +
    u*x + v*A.C h + y + A.M*((u+1)*(v+1))

def tileTensor (A : Tile) (j : Index) (u v : ℕ) :=
  combine u fun x => combine v fun y => combine v fun z =>
    axis z j.2.2.2 fun e => axis y j.2.2.1 fun h => axis x j.2.1 fun d =>
      tilePeak A u v j.1 d h e

def offset (u v : ℕ) (p : Cube) : ℕ :=
  let y := 7*p.2.1.val+p.2.2.val
  if u = 0 then if v = 0 then 28*p.1.val+y else 140+p.1.val
  else if u = 1 then if v = 0 then 145+y else 173
  else if v = 0 then 174+y else 202

def saved (n u v : ℕ) (p : Cube) :=
  load ((n >>> (320*offset u v p)) &&& (2^320-1))

def verify (a : Fields) (n u v : ℕ) (p : Cube) : Bool :=
  equal (tile a (weightAt a.b (fun _ => 36032716) u v p)) (saved n u v p)

def tileLayer (n : ℕ) (j : Index) : LayerTable :=
  fun u v p => rounded (tileTensor (saved n u v p) j u v) (integerDen u v)
end
end OddCoverAxes.Scan18

namespace OddCoverAxes.Scan18
open OddCoverShape
noncomputable section

def below (a : Fields) (S : Slices) : Bool :=
  (List.finRange 5).all fun x => (List.finRange 4).all fun y =>
    (List.finRange 7).all fun z => decide (S.eval (x,y,z) ≤ cap a (x,y,z))

def agree (a : Fields) (n : ℕ) (j : Index) (q : Fields) : Bool :=
  sliceTest (cut 1 11 8 (tileLayer n j)) q.totals && below a q.totals

def testRow (a : Fields) (n : ℕ) (x : Fin 5) : Bool :=
  verify a n 0 1 (x,0,0) &&
    ((List.finRange 4).all fun y => (List.finRange 7).all fun z => verify a n 0 0 (x,y,z))

def testTail (a : Fields) (n u : ℕ) : Bool :=
  verify a n u 1 (0,0,0) &&
    ((List.finRange 4).all fun y => (List.finRange 7).all fun z => verify a n u 0 (0,y,z))

structure Valid (a : Fields) (n : ℕ) : Prop where
  cells_eq : a.l.toFinset = cells a.b a.r a.c
  clean : a.l.Nodup
  row : ∀ x, testRow a n x = true
  one : testTail a n 1 = true
  two : testTail a n 2 = true
  each : ∀ j, ∃ q, agree a n j q = true

theorem all3 {P : Fin 3 → Prop} : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 := by
  rw [Fin.forall_fin_succ,Fin.forall_fin_two]
  rfl

theorem all5 {P : Fin 5 → Prop} : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 := by
  rw [Fin.forall_fin_succ,Fin.forall_fin_succ,all3]
  rfl

end
end OddCoverAxes.Scan18
