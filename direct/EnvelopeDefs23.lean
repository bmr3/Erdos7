import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.SplitIfs
open scoped Classical
open Finset
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

namespace OddCoverAxes
abbrev Cube := Fin 5 × Fin 4 × Fin 7 

end OddCoverAxes
namespace OddCoverShape
abbrev Row := Fin 5 

abbrev Col := Fin 4 

abbrev Grid := Row × Col 

def branch (i : Row) : Fin 2 := if i.val < 2 then 0 else 1 

def forms : Finset (Fin 2 × Row × Col) :=
  {(0,2,0),(0,2,1),(1,0,0),(1,0,1),(1,2,1),(0,0,1)} 

def cells (b : Fin 2) (r : Row) (c : Col) : Finset Grid :=
  univ.filter fun z => (branch z.1,z.2) ≠ (b,0) ∧ z ≠ (r,c) 

structure Frame where
  b : Fin 2
  r : Row
  c : Col
  form : (b,r,c) ∈ forms
  row : Row → ℕ
  col : Col → ℕ
  row_lt : ∀ i, row i < 9
  col_lt : ∀ j, col j < 5
  row_inj : Function.Injective row
  col_inj : Function.Injective col
  branches : ∀ i j, row i % 3 = row j % 3 ↔ branch i = branch j 

abbrev Frame.active (F : Frame) := cells F.b F.r F.c 

end OddCoverShape
open OddCoverShape OddCoverAxes
namespace OddCoverShape
abbrev Block := Fin 7 

def blockNumber (b : Fin 2) (v : Fin 2 × Col) : Block :=
  let i := 4*v.1.val + v.2.val
  ⟨if i < 4*b.val then i else i-1, by dsimp [i]; split <;> omega⟩ 

def Frame.block (F : Frame) (z : Grid) := blockNumber F.b (branch z.1,z.2) 

abbrev VertY := Col × Block 

end OddCoverShape
namespace OddCoverShape
abbrev Quad := Fin 2 × Row × VertY 

end OddCoverShape
namespace OddCoverShape
def Quad.score (q : Quad) (F : Frame) (z : Grid) : ℕ :=
  (if q.1 = branch z.1 then 1 else 0) +
  (if q.2.1 = z.1 then 1 else 0) +
  (if q.2.2.1 = z.2 then 1 else 0) +
  (if q.2.2.2 = F.block z then 1 else 0) 

lemma Quad.score_le (q : Quad) (F : Frame) (z : Grid) : q.score F z ≤ 4 := by
  unfold Quad.score
  split_ifs <;> decide 

end OddCoverShape
namespace OddCoverShape
abbrev Places := Row × VertY 

end OddCoverShape
namespace OddCoverShape
def canonicalFrame (b : Fin 2) (r : Row) (c : Col) (h : (b,r,c) ∈ forms) : Frame where
  b := b
  r := r
  c := c
  form := h
  row := ![0,3,1,4,7]
  col := ![1,2,3,4]
  row_lt := by decide +kernel
  col_lt := by decide +kernel
  row_inj := by
    have h : ∀ i j : Row, (![0,3,1,4,7] : Row → ℕ) i = (![0,3,1,4,7] : Row → ℕ) j → i = j :=
      by decide +kernel
    exact fun {i j} => h i j
  col_inj := by
    have h : ∀ i j : Col, (![1,2,3,4] : Col → ℕ) i = (![1,2,3,4] : Col → ℕ) j → i = j :=
      by decide +kernel
    exact fun {i j} => h i j
  branches := by decide +kernel 

end OddCoverShape
namespace OddCoverShape
abbrev Form16 := Fin 2 × Row × Col 

def formOf16 (s : ℕ) : Form16 :=
  if s = 0 then (0,2,0) else if s = 1 then (0,2,1) else if s = 2 then (1,0,0)
  else if s = 3 then (1,0,1) else if s = 4 then (1,2,1) else (0,0,1) 

def decodeV16 (n : ℕ) : Row × VertY :=
  (⟨n / 28 % 5,by omega⟩, ⟨n / 7 % 4,by omega⟩, ⟨n % 7,by omega⟩) 

def decodeQ16 (n : ℕ) : Quad := (⟨n / 140 % 2,by omega⟩,decodeV16 n) 

end OddCoverShape
namespace OddCoverGroups
lemma formOf16_mem (n : ℕ) : formOf16 n ∈ forms := by
  unfold formOf16
  split_ifs <;> decide 

def frame16 (n : ℕ) : Frame :=
  canonicalFrame (formOf16 n).1 (formOf16 n).2.1 (formOf16 n).2.2 (formOf16_mem n) 

end OddCoverGroups
open OddCoverGroups
namespace OddCoverInteger
abbrev Price := Grid → ℕ → ℕ 

def value (F : Frame) (P : Price) (x : Grid → ℕ) := ∑ z ∈ F.active, P z (x z) 

def jump (P : Price) (x : Grid → ℕ) (t : ℕ) (z : Grid) := P z (x z+t) - P z (x z) 

def gain (F : Frame) (P : Price) (x : Grid → ℕ) (t : ℕ) :=
  F.active.sup (jump P x t) 

def base (F : Frame) (b : Fin 2) (u v : ℕ) (r : Places) (z : Grid) :=
  1 + (if b = branch z.1 then 1 else 0) + (if r.1 = z.1 then u+1 else 0) +
    (if r.2.1 = z.2 then v+1 else 0) + (if r.2.2 = F.block z then v+1 else 0) 

def candidate (F : Frame) (P : Price) (b : Fin 2) (u v : ℕ) (r : Places) :=
  let x := base F b u v r
  value F P x + gain F P x ((u+1)*(v+1)) 

end OddCoverInteger
namespace OddCoverAxes
def topX (x : ℕ) : ℕ → ℕ
  | 0 => 4-x
  | 1 => 4
  | _+2 => 2 

def topY (y : ℕ) : ℕ → ℕ
  | 0 => 16-y
  | _+1 => 4 

def rowUnit (p : Cube) (z : Grid) := if p.1 = z.1 then 3 else 0 

def colUnit (b : Fin 2) (p : Cube) (z : Grid) :=
  (if p.2.1 = z.2 then 5 else 0) +
  (if p.2.2 = blockNumber b (branch z.1,z.2) then 5 else 0) 

end OddCoverAxes
namespace OddCoverPacked
def cut18 (g : ℕ) (F : Frame) (z : Grid) :=
  let j := decodeQ16 (g/2%280)
  42*(if g%2 = 0 then 0 else j.score F z) - 49 

end OddCoverPacked
open OddCoverPacked
namespace OddCoverRows18
def mass (g : ℕ) (i : Row) (c : Col) :=
  let F := frame16 (g/560)
  if (branch i,c) ≠ (F.b,0) ∧ (i,c) ≠ (F.r,F.c) then 154 - cut18 g F (i,c) else 0 

end OddCoverRows18
open OddCoverInteger
namespace OddCoverRows18
abbrev Curve := ℕ → ℕ 

def cell (F : Frame) (P : Price) (z : Grid) : Curve :=
  fun n => if z ∈ F.active then P z n else 0 

end OddCoverRows18
namespace OddCoverRows18
def choices : Finset ℕ := {0,35,77,119,154} 

def factor (F : Frame) (p : Places) (u v : ℕ) (z : Grid) :=
  topX (rowUnit p z) u * topY (colUnit F.b p z) v 

end OddCoverRows18
end
