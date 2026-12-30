import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fin.VecNotation

/-! Coordinate maxima and sums using only lists and natural arithmetic.
A table need only store one output for each choice of the retained
coordinates. The remaining positions on the eliminated axis are equal. -/
namespace OddCoverAxes
open Finset
set_option maxHeartbeats 800000

def high (a b : ℕ) := if a ≤ b then b else a

def tableMax {α : Type} (l : List α) (f : α → ℕ) :=
  l.foldr (fun i x => high (f i) x) 0

def line {n : ℕ} (f : Fin n → ℕ) := tableMax (List.finRange n) f

lemma high_def (a b : ℕ) : high a b = max a b := Nat.max_def.symm

lemma tableMax_le {α : Type} {l : List α} {f : α → ℕ} {b : ℕ} :
    tableMax l f ≤ b ↔ ∀ x ∈ l, f x ≤ b := by
  induction l with
  | nil => simp [tableMax]
  | cons x l ih =>
    change high (f x) (tableMax l f) ≤ b ↔ _
    simp [high_def,ih]

lemma line_le {n : ℕ} {f : Fin n → ℕ} {b : ℕ} :
    line f ≤ b ↔ ∀ i, f i ≤ b := by
  simp [line,tableMax_le,List.mem_finRange]

def axis {n : ℕ} (fixed : Bool) (i : Fin n) (f : Fin n → ℕ) :=
  if fixed then f i else line f

lemma axis_le {n b : ℕ} {fixed : Bool} {i : Fin n} {f : Fin n → ℕ} :
    axis fixed i f ≤ b ↔ ∀ j, (fixed = true → j = i) → f j ≤ b := by
  cases fixed <;> simp [axis,line_le]

abbrev Cube := Fin 5 × Fin 4 × Fin 7
abbrev Marks := Fin 2 × Cube
abbrev Field3 := Cube → ℕ
abbrev Field4 := Marks → ℕ

def mergeX (t : Field3) (p : Cube) :=
  line fun x => t (x,p.2)

def mergeY (t : Field3) (p : Cube) :=
  line fun y => t (p.1,y,p.2.2)

def mergeZ (t : Field3) (p : Cube) :=
  line fun z => t (p.1,p.2.1,z)

def filter3 (t : Field3) (x y z : Bool) :=
  let a := if x then t else mergeX t
  let b := if y then a else mergeY a
  if z then b else mergeZ b

def cubeMax (t : Field3) :=
  line fun x => line fun y => line fun z => t (x,y,z)

def marksMax (t : Field4) :=
  line fun r => cubeMax (fun p => t (r,p))

lemma filter3_eq (t : Field3) (p : Cube) (x y z : Bool) :
    filter3 t x y z p =
      axis z p.2.2 fun c => axis y p.2.1 fun b => axis x p.1 fun a => t (a,b,c) := by
  cases x <;> cases y <;> cases z <;> rfl

lemma filter3_le {t : Field3} {p : Cube} {x y z : Bool} {n : ℕ} :
    filter3 t x y z p ≤ n ↔
      ∀ r : Cube, (x = true → r.1 = p.1) → (y = true → r.2.1 = p.2.1) →
        (z = true → r.2.2 = p.2.2) → t r ≤ n := by
  rw [filter3_eq]
  simp only [axis_le]
  exact ⟨fun h r hx hy hz => h _ hz _ hy _ hx,
    fun h c hc b hb a ha => h (a,b,c) ha hb hc⟩

lemma cubeMax_le {t : Field3} {n : ℕ} :
    cubeMax t ≤ n ↔ ∀ r : Cube, t r ≤ n := by
  simp only [cubeMax,line_le,Prod.forall]

lemma marksMax_le {t : Field4} {n : ℕ} :
    marksMax t ≤ n ↔ ∀ r : Marks, t r ≤ n := by
  simp only [marksMax,line_le,cubeMax_le,Prod.forall]

lemma marksMax_eq (t : Field4) : marksMax t = univ.sup t := by
  refine le_antisymm (marksMax_le.mpr (fun r => le_sup (mem_univ r))) ?_
  exact Finset.sup_le fun r _ => marksMax_le.mp le_rfl r

def sumN (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => sumN f n + f n

theorem sumN_eq (f : ℕ → ℕ) (n : ℕ) : sumN f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [sumN]
  | succ n ih => rw [sumN,ih,sum_range_succ]

end OddCoverAxes
#print axioms OddCoverAxes.filter3_le
#print axioms OddCoverAxes.marksMax_eq
