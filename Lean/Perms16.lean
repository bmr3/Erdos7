import Stabilizer15
import Actions16

/-! Six explicit generators per row or column action. Entries beyond the
size of a smaller stabilizer are harmless repetitions. -/
namespace OddCoverShape
open Finset OddCoverLive OddCoverMixed
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

def rowAction (r : Row) : Fin 6 → Row → Row :=
  if r = 0 then ![![0,1,2,3,4], ![0,1,2,4,3], ![0,1,3,2,4], ![0,1,3,4,2], ![0,1,4,2,3], ![0,1,4,3,2]]
  else ![![0,1,2,3,4], ![0,1,2,4,3], ![1,0,2,3,4], ![1,0,2,4,3], ![0,1,2,3,4], ![0,1,2,4,3]]
def rowInv (r : Row) : Fin 6 → Fin 6 :=
  if r = 0 then ![0,1,2,4,3,5] else ![0,1,2,3,0,1]
def colAction (c : Col) : Fin 6 → Col → Col :=
  if c = 0 then ![![0,1,2,3], ![0,1,3,2], ![0,2,1,3], ![0,2,3,1], ![0,3,1,2], ![0,3,2,1]]
  else ![![0,1,2,3], ![0,1,3,2], ![0,1,2,3], ![0,1,3,2], ![0,1,2,3], ![0,1,3,2]]
def colInv (c : Col) : Fin 6 → Fin 6 :=
  if c = 0 then ![0,1,2,4,3,5] else ![0,1,0,1,0,1]
def blockAction (b : Fin 2) (c : Col) : Fin 6 → Block → Block :=
  if b = 0 then
    if c = 0 then ![![0,1,2,3,4,5,6], ![0,2,1,3,4,6,5], ![1,0,2,3,5,4,6], ![1,2,0,3,5,6,4], ![2,0,1,3,6,4,5], ![2,1,0,3,6,5,4]]
    else ![![0,1,2,3,4,5,6], ![0,2,1,3,4,6,5], ![0,1,2,3,4,5,6], ![0,2,1,3,4,6,5], ![0,1,2,3,4,5,6], ![0,2,1,3,4,6,5]]
  else
    if c = 0 then ![![0,1,2,3,4,5,6], ![0,1,3,2,4,6,5], ![0,2,1,3,5,4,6], ![0,2,3,1,5,6,4], ![0,3,1,2,6,4,5], ![0,3,2,1,6,5,4]]
    else ![![0,1,2,3,4,5,6], ![0,1,3,2,4,6,5], ![0,1,2,3,4,5,6], ![0,1,3,2,4,6,5], ![0,1,2,3,4,5,6], ![0,1,3,2,4,6,5]]

private theorem row_action_ok : ∀ r i x,
    rowAction r (rowInv r i) (rowAction r i x) = x ∧
    rowAction r i (rowAction r (rowInv r i) x) = x ∧
    branch (rowAction r i x) = branch x := by decide +kernel

private theorem col_action_ok : ∀ c i x,
    colAction c (colInv c i) (colAction c i x) = x ∧
    colAction c i (colAction c (colInv c i) x) = x ∧
    colAction c i 0 = 0 := by decide +kernel

private theorem block_action_ok : ∀ b c i x,
    blockAction b c (colInv c i) (blockAction b c i x) = x ∧
    blockAction b c i (blockAction b c (colInv c i) x) = x := by decide +kernel

theorem form16 : ∀ b r c, (b,r,c) ∈ forms → (r = 0 ∨ r = 2) ∧ (c = 0 ∨ c = 1) :=
  by decide +kernel

private theorem fix_row16 : ∀ r i, (r = 0 ∨ r = 2) → rowAction r i r = r :=
  by decide +kernel

private theorem fix_col16 : ∀ c i, (c = 0 ∨ c = 1) → colAction c i c = c :=
  by decide +kernel

private theorem action_block16 : ∀ b c i (j : Fin 2) (y : Col), (j,y) ≠ (b,0) →
    blockNumber b (j,colAction c i y) = blockAction b c i (blockNumber b (j,y)) :=
  by decide +kernel

def rowPerm16 (r : Row) (i : Fin 6) : Equiv.Perm Row where
  toFun := rowAction r i
  invFun := rowAction r (rowInv r i)
  left_inv x := (row_action_ok r i x).1
  right_inv x := (row_action_ok r i x).2.1

def colPerm16 (c : Col) (i : Fin 6) : Equiv.Perm Col where
  toFun := colAction c i
  invFun := colAction c (colInv c i)
  left_inv x := (col_action_ok c i x).1
  right_inv x := (col_action_ok c i x).2.1

def blockPerm16 (b : Fin 2) (c : Col) (i : Fin 6) : Equiv.Perm Block where
  toFun := blockAction b c i
  invFun := blockAction b c (colInv c i)
  left_inv x := (block_action_ok b c i x).1
  right_inv x := (block_action_ok b c i x).2

def reorder16 (F : Frame) (i k : Fin 6) : Reorder F where
  rows := rowPerm16 F.r i
  cols := colPerm16 F.c k
  blocks := blockPerm16 F.b F.c k
  side x := (row_action_ok F.r i x).2.2
  active := (Reorder.ofPerm F (rowPerm16 F.r i) (colPerm16 F.c k)
    (fun x => (row_action_ok F.r i x).2.2)
    (fix_row16 F.r i (form16 _ _ _ F.form).1)
    (col_action_ok F.c k 0).2.2
    (fix_col16 F.c k (form16 _ _ _ F.form).2)).active
  block z hz := by
    change blockNumber F.b (branch (rowAction F.r i z.1),colAction F.c k z.2) =
      blockAction F.b F.c k (blockNumber F.b (branch z.1,z.2))
    rw [(row_action_ok F.r i z.1).2.2]
    exact action_block16 F.b F.c k _ _ (mem_filter.mp hz).2.1

end
end OddCoverShape
#print axioms OddCoverShape.reorder16
