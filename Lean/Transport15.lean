import Direct14

/-! Exact transport to fixed residues on the six normalized shapes.
The row, column and block permutations are allowed to depend on the site. -/
namespace OddCoverShape
open Finset OddCoverLive OddCoverMixed OddCoverMargin
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
variable {n : ℕ} {F : Frame}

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

abbrev Frame.standard (F : Frame) := canonicalFrame F.b F.r F.c F.form

structure Reorder (F : Frame) where
  rows : Equiv.Perm Row
  cols : Equiv.Perm Col
  blocks : Equiv.Perm Block
  side : ∀ i, branch (rows i) = branch i
  active : ∀ z : Grid, (rows z.1,cols z.2) ∈ F.active ↔ z ∈ F.active
  block : ∀ z ∈ F.active, F.block (rows z.1,cols z.2) = blocks (F.block z)

def Reorder.refl (F : Frame) : Reorder F :=
  ⟨Equiv.refl _,Equiv.refl _,Equiv.refl _,fun _ => rfl,fun _ => Iff.rfl,fun _ _ => rfl⟩

def Reorder.grid (T : Reorder F) : Equiv.Perm Grid := T.rows.prodCongr T.cols

private lemma same_row (F : Frame) (i j : Row) (e : ℕ) :
    (F.row i ≡ F.row j [MOD 3^(min 2 e)]) ↔
      (e = 0 ∨ (e = 1 ∧ branch i = branch j) ∨ i = j) := by
  rcases e with _|_|e
  · simp [Nat.ModEq,Nat.mod_one]
  · simp [Nat.ModEq,F.branches]
    exact fun h => by rw [h]
  · have h : min 2 (e+2) = 2 := by omega
    simp only [h,Nat.ModEq,show 3^2 = 9 by decide,Nat.mod_eq_of_lt (F.row_lt _),
      F.row_inj.eq_iff,Nat.succ_ne_zero,false_or]
    simp

private lemma same_col (F : Frame) (i j : Col) (e : ℕ) :
    (F.col i ≡ F.col j [MOD 5^(min 1 e)]) ↔ e = 0 ∨ i = j := by
  rcases e with _|e
  · simp [Nat.ModEq,Nat.mod_one]
  · have h : min 1 (e+1) = 1 := by omega
    simp only [h,Nat.ModEq,pow_one,Nat.mod_eq_of_lt (F.col_lt _),F.col_inj.eq_iff,
      Nat.succ_ne_zero,false_or]

def Reorder.rowDigit (T : Reorder F) (e x : ℕ) : Fin 9 :=
  if h : ∃ i, F.row i ≡ x [MOD 3^(min 2 e)] then
    ⟨F.standard.row (T.rows h.choose),F.standard.row_lt _⟩ else 2

def Reorder.colDigit (T : Reorder F) (e x : ℕ) : Fin 5 :=
  if h : ∃ i, F.col i ≡ x [MOD 5^(min 1 e)] then
    ⟨F.standard.col (T.cols h.choose),F.standard.col_lt _⟩ else 0

lemma Reorder.row_iff (T : Reorder F) (i : Row) (e x : ℕ) :
    F.standard.row (T.rows i) ≡ (T.rowDigit e x).val [MOD 3^(min 2 e)] ↔
      F.row i ≡ x [MOD 3^(min 2 e)] := by
  unfold rowDigit
  split
  next h =>
    have hh := h.choose_spec
    change F.standard.row (T.rows i) ≡ F.standard.row (T.rows h.choose) [MOD 3^(min 2 e)] ↔ _
    have he : F.row i ≡ x [MOD 3^(min 2 e)] ↔ F.row i ≡ F.row h.choose [MOD 3^(min 2 e)] :=
      ⟨fun hf => hf.trans hh.symm,fun hf => hf.trans hh⟩
    rw [he,same_row,same_row,T.side,T.side,T.rows.injective.eq_iff]
  next h =>
    refine iff_of_false ?_ (fun hi => h ⟨i,hi⟩)
    have he : 1 ≤ min 2 e := by
      by_contra ha
      have : e = 0 := by omega
      exact h ⟨i,by simp [this,Nat.ModEq,Nat.mod_one]⟩
    intro hx
    have hh := hx.of_dvd (pow_dvd_pow 3 he)
    have hv : ∀ j : Row, ¬ (![0,3,1,4,7] : Row → ℕ) j ≡ 2 [MOD 3] := by decide +kernel
    exact hv (T.rows i) hh

lemma Reorder.col_iff (T : Reorder F) (i : Col) (e x : ℕ) :
    F.standard.col (T.cols i) ≡ (T.colDigit e x).val [MOD 5^(min 1 e)] ↔
      F.col i ≡ x [MOD 5^(min 1 e)] := by
  unfold colDigit
  split
  next h =>
    have hh := h.choose_spec
    change F.standard.col (T.cols i) ≡ F.standard.col (T.cols h.choose) [MOD 5^(min 1 e)] ↔ _
    have he : F.col i ≡ x [MOD 5^(min 1 e)] ↔ F.col i ≡ F.col h.choose [MOD 5^(min 1 e)] :=
      ⟨fun hf => hf.trans hh.symm,fun hf => hf.trans hh⟩
    rw [he,same_col,same_col,T.cols.injective.eq_iff]
  next h =>
    refine iff_of_false ?_ (fun hi => h ⟨i,hi⟩)
    have he : 1 ≤ min 1 e := by
      by_contra ha
      have : e = 0 := by omega
      exact h ⟨i,by simp [this,Nat.ModEq,Nat.mod_one]⟩
    intro hx
    have hh := hx.of_dvd (pow_dvd_pow 5 he)
    have hv : ∀ j : Col, ¬ (![1,2,3,4] : Col → ℕ) j ≡ 0 [MOD 5] := by decide +kernel
    exact hv (T.cols i) hh

def Reorder.digits (T : Reorder F) (d : Table n) (P : LowPositions n) : LowPositions n :=
  fun i => (T.rowDigit (d i 0) (P i).1.val,T.colDigit (d i 1) (P i).2.val)

lemma Reorder.mask (T : Reorder F) (d : Table n) (P : LowPositions n) (z : Grid) (u v : ℕ) :
    layerMask d (T.digits d P) F.standard (T.grid z) u v = layerMask d P F z u v := by
  funext i
  rcases z with ⟨r,c⟩
  simp only [layerMask,grid,Equiv.prodCongr_apply,Prod.map_apply,digits,T.row_iff,T.col_iff]

end
end OddCoverShape
#print axioms OddCoverShape.Reorder.mask
