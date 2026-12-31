import ColKinds20
import Orbit19

/-! Normalize the column and block together using a permutation preserving
every row's column masses. Each block keeps its original branch. -/
namespace OddCoverCols20
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverGroups OddCoverPacked
  OddCoverInteger OddCoverCoarse OddCoverSummary OddCoverSlots OddCoverAxes OddCoverRows18
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
attribute [local irreducible] reps18 maps18 groups17

def eqCols (g : ℕ) (c d : Col) : Bool :=
  (List.finRange 5).all fun i => mass g i c == mass g i d

def kind (g : ℕ) := classify (eqCols g 1 2) (eqCols g 1 3) (eqCols g 2 3)
def yMask (g : ℕ) := mask (frame16 (g/560)).b (kind g)
def ys (g : ℕ) := domain.filter fun y => (yMask g).testBit (rank y)
def codes (g : ℕ) := (List.range 28).filter (yMask g).testBit

theorem codes_eq (g : ℕ) : (ys g).map rank = codes g :=
  codes_spec (frame16 (g/560)).b (kind g)

theorem ys_nodup (g : ℕ) : (ys g).Nodup :=
  reps_nodup (frame16 (g/560)).b (kind g)

theorem mass_act {g : ℕ} {k : Fin 6} (hk : permit (kind g) k = true) (i : Row) (c : Col) :
    mass g i (colAction 0 k c) = mass g i c := by
  have he (a b : Col) (h : eqCols g a b = true) : mass g i a = mass g i b :=
    beq_iff_eq.mp (List.all_eq_true.mp h i (List.mem_finRange i))
  exact preserves (mass g i) (he 1 2) (he 1 3) (he 2 3) hk c

def relabel {g : ℕ} {k : Fin 6} (hk : permit (kind g) k = true) :
    Reorder (frame16 (g/560)) where
  rows := Equiv.refl _
  cols := colPerm16 0 k
  blocks := blockPerm16 (frame16 (g/560)).b 0 k
  side _ := rfl
  active := by
    rintro ⟨i,c⟩
    exact (mass_cases g i (colAction 0 k c)).2.symm.trans
      ((congrArg (fun a => a ≠ 0) (mass_act hk i c)).to_iff.trans (mass_cases g i c).2)
  block z hz := block_ok _ k _ _ (mem_filter.mp hz).2.1

theorem peak_act {g : ℕ} {k : Fin 6} (hk : permit (kind g) k = true)
    (r : Profile15) (x : Row) (y : VertY) :
    continuation18 g r (x,y) = continuation18 g r (x,act (frame16 (g/560)).b k y) :=
  reorder_continuation19 g (relabel hk) (mass_act hk) r (x,y)

def shift (g : ℕ) (y : VertY) := which (frame16 (g/560)).b (kind g) y

theorem shift_ok (g : ℕ) (y : VertY) :
    permit (kind g) (shift g y) = true ∧ act (frame16 (g/560)).b (shift g y) y ∈ ys g :=
  covers (frame16 (g/560)).b (kind g) y

def repY (g : ℕ) (y : VertY) : VertY :=
  if y ∈ ys g then y else act (frame16 (g/560)).b (shift g y) y

theorem repY_mem (g : ℕ) (y : VertY) : repY g y ∈ ys g := by
  unfold repY
  split
  · assumption
  · exact (shift_ok g y).2

theorem repY_fixed {g : ℕ} {y : VertY} (h : y ∈ ys g) : repY g y = y := if_pos h

def normalize (g : ℕ) (p : Places) := (leader19 g p.1,repY g p.2)

theorem peak_eq (g : ℕ) (r : Profile15) (p : Places) :
    continuation18 g r p = continuation18 g r (normalize g p) := by
  rw [normalize_eq19 g r p]
  unfold normalize normalize19 repY
  split
  · rfl
  · exact peak_act (shift_ok g p.2).1 r _ _

end
end OddCoverCols20
#print axioms OddCoverCols20.codes_eq
#print axioms OddCoverCols20.peak_eq
