import Mixture14

/-! Counts for the three nonzero columns. At a fixed vertex the column
and its two possible branch blocks are forbidden. Retain two targets if
some flagged column survives, otherwise retain all 28 targets. -/
namespace OddCoverRows19
open Finset OddCoverLive OddCoverShape OddCoverMixed
set_option maxHeartbeats 1700000
set_option maxRecDepth 10000

abbrev Flags := Bool × Bool × Bool

def flag (m : Flags) (j : Col) : Bool :=
  match j.val with
  | 1 => m.1
  | 2 => m.2.1
  | 3 => m.2.2
  | _ => false

private def eligible (b : Fin 2) (m : Flags) (y : VertY) (j : Col) : Bool :=
  flag m j && decide (y.1 ≠ j ∧ y.2 ≠ blockNumber b (0,j) ∧ y.2 ≠ blockNumber b (1,j))

def pick (b : Fin 2) (m : Flags) (y : VertY) : Option Col :=
  if eligible b m y 1 then some 1
  else if eligible b m y 2 then some 2
  else if eligible b m y 3 then some 3
  else none

theorem pick_ok {b : Fin 2} {m : Flags} {y : VertY} {j : Col}
    (h : pick b m y = some j) :
    j ≠ 0 ∧ flag m j = true ∧ y.1 ≠ j ∧ ∀ e : Fin 2, y.2 ≠ blockNumber b (e,j) := by
  have he : eligible b m y j = true := by
    unfold pick at h
    split at h
    · cases h
      assumption
    split at h
    · cases h
      assumption
    split at h
    · cases h
      assumption
    contradiction
  simp only [eligible, Bool.and_eq_true, decide_eq_true_eq] at he
  refine ⟨?_,he.1,he.2.1,?_⟩
  · intro hj
    have h0 := he.1
    rw [hj] at h0
    contradiction
  intro e
  have ee : e = 0 ∨ e = 1 := by omega
  rcases ee with rfl | rfl
  · exact he.2.2.1
  · exact he.2.2.2

def size19 (m : Flags) : ℕ :=
  784 - 26 * (match m.1.toNat + m.2.1.toNat + m.2.2.toNat with
    | 0 => 0
    | 1 => 15
    | 2 => 24
    | _ => 28)

theorem size_eq (b : Fin 2) (m : Flags) :
    (∑ y : VertY, if (pick b m y).isSome then 2 else 28 : ℕ) = size19 m := by
  revert b m
  decide +kernel

end OddCoverRows19
#print axioms OddCoverRows19.pick_ok
#print axioms OddCoverRows19.size_eq
