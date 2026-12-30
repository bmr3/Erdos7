import ScanLink17
import LowerA17
import LowerB17
import LowerC17
import LowerD17
import Sharp17

/-! The test for the preceding integer fails on each original input. -/
namespace OddCoverPacked
open OddCoverSummary
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

def PredecessorFails (xs : List ℕ) := ∀ x ∈ xs, lowerTest x = true

lemma lowered_digits (m z : ℕ) (h : lowerScan m z = true) :
    PredecessorFails (digits 0 m z) := by
  induction m generalizing z with
  | zero => simp [PredecessorFails,digits]
  | succ n ih =>
    rw [lowerScan,Bool.and_eq_true] at h
    intro x hx
    rw [digits,List.mem_cons] at hx
    rcases hx with rfl|hx
    · exact h.1
    · exact ih _ h.2 x hx

lemma lowered_append {xs ys : List ℕ} (hx : PredecessorFails xs) (hy : PredecessorFails ys) : PredecessorFails (xs++ys) := by
  intro x h
  exact (List.mem_append.mp h).elim (hx x) (hy x)

lemma lowered_rows (xs : List OddCoverSummary.Block) (h : lowerVerify xs = true) :
    PredecessorFails (rows 0 xs) := by
  induction xs with
  | nil => simp [PredecessorFails,rows]
  | cons q xs ih =>
    obtain ⟨m,z⟩ := q
    rw [lowerVerify,Bool.and_eq_true] at h
    rw [rows]
    exact lowered_append (lowered_digits m z h.1) (ih h.2)

theorem all_lowered : PredecessorFails coarseRows :=
  (lowered_append (lowered_append (lowered_append (lowered_append (lowered_append (lowered_rows coarse0 lower0)
    (lowered_rows coarse1 lower1))
    (lowered_append (lowered_rows coarse2 lower2)
    (lowered_append (lowered_rows coarse3 lower3)
    (lowered_rows coarse4 lower4))))
    (lowered_append (lowered_append (lowered_rows coarse5 lower5)
    (lowered_rows coarse6 lower6))
    (lowered_append (lowered_rows coarse7 lower7)
    (lowered_append (lowered_rows coarse8 lower8)
    (lowered_rows coarse9 lower9)))))
    (lowered_append (lowered_append (lowered_append (lowered_rows coarse10 lower10)
    (lowered_rows coarse11 lower11))
    (lowered_append (lowered_rows coarse12 lower12)
    (lowered_append (lowered_rows coarse13 lower13)
    (lowered_rows coarse14 lower14))))
    (lowered_append (lowered_append (lowered_rows coarse15 lower15)
    (lowered_rows coarse16 lower16))
    (lowered_append (lowered_rows coarse17 lower17)
    (lowered_append (lowered_rows coarse18 lower18)
    (lowered_rows coarse19 lower19))))))
    (lowered_append (lowered_append (lowered_append (lowered_append (lowered_rows coarse20 lower20)
    (lowered_rows coarse21 lower21))
    (lowered_append (lowered_rows coarse22 lower22)
    (lowered_append (lowered_rows coarse23 lower23)
    (lowered_rows coarse24 lower24))))
    (lowered_append (lowered_append (lowered_rows coarse25 lower25)
    (lowered_rows coarse26 lower26))
    (lowered_append (lowered_rows coarse27 lower27)
    (lowered_append (lowered_rows coarse28 lower28)
    (lowered_rows coarse29 lower29)))))
    (lowered_append (lowered_append (lowered_append (lowered_rows coarse30 lower30)
    (lowered_rows coarse31 lower31))
    (lowered_append (lowered_rows coarse32 lower32)
    (lowered_append (lowered_rows coarse33 lower33)
    (lowered_rows coarse34 lower34))))
    (lowered_append (lowered_append (lowered_rows coarse35 lower35)
    (lowered_append (lowered_rows coarse36 lower36)
    (lowered_rows coarse37 lower37)))
    (lowered_append (lowered_rows coarse38 lower38)
    (lowered_append (lowered_rows coarse39 lower39)
    (lowered_rows coarse40 lower40)))))))

theorem residual_strict (x : ℕ) (hx : x ∈ coarseRows) :
    ∃ r : Fin 5, ∃ c : Fin 4, ∃ b : Fin 7,
    (ceiling x-1) * blendValue ((idx x).2.2/28%5) ((idx x).2.2/7%4) ((idx x).2.2%7)
      r.val c.val b.val (fuelWord (idx x).1) <
    120000 * blendValue ((idx x).2.2/28%5) ((idx x).2.2/7%4) ((idx x).2.2%7)
      r.val c.val b.val (costWord (tableKey x)) := by
  have h : check (costWord (tableKey x)) (fuelWord (idx x).1) (ceiling x) (idx x).2.2 = true :=
    all_blended x hx
  apply strict_vertex h
  have lower {q : Bool} (h : (!q) = true) : q = false := by cases q <;> first | rfl | contradiction
  apply lower
  exact all_lowered x hx

end OddCoverPacked
#print axioms OddCoverPacked.residual_strict
