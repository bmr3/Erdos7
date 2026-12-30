import Project17
import MargData17

/-! The first two price arrays at the central knob are multiples of the
second hinge. The value at a cell is bounded by its row, column and block
contributions, together with one block accounting for the simultaneous
branch and column hit. The gain of the extra mark is at most its full
weight. Summation and maximization therefore use only four marginals. -/
namespace OddCoverAxes
open Finset OddCoverShape OddCoverLive OddCoverGroups OddCoverCoarse OddCoverInteger
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000
variable {F : Frame}

def hingeTwo (w : Weight) : Price := fun z n => w z * (n-2)

structure Bounds (F : Frame) (w : Weight) (B : Marginals) : Prop where
  row : ∀ i, (∑ z ∈ F.active, onRow i w z) ≤ B.row
  col : ∀ i, (∑ z ∈ F.active, onCol i w z) ≤ B.col
  block : ∀ i, (∑ z ∈ F.active, onBlock F i w z) ≤ B.block
  cell : ∀ z ∈ F.active, w z ≤ B.cell

lemma overlap (F : Frame) (b : Fin 2) (u v : ℕ) (r : Cube) (z : Grid) :
    base F b u v r z - 2 ≤
    (if r.1 = z.1 then u+1 else 0) +
    (if r.2.1 = z.2 then v else 0) +
    (if r.2.2 = F.block z then v+1 else 0) +
    (if blockNumber F.b (b,r.2.1) = F.block z then 1 else 0) := by
  have h : b = branch z.1 → r.2.1 = z.2 → blockNumber F.b (b,r.2.1) = F.block z := by
    intro hh hk
    rw [hh,hk]
    rfl
  unfold base
  split_ifs <;> first | omega | solve_by_elim

lemma overlap_weight (F : Frame) (w : Weight) (b : Fin 2) (u v : ℕ) (r : Cube)
    (z : Grid) :
    hingeTwo w z (base F b u v r z) ≤
      (u+1) * onRow r.1 w z + v * onCol r.2.1 w z + (v+1) * onBlock F r.2.2 w z +
        onBlock F (blockNumber F.b (b,r.2.1)) w z := by
  refine (Nat.mul_le_mul_left (w z) (overlap F b u v r z)).trans ?_
  simp only [onRow,onCol,onBlock,Nat.mul_add, mul_ite,mul_zero,mul_one]
  simp only [Nat.mul_comm (w z),Nat.succ_mul]
  exact le_rfl

variable {w : Weight} {B : Marginals}

theorem Bounds.candidate (h : Bounds F w B) (b : Fin 2) (u v : ℕ) (r : Cube) :
    OddCoverInteger.candidate F (hingeTwo w) b u v r ≤ B.bound u v := by
  refine Nat.add_le_add ((sum_le_sum (s:=F.active) (fun z _ => overlap_weight F w b u v r z)).trans ?_) ?_
  · simp only [sum_add_distrib,← mul_sum]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (h.row _))
      (Nat.mul_le_mul_left _ (h.col _))) (Nat.mul_le_mul_left _ (h.block _))) (h.block _)
  · refine Finset.sup_le fun z hz => le_trans ?_ (Nat.mul_le_mul_left _ (h.cell z hz))
    rw [jump,hingeTwo,hingeTwo,← Nat.mul_sub,Nat.mul_comm _ (w z)]
    exact Nat.mul_le_mul_left _ (by omega)

theorem Bounds.coarse (h : Bounds F w B) (u v : ℕ) (q : Marks) :
    OddCoverInteger.coarse F (hingeTwo w) q u v ≤ (u+1)*((v+1)*((v+1)*B.bound u v)) := by
  have H (x y z : Bool) : (allowedPlaces q x y z).sup
      (OddCoverInteger.candidate F (hingeTwo w) q.1 u v) ≤ B.bound u v :=
    Finset.sup_le fun r _ => h.candidate _ _ _ _
  have J {n b : ℕ} {g : Bool → ℕ} (hh : ∀ x, g x ≤ b) : joinN n g ≤ (n+1)*b := by
    rw [joinN,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (hh _)) (hh _)
  exact J fun x => J fun y => J fun z => H x y z

end
end OddCoverAxes
#print axioms OddCoverAxes.Bounds.candidate
#print axioms OddCoverAxes.Bounds.coarse
