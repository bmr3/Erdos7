import Symmetry25

/-! Cell transport with arbitrary continuation curves. -/
namespace OddCoverSymmetry25
open Finset OddCoverShape OddCoverGroups OddCoverAxes OddCoverInteger OddCoverRows18
open scoped Classical
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 1300000

theorem sup_equiv25 {α : Type} {A B : Finset α} {f h : α → ℕ} (e : α ≃ α)
    (hm : ∀ i, e i ∈ B ↔ i ∈ A)
    (he : ∀ i ∈ A, f i = h (e i)) : A.sup f = B.sup h := by
  apply le_antisymm
  · refine Finset.sup_le fun i hi => ?_
    rw [he i hi]
    exact le_sup ((hm i).mpr hi)
  · refine Finset.sup_le fun j hj => ?_
    obtain ⟨i,rfl⟩ := e.surjective j
    have hi := (hm i).mp hj
    rw [← he i hi]
    exact le_sup hi

theorem sup_univ25 {α : Type} [Fintype α] {f h : α → ℕ} (e : α ≃ α)
    (he : ∀ i, f i = h (e i)) : univ.sup f = univ.sup h :=
  sup_equiv25 e (fun _ => iff_of_true (mem_univ _) (mem_univ _)) (fun i _ => he i)

/-- The price including spatial factors for one vertex and one layer. -/
def rate (g : ℕ) (C : ℕ → Curve) (p : Places) (u v : ℕ) : Price :=
  fun z n => factor (frame16 (g/560)) p u v z * C (mass g z.1 z.2) n

variable {g : ℕ} (T : Action g)

theorem Action.act_grid (z : Grid) :
    T.grid z ∈ (frame16 (g/560)).active ↔ z ∈ (frame16 (g/560)).active :=
  T.active z.1 z.2

theorem Action.move_eq (r : Places) :
    T.move r = (T.rows r.1, T.cols r.2.1, T.blocks r.2.2) := rfl

theorem Action.mark_eq (q : Quad) :
    T.mark q = (q.1,T.move q.2) := rfl

theorem Action.grid_eq (z : Grid) :
    T.grid z = (T.rows z.1,T.cols z.2) := rfl

theorem Action.block_eq (z : Grid) (hz : z ∈ (frame16 (g/560)).active) :
    (frame16 (g/560)).block (T.grid z) = T.blocks ((frame16 (g/560)).block z) :=
  T.block z.1 z.2 hz

theorem Action.rate_eq (C : ℕ → Curve) (p : Places) (u v : ℕ)
    (z : Grid) (hz : z ∈ (frame16 (g/560)).active) (n : ℕ) :
    rate g C (T.move p) u v (T.grid z) n = rate g C p u v z n := by
  have hb := T.block_eq z hz
  change blockNumber (frame16 (g/560)).b (branch (T.rows z.1), T.cols z.2) =
    T.blocks (blockNumber (frame16 (g/560)).b (branch z.1,z.2)) at hb
  simp only [rate,factor,rowUnit,colUnit,Action.move_eq,Action.grid_eq,T.mass,hb,Equiv.apply_eq_iff_eq]

theorem Action.base_eq (b : Fin 2) (u v : ℕ) (r : Places)
    (z : Grid) (hz : z ∈ (frame16 (g/560)).active) :
    base (frame16 (g/560)) b u v (T.move r) (T.grid z) =
      base (frame16 (g/560)) b u v r z := by
  unfold base
  rw [T.block_eq z hz]
  simp only [Action.move_eq, Action.grid_eq,T.side,Equiv.apply_eq_iff_eq]

theorem Action.cell_sum {P Q : Price} {x y : Grid → ℕ}
    (hp : ∀ z ∈ (frame16 (g/560)).active, ∀ n, Q (T.grid z) n = P z n)
    (hx : ∀ z ∈ (frame16 (g/560)).active, y (T.grid z) = x z) :
    value (frame16 (g/560)) P x = value (frame16 (g/560)) Q y := by
  refine Finset.sum_equiv T.grid (fun z => (T.act_grid z).symm) ?_
  intro z hz
  rw [hp z hz, hx z hz]

theorem Action.cell_gain {P Q : Price} {x y : Grid → ℕ}
    (hp : ∀ z ∈ (frame16 (g/560)).active, ∀ n, Q (T.grid z) n = P z n)
    (hx : ∀ z ∈ (frame16 (g/560)).active, y (T.grid z) = x z) (d : ℕ) :
    gain (frame16 (g/560)) P x d = gain (frame16 (g/560)) Q y d := by
  refine sup_equiv25 T.grid T.act_grid ?_
  intro z hz
  simp only [jump,hp z hz,hx z hz]

/-- Transport the complete candidate including its optimum single-cell gain. -/
theorem Action.candidate_eq (C : ℕ → Curve) (p : Places) (b : Fin 2) (u v : ℕ) (r : Places) :
    candidate (frame16 (g/560)) (rate g C p u v) b u v r =
      candidate (frame16 (g/560)) (rate g C (T.move p) u v) b u v (T.move r) :=
  congrArg₂ Nat.add (T.cell_sum (T.rate_eq C p u v) (T.base_eq b u v r))
    (T.cell_gain (T.rate_eq C p u v) (T.base_eq b u v r) _)

end
end OddCoverSymmetry25
#print axioms OddCoverSymmetry25.Action.candidate_eq
