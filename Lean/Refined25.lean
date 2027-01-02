import Maxima25

/-! Transport of the refinement with fixed 45n cell, and the relation
between the free and the common charges. -/
namespace OddCoverSymmetry25
open Finset OddCoverShape OddCoverGroups OddCoverInteger OddCoverRows18
open scoped Classical
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 320000
set_option Elab.async false
attribute [local irreducible] frame16

variable {g : ℕ} (T : Action g)

theorem Action.rest_eq (q : Quad) (u v : ℕ) (r : Places)
    (z : Grid) (hz : z ∈ (frame16 (g/560)).active) :
    restLoad (frame16 (g/560)) (T.mark q) u v (T.move r) (T.grid z) =
      restLoad (frame16 (g/560)) q u v r z := by
  simp only [restLoad,Quad.score,T.block_eq z hz]
  simp only [Action.mark_eq,Action.move_eq,Action.grid_eq,T.side,Equiv.apply_eq_iff_eq]

theorem Action.transport_secondary {P Q : Table} (h : T.Relates P Q)
    (q : Quad) {u v : ℕ} (hu : u < 12) (hv : v < 9)
    (y : Grid) (hy : y ∈ (frame16 (g/560)).active) (r : Places) :
    secondary (frame16 (g/560)) (P u v) q u v y r =
      secondary (frame16 (g/560)) (Q u v) (T.mark q) u v (T.grid y) (T.move r) := by
  have he := T.rest_eq q u v r
  have hj (k : ℕ) :
      jump (P u v) (restLoad (frame16 (g/560)) q u v r) k y =
      jump (Q u v) (restLoad (frame16 (g/560)) (T.mark q) u v (T.move r)) k (T.grid y) := by
    simp only [jump,he y hy,h u hu v hv y hy]
  simp only [secondary,T.cell_sum (h u hu v hv) he,T.cell_gain (h u hu v hv) he,hj]

theorem Action.transport_refined {P Q : Table} (h : T.Relates P Q)
    (q : Quad) {u v : ℕ} (hu : u < 12) (hv : v < 9)
    (y : Grid) (hy : y ∈ (frame16 (g/560)).active) :
    refined (frame16 (g/560)) (P u v) q u v y =
      refined (frame16 (g/560)) (Q u v) (T.mark q) u v (T.grid y) :=
  sup_univ25 T.move (T.transport_secondary h q hu hv y hy)

/-- Keep the same singleton cell when summing all 108 rounded terms. -/
def singletonBill (g : ℕ) (P : Table) (q : Quad) (y : Grid) :=
  overLayers fun u v => up (refined (frame16 (g/560)) (P u v) q u v y) (denX u*denY v)

def refinedBill (g : ℕ) (P : Table) (q : Quad) :=
  (frame16 (g/560)).active.sup (singletonBill g P q)

def bestBill (g : ℕ) (P : Table) (q : Quad) :=
  min (markedBill g P q) (refinedBill g P q)

theorem Action.transport_refinedBill {P Q : Table} (h : T.Relates P Q) (q : Quad) :
    refinedBill g P q = refinedBill g Q (T.mark q) := by
  refine sup_equiv25 T.grid T.act_grid fun y hy => layers_eq fun u hu v hv => ?_
  exact congrArg (fun t => up t (denX u * denY v)) (T.transport_refined h q hu hv y hy)

theorem Action.transport_best {P Q : Table} (h : T.Relates P Q) (q : Quad) :
    bestBill g P q = bestBill g Q (T.mark q) :=
  congrArg₂ min (T.transport_mark h q) (T.transport_refinedBill h q)

theorem Action.transport_bestPeak {P Q : Table} (h : T.Relates P Q) :
    univ.sup (bestBill g P) = univ.sup (bestBill g Q) :=
  sup_univ25 T.mark (T.transport_best h)

/-- An upper-bound argument valid even when the trial number is zero. -/
private theorem ceil_criterion (a d b : ℕ) (hd : 0 < d) :
    up a d ≤ b ↔ a ≤ d*b := by
  unfold up
  rw [Nat.div_le_iff_le_mul hd,Nat.mul_comm b d]
  omega

private theorem dx_pos (n : ℕ) : 0 < denX n := by
  rcases n with _|_|n
  · exact Nat.zero_lt_succ _
  · exact Nat.zero_lt_succ _
  · exact Nat.pow_pos (by decide : 0 < 3)

private theorem dy_pos (n : ℕ) : 0 < denY n := by
  rcases n with _|n
  · exact Nat.zero_lt_succ _
  · exact Nat.pow_pos (by decide : 0 < 5)

private theorem mix_upper {f : Bool → ℕ} {n m : ℕ} (h : ∀ b, f b ≤ m) :
    joinN n f ≤ (n+1)*m := by
  rw [joinN,Nat.succ_mul,Nat.add_comm]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (h _)) (h _)

theorem marked_le_freeAt (g : ℕ) (P : Table) (q : Quad) (u v : ℕ) :
    commonAt g P q u v ≤ freeAt g P q.1 u v := by
  let d := denX u * denY v
  have hd : 0 < d := Nat.mul_pos (dx_pos u) (dy_pos v)
  have hs : 0 < coarseDen u v :=
    Nat.mul_pos (Nat.succ_pos u) (Nat.mul_pos (Nat.succ_pos v) (Nat.mul_pos (Nat.succ_pos v) hd))
  let f := candidate (frame16 (g/560)) (P u v) q.1 u v
  have hf : univ.sup f ≤ d * freeAt g P q.1 u v :=
    (ceil_criterion (univ.sup f) d (freeAt g P q.1 u v) hd).mp le_rfl
  have hf' (a b c : Bool) : (allowedPlaces q a b c).sup f ≤ d * freeAt g P q.1 u v :=
    Finset.sup_le fun r _ => le_trans (Finset.le_sup (mem_univ r)) hf
  apply (ceil_criterion _ _ _ hs).mpr
  unfold coarseDen
  rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc]
  exact mix_upper fun a => mix_upper fun b => mix_upper fun c => hf' a b c

theorem layer_mono (f k : ℕ → ℕ → ℕ) (h : ∀ u v, f u v ≤ k u v) :
    overLayers f ≤ overLayers k := by
  unfold overLayers
  refine Finset.sum_le_sum fun u _ => ?_
  refine Finset.sum_le_sum fun v _ => ?_
  exact h u v

theorem marked_le_branch (g : ℕ) (P : Table) (q : Quad) :
    markedBill g P q ≤ branchBill g P q.1 :=
  layer_mono (commonAt g P q) (freeAt g P q.1) (marked_le_freeAt g P q)

theorem common_le_independent (g : ℕ) (C : ℕ → Curve) (p : Places) :
    common g C p ≤ independent g C p :=
  Finset.sup_le (s:=univ) (f:=markedBill g (rate g C p)) fun q _ => (marked_le_branch g (rate g C p) q).trans
    (Finset.le_sup (f:=branchBill g (rate g C p)) (mem_univ q.1))

/-- One target bound usable for either branch of a selection mask. -/
theorem Action.paid_on_orbit (C : ℕ → Curve) {p r : Places} (hr : T.move p = r)
    {B : ℕ} (h : (∀ q, markedBill g (rate g C r) q ≤ B) ∨
      (∀ b, branchBill g (rate g C r) b ≤ B)) :
    common g C p ≤ B := by
  rcases h with h|h
  · exact T.from_common C hr h
  · exact (common_le_independent g C p).trans (T.from_independent C hr h)
end
end OddCoverSymmetry25
#print axioms OddCoverSymmetry25.Action.transport_bestPeak
#print axioms OddCoverSymmetry25.common_le_independent
#print axioms OddCoverSymmetry25.Action.paid_on_orbit
