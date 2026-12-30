import Six18
import Peaks16
import MargData17

/-! A mass-preserving relabelling transports the rounded integer maximum.
The proof keeps the same relabelling in every layer and every restriction
of the auxiliary placement. -/
namespace OddCoverRows18
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverGroups OddCoverInteger
  OddCoverCoarse OddCoverAxes
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

private theorem sup_nat19 {ι : Type} {A B : Finset ι} {f g : ι → ℕ} (σ : Equiv.Perm ι)
    (hσ : ∀ x, σ x ∈ B ↔ x ∈ A) (hf : ∀ x ∈ A, f x = g (σ x)) :
    A.sup f = B.sup g := by
  apply le_antisymm
  · refine Finset.sup_le fun x hx => ?_
    rw [hf x hx]
    exact Finset.le_sup ((hσ x).mpr hx)
  · refine Finset.sup_le fun y hy => ?_
    obtain ⟨x,rfl⟩ := σ.surjective y
    have hx := (hσ x).mp hy
    rw [← hf x hx]
    exact Finset.le_sup hx

variable {F : Frame} (T : Reorder F)

lemma base_eq19 (b : Fin 2) (u v : ℕ) (r : Places) (z : Grid) (hz : z ∈ F.active) :
    base F b u v (T.v16 r) (T.grid z) = base F b u v r z := by
  have hb : F.block (T.grid z) = T.blocks (F.block z) := T.block z hz
  have hr : (T.grid z).1 = T.rows z.1 := rfl
  have hc : (T.grid z).2 = T.cols z.2 := rfl
  simp only [base,hr,hc,hb,T.side,Reorder.v16,Equiv.prodCongr_apply,Prod.map,
    T.rows.injective.eq_iff,T.cols.injective.eq_iff,T.blocks.injective.eq_iff]

lemma weight_eq19 (p : Places) (z : Grid) (hz : z ∈ F.active) :
    rowUnit (T.v16 p) (T.grid z) = rowUnit p z ∧
    colUnit F.b (T.v16 p) (T.grid z) = colUnit F.b p z := by
  have hb : blockNumber F.b (branch (T.rows z.1),T.cols z.2) =
      T.blocks (blockNumber F.b (branch z.1,z.2)) := T.block z hz
  have hr : (T.grid z).1 = T.rows z.1 := rfl
  have hc : (T.grid z).2 = T.cols z.2 := rfl
  simp only [rowUnit,colUnit,hb,hr,hc,Reorder.v16,Equiv.prodCongr_apply,Prod.map,
    T.rows.injective.eq_iff,T.cols.injective.eq_iff,T.blocks.injective.eq_iff,and_self]

lemma candidate_eq19 {P Q : Price} (hp : ∀ z ∈ F.active, Q (T.grid z) = P z)
    (b : Fin 2) (u v : ℕ) (r : Places) :
    candidate F P b u v r = candidate F Q b u v (T.v16 r) := by
  refine congrArg₂ (· + ·) ?_ ?_
  · refine sum_equiv T.grid (fun i => (T.active i).symm) (fun z hz => ?_)
    rw [hp z hz,base_eq19 T b u v r z hz]
  · refine sup_nat19 T.grid T.active (fun z hz => ?_)
    rw [jump,jump,hp z hz,base_eq19 T b u v r z hz]

lemma coarse_eq19 {P Q : Price} (hp : ∀ z ∈ F.active, Q (T.grid z) = P z)
    (q : Quad) (u v : ℕ) :
    coarse F P q u v = coarse F Q (T.q16 q) u v := by
  refine congrArg (joinN u) (funext fun a => congrArg (joinN v) (funext fun b =>
    congrArg (joinN v) (funext fun c => ?_)))
  exact sup_nat19 T.v16 (T.allowed16 q a b c) (fun r _ => candidate_eq19 T hp q.1 u v r)

theorem transport_peak19 (P : Price) (p : Places) (U V : ℕ)
    (hp : ∀ (u v : ℕ) (z : Grid), z ∈ F.active →
      cell F (weighted (leadingSite F (T.v16 p)) 0 (vertexCode (T.v16 p)) P u v) (T.grid z) =
      cell F (weighted (leadingSite F p) 0 (vertexCode p) P u v) z) :
    rawPeak F U V P p = rawPeak F U V P (T.v16 p) := by
  refine sup_nat19 T.q16 (fun _ => by simp) fun q _ =>
    sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  unfold OddCoverInteger.first
  refine congrArg (fun n => up n (coarseDen u v)) (coarse_eq19 T ?_ q u v)
  intro z hz
  have ht : T.grid z ∈ F.active := (T.active z).mpr hz
  have he := hp u v z hz
  funext n
  simpa only [cell,if_pos ht,if_pos hz] using congrFun he n

end
end OddCoverRows18
#print axioms OddCoverRows18.transport_peak19
