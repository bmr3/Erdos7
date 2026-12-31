import TransportPeak19
import Invoice16

/-! Simultaneous transport of the two integer envelopes at a fixed site.
For the second envelope the same cell is moved in every layer before
the supremum is taken. The minimum of the envelopes is preserved. -/
namespace OddCoverDirect20
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverGroups OddCoverInteger
  OddCoverRows18 OddCoverCoarse
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000

private theorem sup_perm {ι : Type} {A B : Finset ι} {f g : ι → ℕ} (σ : Equiv.Perm ι)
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

lemma score_move (q : Quad) (z : Grid) (hz : z ∈ F.active) :
    (T.q16 q).score F (T.grid z) = q.score F z := by
  have hb : F.block (T.grid z) = T.blocks (F.block z) := T.block z hz
  have hr : (T.grid z).1 = T.rows z.1 := rfl
  have hc : (T.grid z).2 = T.cols z.2 := rfl
  simp only [Quad.score,hr,hc,hb,T.side,Reorder.q16,Reorder.v16,Equiv.prodCongr_apply,
    Prod.map,Equiv.refl_apply,T.rows.injective.eq_iff,T.cols.injective.eq_iff,
    T.blocks.injective.eq_iff]

lemma load_move (q : Quad) (u v : ℕ) (r : Places) (z : Grid) (hz : z ∈ F.active) :
    restLoad F (T.q16 q) u v (T.v16 r) (T.grid z) = restLoad F q u v r z := by
  have hb : F.block (T.grid z) = T.blocks (F.block z) := T.block z hz
  have hr : (T.grid z).1 = T.rows z.1 := rfl
  have hc : (T.grid z).2 = T.cols z.2 := rfl
  rw [restLoad,restLoad,score_move _ _ _ hz]
  simp only [hr,hc,hb,Reorder.v16,Equiv.prodCongr_apply,Prod.map,
    T.rows.injective.eq_iff,T.cols.injective.eq_iff,T.blocks.injective.eq_iff]

theorem refined_move {P Q : Price} (hp : ∀ z ∈ F.active, Q (T.grid z) = P z)
    (q : Quad) (u v : ℕ) (z : Grid) (hz : z ∈ F.active) :
    refined F P q u v z = refined F Q (T.q16 q) u v (T.grid z) := by
  refine sup_perm T.v16 (fun _ => by simp) fun r _ => ?_
  let x := restLoad F q u v r
  let y := restLoad F (T.q16 q) u v (T.v16 r)
  have hm (a : Grid) (ha : a ∈ F.active) : y (T.grid a) = x a := load_move T q u v r a ha
  have hj (n : ℕ) (a : Grid) (ha : a ∈ F.active) : jump P x n a = jump Q y n (T.grid a) := by
    rw [jump,jump,hp a ha,hm a ha]
  have hv : value F P x = value F Q y := by
    refine sum_equiv T.grid (fun a => (T.active a).symm) (fun a ha => ?_)
    rw [hp a ha,hm a ha]
  have hg (n : ℕ) : gain F P x n = gain F Q y n := sup_perm T.grid T.active (hj n)
  let d := (u+1)*(v+1)-1
  exact congrArg₂ (· + ·) hv
    (congrArg₂ max (hj (1+d) z hz) (congrArg₂ (· + ·) (hj 1 z hz) (hg d)))

lemma layer_move (l p : Places) (u v : ℕ) {P : Price}
    (hp : ∀ z ∈ F.active, P (T.grid z) = P z) (z : Grid) (hz : z ∈ F.active) :
    weighted (leadingSite F (T.v16 l)) 0 (vertexCode (T.v16 p)) P u v (T.grid z) =
      weighted (leadingSite F l) 0 (vertexCode p) P u v z := by
  have hb : F.block (T.grid z) = T.blocks (F.block z) := T.block z hz
  have hr : (T.grid z).1 = T.rows z.1 := rfl
  have hc : (T.grid z).2 = T.cols z.2 := rfl
  funext n
  simp only [weighted,OddCoverInteger.scale,Equiv.symm_apply_apply,leadingSite,x6,y20,
    lt_self_iff_false,Nat.not_lt_zero,false_and,if_false,hr,hc,hb,hp z hz,Reorder.v16,
    Equiv.prodCongr_apply,Prod.map,T.rows.injective.eq_iff,T.cols.injective.eq_iff,
    T.blocks.injective.eq_iff]

theorem cap_move (l p : Places) (U V : ℕ) {P : Price}
    (hp : ∀ z ∈ F.active, P (T.grid z) = P z) (q : Quad) :
    OddCoverInteger.cap (leadingSite F l) 0 U V (vertexCode p) P q =
      OddCoverInteger.cap (leadingSite F (T.v16 l)) 0 U V (vertexCode (T.v16 p)) P (T.q16 q) := by
  refine congrArg₂ min ?_ ?_
  · refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    exact congrArg (fun a => up a (coarseDen u v))
      (coarse_eq19 T (layer_move T l p u v hp) q u v)
  · refine sup_perm T.grid T.active fun z hz => sum_congr rfl fun u _ =>
      sum_congr rfl fun v _ => ?_
    exact congrArg (fun a => up a (denX u * denY v))
      (refined_move T (layer_move T l p u v hp) q u v z hz)

theorem bill_move (l p : Places) (U V : ℕ) (A : PriceArrays) (M : ℕ) (q : Quad)
    (h₁ : ∀ z ∈ F.active, A.low (T.grid z) = A.low z)
    (h₂ : ∀ z ∈ F.active, A.high (T.grid z) = A.high z)
    (h₃ : ∀ a, ∀ z ∈ F.active, A.rest a (T.grid z) = A.rest a z) :
    billN (leadingSite F l) 0 U V (vertexCode p) A M q none =
      billN (leadingSite F (T.v16 l)) 0 U V (vertexCode (T.v16 p)) A M (T.q16 q) none := by
  have pe {P : Price} (hp : ∀ z ∈ F.active, P (T.grid z) = P z) :
      peakN (leadingSite F l) 0 U V (vertexCode p) P =
        peakN (leadingSite F (T.v16 l)) 0 U V (vertexCode (T.v16 p)) P :=
    sup_perm T.q16 (fun _ => by simp) fun j _ => cap_move T l p U V hp j
  exact congrArg₂ (· + ·)
    (congrArg₂ (· + ·) (congrArg₂ (· + ·) (cap_move T l p U V h₁ q) (pe h₂))
      (sum_congr rfl fun a _ => pe (h₃ a))) rfl

end
end OddCoverDirect20
#print axioms OddCoverDirect20.refined_move
#print axioms OddCoverDirect20.cap_move
#print axioms OddCoverDirect20.bill_move
