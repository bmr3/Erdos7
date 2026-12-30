import Actions16
import Jensen15

/-! The two spatial maxima commute with a shape-preserving relabeling.
Both the active domain and each restricted set of places are transported. -/
namespace OddCoverShape
open Finset OddCoverLive OddCoverMixed OddCoverFixed OddCoverCoupling
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {F : Frame} (T : Reorder F)

lemma sup_reorder16 {ι : Type} {A B : Finset ι} {f g : ι → ℝ}
    {ha : A.Nonempty} {hb : B.Nonempty} (σ : Equiv.Perm ι)
    (hσ : ∀ x, σ x ∈ B ↔ x ∈ A)
    (hf : ∀ x ∈ A, f x = g (σ x)) : A.sup' ha f = B.sup' hb g := by
  apply le_antisymm
  · refine sup'_le ha _ fun x hx => ?_
    rw [hf x hx]
    exact le_sup' g ((hσ x).mpr hx)
  · refine sup'_le hb _ fun y hy => ?_
    obtain ⟨x,rfl⟩ := σ.surjective y
    have hx := (hσ x).mp hy
    rw [← hf x hx]
    exact le_sup' f hx

lemma Reorder.qscore16 (q : Quad) (z : Grid) (hz : z ∈ F.active) :
    (T.q16 q).score F.standard (T.grid z) = q.score F z := by
  have hb : F.standard.block (T.grid z) = T.blocks (F.block z) := T.block z hz
  have hr : (T.grid z).1 = T.rows z.1 := rfl
  have hc : (T.grid z).2 = T.cols z.2 := rfl
  simp only [Quad.score,hr,hc,hb,T.side,q16,v16,Equiv.prodCongr_apply,Prod.map,
    Equiv.refl_apply,T.rows.injective.eq_iff,T.cols.injective.eq_iff,T.blocks.injective.eq_iff]

lemma Reorder.vec16 (b : Fin 2) (u v : ℕ) (r : Places) (z : Grid) (hz : z ∈ F.active) :
    F.standard.vector b u v (T.v16 r) (T.grid z) = F.vector b u v r z := by
  have hb : F.standard.block (T.grid z) = T.blocks (F.block z) := T.block z hz
  have hr : (T.grid z).1 = T.rows z.1 := rfl
  have hc : (T.grid z).2 = T.cols z.2 := rfl
  simp only [Frame.vector,Pi.add_apply,Pi.smul_apply,spotBase,spotRow,spotCol,spotBlock,
    hr,hc,hb,T.side,v16,Equiv.prodCongr_apply,Prod.map,
    T.rows.injective.eq_iff,T.cols.injective.eq_iff,T.blocks.injective.eq_iff]

lemma Reorder.resVec16 (q : Quad) (u v : ℕ) (r : Places) (z : Grid) (hz : z ∈ F.active) :
    F.standard.residualVector (T.q16 q) u v (T.v16 r) (T.grid z) =
      F.residualVector q u v r z := by
  have hb : F.standard.block (T.grid z) = T.blocks (F.block z) := T.block z hz
  have hr : (T.grid z).1 = T.rows z.1 := rfl
  have hc : (T.grid z).2 = T.cols z.2 := rfl
  simp only [Frame.residualVector,Pi.add_apply,Pi.smul_apply,spotBase,spotRow,spotCol,spotBlock,
    hr,hc,hb,T.side,q16,v16,Equiv.prodCongr_apply,Prod.map,Equiv.refl_apply,
    T.rows.injective.eq_iff,T.cols.injective.eq_iff,T.blocks.injective.eq_iff]

lemma Reorder.allowed16 (q : Quad) (a b c : Bool) (r : Places) :
    T.v16 r ∈ allowedPlaces (T.q16 q) a b c ↔ r ∈ allowedPlaces q a b c := by
  simp only [allowedPlaces,mem_filter,mem_univ,q16,v16,Equiv.prodCongr_apply,
    Prod.map,T.rows.injective.eq_iff,T.cols.injective.eq_iff,T.blocks.injective.eq_iff]

variable {p p' : Grid → ℝ → ℝ}
lemma Reorder.gain16 (hp : ∀ z ∈ F.active, p' (T.grid z) = p z)
    {x y : Grid → ℝ} (hx : ∀ z ∈ F.active, y (T.grid z) = x z) (a : ℝ) :
    F.gain p x a = F.standard.gain p' y a := by
  refine sup_reorder16 T.grid T.active fun z hz => ?_
  rw [hp z hz,hx z hz]

lemma Reorder.val16 (hp : ∀ z ∈ F.active, p' (T.grid z) = p z)
    {x y : Grid → ℝ} (hx : ∀ z ∈ F.active, y (T.grid z) = x z) :
    val F.active p x = val F.standard.active p' y := by
  refine T.sum_eq _ _ fun z hz => ?_
  rw [hp z hz,hx z hz]

lemma Reorder.candidate16 (hp : ∀ z ∈ F.active, p' (T.grid z) = p z)
    (b : Fin 2) (u v : ℕ) (r : Places) :
    F.candidate p b u v r = F.standard.candidate p' b u v (T.v16 r) := by
  exact congrArg₂ (· + ·) (T.val16 hp (T.vec16 b u v r)) (T.gain16 hp (T.vec16 b u v r) _)

theorem Reorder.coarse16 (hp : ∀ z ∈ F.active, p' (T.grid z) = p z)
    (q : Quad) (u v : ℕ) :
    F.coarse p q u v = F.standard.coarse p' (T.q16 q) u v := by
  refine congrArg (mix u) (funext fun a => congrArg (mix v) (funext fun b =>
    congrArg (mix v) (funext fun c => ?_)))
  exact sup_reorder16 T.v16 (T.allowed16 q a b c) (fun r _ => T.candidate16 hp q.1 u v r)

lemma Reorder.secondary16 (hp : ∀ z ∈ F.active, p' (T.grid z) = p z)
    (q : Quad) (u v : ℕ) (z : Grid) (hz : z ∈ F.active) (r : Places) :
    F.secondary p q u v z r = F.standard.secondary p' (T.q16 q) u v (T.grid z) (T.v16 r) := by
  simp only [Frame.secondary,T.val16 hp (T.resVec16 q u v r),T.gain16 hp (T.resVec16 q u v r),
    hp z hz,T.resVec16 q u v r z hz]

theorem Reorder.refined16 (hp : ∀ z ∈ F.active, p' (T.grid z) = p z)
    (q : Quad) (u v : ℕ) (z : Grid) (hz : z ∈ F.active) :
    F.refined p q u v z = F.standard.refined p' (T.q16 q) u v (T.grid z) := by
  refine sup_reorder16 T.v16 (fun _ => by simp) fun r _ => ?_
  exact T.secondary16 hp q u v z hz r

end
end OddCoverShape
#print axioms OddCoverShape.Reorder.coarse16
#print axioms OddCoverShape.Reorder.refined16
