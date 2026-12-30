import Transport15

/-! Reduction of Direct14 to site orbit representatives only.
The reduction uses a common permutation for all vertices and layers. -/
namespace OddCoverShape
open Finset OddCoverLive OddCoverMixed OddCoverMargin
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 6500
variable {n : ℕ} {F : Frame}

def Reorder.push (T : Reorder F) (D : Site F) : Site F.standard where
  row := T.rows D.row
  col := T.cols D.col
  bl := T.blocks D.bl
  cutX := T.grid D.cutX
  cutY := T.grid D.cutY
  inX := (T.active _).mpr D.inX
  inY := (T.active _).mpr D.inY

def Reorder.pull (T : Reorder F) (W : Rule) : Rule where
  w z := W.w (T.grid z)
  x z := W.x (T.grid z)
  y z := W.y (T.grid z)
  nn z := W.nn (T.grid z)
  le z := W.le (T.grid z)

lemma Reorder.sum_eq (T : Reorder F) (f g : Grid → ℝ)
    (he : ∀ z ∈ F.active, f z = g (T.grid z)) :
    ∑ z ∈ F.active, f z = ∑ z ∈ F.standard.active, g z := by
  exact sum_equiv T.grid (fun i => (T.active i).symm) he

lemma Reorder.vx (T : Reorder F) (D : Site F) (s : ℕ) (z : Grid) (i : Row) :
    (T.push D).vx s (T.grid z) (T.rows i) = D.vx s z i := by
  have hr : (T.grid z).1 = T.rows z.1 := rfl
  simp only [Site.vx,Site.horizontal,xInd,push,hr,T.rows.injective.eq_iff,T.grid.injective.eq_iff]

lemma Reorder.vy (T : Reorder F) (D : Site F) (s : ℕ) (z : Grid) (hz : z ∈ F.active)
    (c : Col) (j : Block) :
    (T.push D).vy s (T.grid z) (T.cols c,T.blocks j) = D.vy s z (c,j) := by
  have hr : (T.grid z).2 = T.cols z.2 := rfl
  have hb : F.standard.block (T.grid z) = T.blocks (F.block z) := T.block z hz
  simp only [Site.vy,Site.vertical,cInd,bInd,push,hr,hb,T.cols.injective.eq_iff,
    T.blocks.injective.eq_iff,T.grid.injective.eq_iff]

lemma Reorder.funds (T : Reorder F) (D : Site F) (s : ℕ) (W : Rule)
    (i : Row) (c : Col) (j : Block) :
    D.funds s (T.pull W) i (c,j) =
      (T.push D).funds s W (T.rows i) (T.cols c,T.blocks j) := by
  unfold Site.funds
  refine congrArg₂ (· - ·) (T.sum_eq _ _ fun z hz => ?_) rfl
  rw [T.vx,T.vy D s z hz]
  rfl

lemma Reorder.vertex (T : Reorder F) (D : Site F) (a b : ℕ) (d : Table n)
    (P : LowPositions n) (s : ℕ) (W : Rule) (i : Row) (c : Col) (j : Block) :
    D.vertex a b d P s (T.pull W) (vertexCode (i,c,j)) =
      (T.push D).vertex a b d (T.digits d P) s W (vertexCode (T.rows i,T.cols c,T.blocks j)) := by
  refine T.sum_eq _ _ fun z hz => ?_
  simp only [layerCharge,Site.layerPair,Equiv.symm_apply_apply,T.vx,T.vy D s z hz,T.mask]
  rfl

theorem Reorder.good (T : Reorder F) (D : Site F) (a b : ℕ) (d : Table n)
    (P : LowPositions n) (s : ℕ) (W : Rule)
    (h : (T.push D).good a b d (T.digits d P) s W) :
    D.good a b d P s (T.pull W) := by
  intro i c j
  rw [Site.surplus,T.funds,T.vertex]
  exact h (T.rows i) (T.cols c) (T.blocks j)

def SiteTest15 (F : Frame) (D : Site F) : Prop :=
  ∀ P : LowPositions (count compact14),
    ∃ (s : ℕ) (W : Rule), D.good 18 12 (depths compact14) P s W

theorem direct_of_orbits
    (h : ∀ (F : Frame) (D : Site F), ∃ T : Reorder F, SiteTest15 F.standard (T.push D)) :
    Direct14 := by
  intro F D P
  obtain ⟨T,hT⟩ := h F D
  obtain ⟨s,W,hW⟩ := hT (T.digits (depths compact14) P)
  exact ⟨s,T.pull W,T.good D _ _ _ P s W hW⟩

theorem direct_of_six (h : ∀ b r c (ha : (b,r,c) ∈ forms),
    ∀ D, SiteTest15 (canonicalFrame b r c ha) D) : Direct14 :=
  direct_of_orbits fun F D => ⟨Reorder.refl F,h F.b F.r F.c F.form ((Reorder.refl F).push D)⟩

end
end OddCoverShape
#print axioms OddCoverShape.Reorder.good
#print axioms OddCoverShape.direct_of_orbits
#print axioms OddCoverShape.direct_of_six
