import Prune18

/-! Six loads per column suffice for a same-branch exchange. These are
discrete tests on the integer prices. In particular they still apply to
rounded prices when the underlying real formulas are convex. -/
namespace OddCoverRows18
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverGroups OddCoverInteger OddCoverCoarse
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

abbrev Curve := ℕ → ℕ
def inc (X : Curve) (L t : ℕ) := X (L+t) - X L

structure LocalTest (X Y : Curve) (L U D : ℕ) : Prop where
  xm : X L ≤ X (L+U)
  ym : Y L ≤ Y (L+U)
  row : inc X L U ≤ inc Y L U
  marked : inc X (L+U) D ≤ inc Y (L+U) D
  other : inc Y L D ≤ inc X L D ∨
    (Y L ≤ Y (L+D) ∧ Y (L+D) ≤ Y (L+D+U) ∧ inc X L U ≤ inc Y (L+D) U)

variable {X Y : Curve} {L U D : ℕ}

theorem LocalTest.scale (h : LocalTest X Y L U D) (r : ℕ) :
    LocalTest (fun n => r*X n) (fun n => r*Y n) L U D := by
  have hi (Z : Curve) (x y : ℕ) : inc (fun n => r*Z n) x y = r*inc Z x y := by
    simp only [inc,Nat.mul_sub]
  refine ⟨Nat.mul_le_mul_left _ h.xm,Nat.mul_le_mul_left _ h.ym,?_,?_,?_⟩
  · rw [hi,hi]
    exact Nat.mul_le_mul_left _ h.row
  · rw [hi,hi]
    exact Nat.mul_le_mul_left _ h.marked
  · rw [hi,hi,hi,hi]
    rcases h.other with h1|⟨h1,h2,h3⟩
    · exact Or.inl (Nat.mul_le_mul_left _ h1)
    · exact Or.inr ⟨Nat.mul_le_mul_left _ h1,Nat.mul_le_mul_left _ h2,Nat.mul_le_mul_left _ h3⟩

theorem LocalTest.pays (h : LocalTest X Y L U D) :
    X (L+U) + Y L ≤ X L + Y (L+U) ∧
    X (L+U) + Y L + max (inc X (L+U) D) (inc Y L D) ≤
      X L + Y (L+U) + max (inc X L D) (inc Y (L+U) D) := by
  obtain ⟨hx,hy,hr,hm,ho⟩ := h
  simp only [inc,show L+D+U=L+U+D by omega] at *
  omega

def cell (F : Frame) (P : Price) (z : Grid) : Curve :=
  fun n => if z ∈ F.active then P z n else 0

def Six (F : Frame) (P : Price) (u v : ℕ) (i j : Row) :=
  ∀ (c : Col) (b : Fin 2) (w : Fin 3),
    LocalTest (cell F P (i,c)) (cell F P (j,c)) (1+b.val+(v+1)*w.val) (u+1) ((u+1)*(v+1))

lemma val_cell (F : Frame) (P : Price) (x : Array2) (z : Grid) :
    val F P x z = cell F P z (x z) := rfl

lemma bonus_cell (F : Frame) (P : Price) (x : Array2) (t : ℕ) (z : Grid) :
    bonus F P x t z = inc (cell F P z) (x z) t := by
  simp only [bonus,onGrid,jump,cell,inc]
  split <;> simp

variable {F : Frame} {P : Price} {u v : ℕ} {i j : Row}

theorem Six.move (h : Six F P u v i j) (hne : i ≠ j) (hb : branch i = branch j) :
    Move F P u v i j := by
  intro b k
  let x := base F b u v (i,k)
  let y := base F b u v (j,k)
  let t := (u+1)*(v+1)
  have ok (c : Col) :
      pair (val F P x) i j c ≤ pair (val F P y) i j c ∧
      pair (val F P x) i j c + best (bonus F P x t) i j c ≤
        pair (val F P y) i j c + best (bonus F P y t) i j c := by
    let d : Fin 2 := if b = branch i then 1 else 0
    let m := (if k.1 = c then 1 else 0) + (if k.2 = F.block (i,c) then 1 else 0)
    let w : Fin 3 := ⟨m,by unfold m; split_ifs <;> decide⟩
    let n := 1+d.val+(v+1)*w.val
    have he : F.block (j,c) = F.block (i,c) := by simp only [Frame.block,hb]
    have ea : x (i,c) = n+(u+1) ∧ x (j,c) = n ∧ y (i,c) = n ∧ y (j,c) = n+(u+1) := by
      simp only [x,y,base,n,w,d,m,he,← hb,if_pos,if_neg hne,if_neg hne.symm]
      split_ifs <;> norm_num <;> omega
    simp only [pair,best,val_cell,bonus_cell,ea.1,ea.2.1,ea.2.2.1,ea.2.2.2]
    exact (h c d w).pays
  exact ⟨fun c => (ok c).1,fun c => (ok c).2⟩

theorem prune_six {U V : ℕ} {t : Places} {S : Finset Row}
    (h : ∀ i : Row, i ∉ S → ∃ j ∈ S, branch i = branch j ∧ ∀ u < U, ∀ v < V,
      Six F (weighted (leadingSite F t) 0 (vertexCode t) P u v) u v i j) :
    rawPeak F U V P t =
      (univ.filter fun q : Quad => q.2.1 ∈ S).sup (fun q => rawShort F U V P q t) := by
  apply prune
  intro i hi
  obtain ⟨j,hj,hb,hm⟩ := h i hi
  exact ⟨j,hj,fun u hu v hv => (hm u hu v hv).move (by rintro rfl; exact hi hj) hb⟩

end
end OddCoverRows18
#print axioms OddCoverRows18.LocalTest.scale
#print axioms OddCoverRows18.prune_six
