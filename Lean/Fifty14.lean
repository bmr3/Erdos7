import Vertices14
import Separate14

/-! Exact recovery from 50 entries for the full unrounded marginal price
of a fixed configuration. No commutation with maximization is assumed. -/
namespace OddCoverShape
open OddCoverLive OddCoverMixed OddCoverClip Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
variable {n : ℕ} {F : Frame}

theorem Site.separate_pair (S : Site F) (s : ℕ) (z : Grid) (a b : ℕ)
    (i : Row) (c : Col) (t : Block) (u v : ℕ) :
    S.layerPair s z a b (vertexCode (i,c,t)) u v =
      S.layerPair s z a b (vertexCode (i,c,0)) u v +
      S.layerPair s z a b (vertexCode (i,0,t)) u v -
      S.layerPair s z a b (vertexCode (i,0,0)) u v := by
  have hy (j : VertY) : S.vy s z j ≤ 7/10 :=
    (vertical_bounds _ _ _ (cInd_bounds z j).1 (cInd_bounds z j).2
      (bInd_bounds F z j).1 (bInd_bounds F z j).2).2
  simp only [Site.layerPair,Equiv.symm_apply_apply,clipped_five (hy _) (Nat.succ_pos b)]
  rw [S.separate_layer s z v c t]
  ring

theorem Site.separate_vertex (S : Site F) (a b : ℕ) (d : Table n)
    (P : LowPositions n) (s : ℕ) (W : Rule) (i : Row) (c : Col) (t : Block) :
    S.vertex a b d P s W (vertexCode (i,c,t)) =
      S.vertex a b d P s W (vertexCode (i,c,0)) +
      S.vertex a b d P s W (vertexCode (i,0,t)) -
      S.vertex a b d P s W (vertexCode (i,0,0)) := by
  unfold Site.vertex layerCharge
  simp_rw [S.separate_pair _ _ _ _ i c t,sub_mul,add_mul,sum_sub_distrib,sum_add_distrib]

def Site.surplus (S : Site F) (a b : ℕ) (d : Table n)
    (P : LowPositions n) (s : ℕ) (W : Rule) (r : ℝ) (i : Row) (c : Col) (t : Block) :=
  r * S.funds s W i (c,t) - S.vertex a b d P s W (vertexCode (i,c,t))

theorem Site.min_vertex (S : Site F) (a b : ℕ) (d : Table n)
    (P : LowPositions n) (s : ℕ) (W : Rule) (r : ℝ) (i : Row) :
    let g := S.surplus a b d P s W r i
    ∃ c t, (∀ x, g c 0 ≤ g x 0) ∧ (∀ y, g 0 t ≤ g 0 y) ∧
      ∀ x y, g c t ≤ g x y := by
  apply separate_min
  intro c t
  unfold Site.surplus
  rw [S.separate_vertex a b d P s W i c t,S.separate_funds s W i c t]
  ring

end
end OddCoverShape
#print axioms OddCoverShape.Site.separate_vertex
#print axioms OddCoverShape.Site.min_vertex
