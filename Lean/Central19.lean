import Positive19
import ResCenter17

/-! Row comparisons for the two central prices on their original
marks. In particular the low component can be compared locally without
changing its definition into a maximum. -/
namespace OddCoverRows19
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverGroups OddCoverPacked
  OddCoverInteger OddCoverCoarse OddCoverSummary OddCoverSlots OddCoverAxes OddCoverRows18
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

def hinge (k n : ℕ) := k * (n-2)

lemma hinge_inc {a b n m : ℕ} (hab : a ≤ b) (hn : n ≤ m) (t : ℕ) :
    inc (hinge a) n t ≤ inc (hinge b) m t := by
  simp only [inc,hinge,← Nat.mul_sub]
  exact Nat.mul_le_mul hab (by omega)

lemma hinge_test {a b : ℕ} (h : a ≤ b) (L U D : ℕ) :
    LocalTest (hinge a) (hinge b) L U D := by
  have hm (k n t : ℕ) : hinge k n ≤ hinge k (n+t) :=
    Nat.mul_le_mul_left _ (by omega)
  exact ⟨hm ..,hm ..,hinge_inc h le_rfl _,hinge_inc h le_rfl _,
    Or.inr ⟨hm ..,hm ..,hinge_inc h (Nat.le_add_right ..) _⟩⟩

def centralSlope (g : ℕ) (p : Places) (u v : ℕ) (h : Bool) (i : Row) (c : Col) :=
  let F := frame16 (g/560)
  if (i,c) ∈ F.active then factor F p u v (i,c) * firstRate h 1 else 0

theorem central_cell (g : ℕ) (p : Places) (u v : ℕ) (h : Bool) (i : Row) (c : Col) :
    let F := frame16 (g/560)
    cell F (weighted (leadingSite F p) 0 (vertexCode p) (firstPrice h mainW) u v) (i,c)
      = hinge (centralSlope g p u v h i c) := by
  dsimp only
  funext n
  simp only [cell,weighted,Equiv.symm_apply_apply,OddCoverInteger.scale,first_center17,
    hinge,centralSlope,factor,row_eq,col_eq,topX_eq,topY_eq,ite_mul,zero_mul,Nat.mul_assoc]

theorem central_prices19 (g : ℕ) (p : Places) (h : Bool) :
    PriceTests g (firstPrice h mainW) p := by
  intro i j _ hd u _ v _
  dsimp only
  intro c e k
  rw [central_cell,central_cell]
  apply hinge_test
  unfold centralSlope
  dsimp only
  by_cases hx : (i,c) ∈ (frame16 (g/560)).active
  · have hp := (mass_cases g i c).2.mpr hx
    have hm := hd.2.2 c
    have hy := (mass_cases g j c).2.mp (by omega)
    rw [if_pos hx,if_pos hy]
    obtain ⟨d,hd',hf⟩ := factors (frame16 (g/560)) p u v i j c hd.2.1 hd.1
    rw [hf]
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by omega))
  · rw [if_neg hx]
    exact Nat.zero_le _

end
end OddCoverRows19
#print axioms OddCoverRows19.central_prices19
