import CornerGeometry21
import CornerFields21

/-! Every corner of the low tariff fits together with the three proposed
allowances. For the low price, only the two edge arrays and the single
interior sum remain to be verified for each of the 504 groups. -/
namespace OddCoverCorners21
open Finset OddCoverLive OddCoverShape OddCoverGroups OddCoverAxes OddCoverPacked OddCoverSum21
open scoped Classical
noncomputable section
set_option maxHeartbeats 180000
set_option maxRecDepth 14000
attribute [local irreducible] lowWord weights banks

theorem corner_room (g : ℕ) (hg : g ∈ groups17) (p : Places) :
    (pieces g).corners p + rowCap g p.1 + (colCap g p.2 + endCap g) ≤ low g p := by
  have hs := lanes g hg p
  have aux (z : Grid) :
      min (Quad.score (mark g) (frame g) z - 1) 120 * value (scale (frame g).b z) p =
      cellCost g p z := by
    have ht := Quad.score_le (mark g) (frame g) z
    rw [min_eq_left (by omega),weight_eq]
    rfl
  simp only [parts,List.map_map,List.map_cons,List.sum_cons,Function.comp_def,aux,
    row_at,col_at,end_at,min_self,show min 1 120 = 1 by decide,one_mul] at hs
  let n := rowCap g p.1 + colCap g p.2 + endCap g
  have ht : top g p + 120*n ≤ 120*low g p := by
    change ((OddCoverPrefix21.cellsOf (frame g)).map fun z => cellCost g p z).sum +
      value (jumpWord (bad.contains g)) p + 120*n ≤ _
    unfold n
    omega
  have hc := (corner_le g p).trans (up_ceiling20 (b:=low g p - n) (by decide) (by omega))
  unfold n at ht hc
  omega

structure Remaining : Prop where
  rows : ∀ g ∈ groups17, ∀ x, (pieces g).rows x ≤ rowCap g x
  cols : ∀ g ∈ groups17, ∀ y, (pieces g).cols y ≤ colCap g y
  tail : ∀ g ∈ groups17, (pieces g).tail ≤ endCap g

theorem low_eq (g : ℕ) (p : Places) : OddCoverLow20.low g p = (pieces g).eval p := by
  have he : OddCoverInteger.firstPrice false OddCoverSummary.mainW =
      hingeTwo (fun _ => rate) :=
    funext fun z => funext fun n => OddCoverInteger.first_center17 false z n
  unfold OddCoverLow20.low
  rw [he]
  exact hinge_short (frame g) (fun _ => rate) (mark g) p

theorem reduced_low (h : Remaining) : OddCoverLow20.Reduced low := by
  apply (OddCoverLow20.reduced_iff _).mpr
  intro g hg p
  rw [low_eq]
  refine le_trans ?_ (corner_room g hg p)
  unfold Slices.eval
  exact Nat.add_le_add (Nat.add_le_add le_rfl (h.rows g hg p.1))
    (Nat.add_le_add (h.cols g hg p.2) (h.tail g hg))

end
end OddCoverCorners21
#print axioms OddCoverCorners21.corner_room
#print axioms OddCoverCorners21.reduced_low
