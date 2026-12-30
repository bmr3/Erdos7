import First14
import Choose14
import All14

/-! The remaining test is a disjunction of upper estimates on the original
windows. Both choices have a proved reserve, a proved floor, and one set
of cell weights for all 140 vertices. No predicate below asserts that the
upper estimates have been established. -/
namespace OddCoverShape
open Finset OddCoverLive OddCoverMixed OddCoverReserve OddCoverQuantitative OddCoverMargin
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
variable {n a b : ℕ} {d t : Table n} {F : Frame}

def Region.upper (R : Region F d t a b) : Prop :=
  R.firstPaid ∨ ∃ (s : ℕ) (e : Entry) (row : ℕ) (hm : R.toSite.Matches s e)
    (hv : Valid e row), row ∈ OddCoverAudit.rows ∧ R.paid hm hv

theorem Region.of_upper (R : Region F d t a b) (hc : Clean d t F) (h : R.upper) :
    Nonempty (Spatial d t a b) := by
  rcases h with he | ⟨_,_,_,hm,hv,hr,hu⟩
  · exact R.of_first hc he
  · exact R.of_paid hc hm hv hr hu

/-- A concrete obstruction: if neither upper estimate works, each of the
conditioned keys occurring in the region selects a valid row which is
over budget for every pair of mark functions. -/
theorem Region.over_budget (R : Region F d t a b) (hu : ¬R.upper) {j : ℕ}
    (hk : (F.shape,j,(vertexCode (R.row,R.col,R.bl)).val) ∈ hardKeys) (i : Fin 280) :
    ∃ (s : ℕ) (e : Entry) (row : ℕ) (hm : R.toSite.Matches s e) (hv : Valid e row),
      row ∈ OddCoverAudit.rows ∧ e.xi7 = j ∧ s ≤ 2 ∧
      (e.h,e.l,e.extra) = observedMarks F.shape j (vertexCode (R.row,R.col,R.bl)).val
        (F.idx R.cutX) (F.idx R.cutY) i.val ∧
      ∀ X Y, (∑ k, R.coeff k * amount row k) < R.bill s (tableRule hm hv X Y) := by
  obtain ⟨s,e,row,hm,hv,hr,hj,he,hs,_⟩ := R.choose_hard hk i
  refine ⟨s,e,row,hm,hv,hr,hj,hs,he,fun X Y => lt_of_not_ge fun h => ?_⟩
  exact hu (.inr ⟨s,e,row,hm,hv,hr,X,Y,h⟩)

abbrev Data14 (P : Positions compact14) (F : Frame) :=
  Region F (depths compact14) (anchors compact14 P) 18 12

def Upper14 : Prop :=
  ∀ P : Positions compact14,
    ∃ F : Frame, Clean (depths compact14) (anchors compact14 P) F ∧
      ∃ R : Data14 P F, R.upper

theorem spatial_of_upper (hu : Upper14) : SpatialTest compact14 18 12 := by
  intro P
  obtain ⟨F,hc,R,h⟩ := hu P
  exact R.of_upper hc h

theorem goal_of_upper (hu : Upper14) : Goal13 :=
  goal_of_compact_spatial (spatial_of_upper hu)

theorem layouts_of_upper (hu : Upper14) : CoversLayouts OddCoverAudit.rows :=
  layouts_of_full (goal_of_upper hu)

theorem rank_ten_of_upper (hu : Upper14)
    {L : ℕ} {a : Fin L → ℤ} {m : Fin L → ℕ} (c : OddCoverBridge.Cover a m) :
    10 ≤ (univ.lcm m).primeFactors.card :=
  rank_ten_of_full (goal_of_upper hu) c

theorem obstruction14 (h : ¬Goal13) :
    ∃ (P : Positions compact14) (F : Frame),
      Clean (depths compact14) (anchors compact14 P) F ∧ Nonempty (Data14 P F) ∧
      (∀ R : Data14 P F, ¬R.upper) ∧
      OddCoverMargin.score compact14 P ≤
        OddCoverMargin.size (compact14 0) (compact14 1) * (1/703125000) := by
  have hbad : ¬ FullTest compact14 (1 / 703125000) := fun hh => h (goal_of_compact hh)
  obtain ⟨P,hP⟩ := not_forall.mp hbad
  have ha : ∀ i, depths compact14 i 0 ≤ 18+3 := fun i => bounded compact14 i 0
  have hb : ∀ i, depths compact14 i 1 ≤ 12+2 := fun i => bounded compact14 i 1
  obtain ⟨F,hc,hR,_⟩ := region_geometry _ (anchors compact14 P) 18 12
    (inj_depths compact14) (nonzero compact14) ha hb
  refine ⟨P,F,hc,hR,?_,le_of_not_gt hP⟩
  intro R hu
  obtain ⟨V⟩ := R.of_upper hc hu
  exact hP (V.test (inj_depths compact14) ha hb)

end
end OddCoverShape
#print axioms OddCoverShape.Region.over_budget
#print axioms OddCoverShape.obstruction14
#print axioms OddCoverShape.goal_of_upper
#print axioms OddCoverShape.layouts_of_upper
#print axioms OddCoverShape.rank_ten_of_upper
#check OddCoverShape.rank_ten_of_upper
