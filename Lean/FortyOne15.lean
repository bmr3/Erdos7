import Masses15
import Grouped15
import CutSites15

/-! The entire spatial bound has two observed codes, a common tariff for
the powers of seven, and 39 fixed continuation profiles. The only large
finite sums left in the prices are twelve constants independent of the
shape, site, rule, layer, marks and vertex. -/
namespace OddCoverGroups
open Finset OddCoverLive OddCoverAnalytic OddCoverShape OddCoverMixed OddCoverMargin OddCoverSlots
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500
variable {F : Frame} {P : LowPositions (count compact14)}

def cost41 (D : Site F) (s U V : ℕ) (W : Rule) (j l : Quad) (k : Fin 140) :=
  firstPeaks D s U V k W j l +
    ∑ r : Profile15, (shortPeak D s U V k (price15 W r) +
      slope F (price15 W r) * edgeTail F.active.card U V)

theorem vertex41 (D : Site F) (s U V : ℕ) (hU : U ≤ 19) (hV : V ≤ 13)
    (A : Placement F Data15 P) (W : Rule)
    (hw : Observes F W (A (powerTail 0)).quad (A (powerTail 1)).quad) (k : Fin 140) :
    D.vertex 18 12 Data15 P s W k ≤
      cost41 D s U V W (A (powerTail 0)).quad (A (powerTail 1)).quad k := by
  obtain ⟨K,hk⟩ := representatives Data15
  exact vertex_grouped D s 18 12 U V k hU hV W hk (inj_depths compact14) A hw
    (price15 W) (price_pos W) portion (fun i _ => portion_nn i) (portion_sum hk)
    (fun i _ z _ x => (compact_basis i W z (ramp x)).le)

def Budget41 (D : Site F) (j l : Quad) : Prop :=
  ∃ (s U V : ℕ) (W : Rule), U ≤ 19 ∧ V ≤ 13 ∧ Observes F W j l ∧
    ∀ i c t, 20/3 ≤ D.funds s W i (c,t) ∧
      cost41 D s U V W j l (vertexCode (i,c,t)) ≤ (49999999/50000000)*D.funds s W i (c,t)

theorem placed41 (D : Site F) (A : Placement F Data15 P)
    (h : Budget41 D (A (powerTail 0)).quad (A (powerTail 1)).quad) :
    ∃ (s : ℕ) (W : Rule), D.good 18 12 Data15 P s W := by
  obtain ⟨s,U,V,W,hU,hV,hw,hb⟩ := h
  refine ⟨s,W,fun i c t => ⟨(hb i c t).1,sub_nonneg.mpr ?_⟩⟩
  exact (vertex41 D s U V hU hV A W hw (vertexCode (i,c,t))).trans (hb i c t).2

def Test41 : Prop :=
  ∀ b r c (ha : (b,r,c) ∈ forms), ∀ (D : Site (canonicalFrame b r c ha)) (j l : Quad),
    Budget41 D j l

theorem direct_of_41 (h : Test41) : Direct14 := by
  refine direct_of_six ?_
  intro b r c ha D P
  obtain ⟨A⟩ := place (canonicalFrame b r c ha) Data15 P (inj_depths compact14)
  exact placed41 D A (h b r c ha D _ _)

theorem goal_of_41 (h : Test41) : Goal13 :=
  goal_of_direct (direct_of_41 h)

theorem layouts_of_41 (h : Test41) : CoversLayouts OddCoverAudit.rows :=
  layouts_of_full (goal_of_41 h)

theorem rank_ten_of_41 (h : Test41)
    {L : ℕ} {a : Fin L → ℤ} {m : Fin L → ℕ}
    (c : OddCoverBridge.Cover a m) : 10 ≤ (univ.lcm m).primeFactors.card :=
  rank_ten_of_direct (direct_of_41 h) c

end
end OddCoverGroups
#print axioms OddCoverGroups.vertex41
#print axioms OddCoverGroups.direct_of_41
#print axioms OddCoverGroups.goal_of_41
#print axioms OddCoverGroups.layouts_of_41
#print axioms OddCoverGroups.rank_ten_of_41
#check OddCoverGroups.vertex41
#check OddCoverGroups.rank_ten_of_41
