import FortyOne15
import Completed15

/-! This form of the sufficient budget has neither a sum over exponent
vectors nor a sum over placements. The prices use only the fixed prime
list, the threshold, and three exponent states. -/
namespace OddCoverGroups
open Finset OddCoverLive OddCoverAnalytic OddCoverShape OddCoverMixed OddCoverMargin OddCoverSlots
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 6500
variable {F : Frame} {P : LowPositions (count compact14)}

def fullPrice (W : Rule) (r : Profile15) (z : Grid) (f : ℕ → ℝ) :=
  completedMass r * unitPrice r W z f

lemma full_pos (W : Rule) (r : Profile15) (z : Grid) : Positive (fullPrice W r z) :=
  Positive.smul ((profile_nn r).trans (mass_le_completed r)) (unit_pos r W z)

lemma compact_full (i : Label15) (W : Rule) (z : Grid) (x : ℝ) :
    compactAfter Data15 W i z (ramp x) ≤ ∑ r, portion i r * fullPrice W r z (ramp x) := by
  rw [compact_basis]
  refine sum_le_sum fun r _ => mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mass_le_completed r) ?_) (portion_nn i r)
  have h := unit_pos r W z
  have he := h.linear 0 0 (fun _ => 0) (fun _ => 0)
  simp only [zero_mul,zero_add] at he
  rw [← he]
  exact h.order fun j => le_max_right _ _

def fullCost (D : Site F) (s U V : ℕ) (W : Rule) (j l : Quad) (k : Fin 140) :=
  firstPeaks D s U V k W j l +
    ∑ r : Profile15, (shortPeak D s U V k (fullPrice W r) +
      slope F (fullPrice W r) * edgeTail F.active.card U V)

theorem vertex_full (D : Site F) (s U V : ℕ) (hU : U ≤ 19) (hV : V ≤ 13)
    (A : Placement F Data15 P) (W : Rule)
    (hw : Observes F W (A (powerTail 0)).quad (A (powerTail 1)).quad) (k : Fin 140) :
    D.vertex 18 12 Data15 P s W k ≤
      fullCost D s U V W (A (powerTail 0)).quad (A (powerTail 1)).quad k := by
  obtain ⟨K,hk⟩ := representatives Data15
  exact vertex_grouped D s 18 12 U V k hU hV W hk (inj_depths compact14) A hw
    (fullPrice W) (full_pos W) portion (fun i _ => portion_nn i) (portion_sum hk)
    (fun i _ z _ x => compact_full i W z x)

def Paid15 (D : Site F) (j l : Quad) : Prop :=
  ∃ (s U V : ℕ) (W : Rule), U ≤ 19 ∧ V ≤ 13 ∧ Observes F W j l ∧
    ∀ i c t, 20/3 ≤ D.funds s W i (c,t) ∧
      fullCost D s U V W j l (vertexCode (i,c,t)) ≤ (49999999/50000000)*D.funds s W i (c,t)

def Certificate15 : Prop :=
  ∀ b r c (ha : (b,r,c) ∈ forms), ∀ (D : Site (canonicalFrame b r c ha)) (j l : Quad),
    Paid15 D j l

theorem direct_of_certificate (h : Certificate15) : Direct14 := by
  refine direct_of_six ?_
  intro b r c ha D P
  obtain ⟨A⟩ := place (canonicalFrame b r c ha) Data15 P (inj_depths compact14)
  obtain ⟨s,U,V,W,hU,hV,hw,hb⟩ := h b r c ha D (A (powerTail 0)).quad (A (powerTail 1)).quad
  refine ⟨s,W,fun i c t => ⟨(hb i c t).1,sub_nonneg.mpr ?_⟩⟩
  exact (vertex_full D s U V hU hV A W hw (vertexCode (i,c,t))).trans (hb i c t).2

theorem goal_of_certificate (h : Certificate15) : Goal13 :=
  goal_of_direct (direct_of_certificate h)

theorem layouts_of_certificate (h : Certificate15) : CoversLayouts OddCoverAudit.rows :=
  layouts_of_full (goal_of_certificate h)

theorem rank_ten_of_certificate (h : Certificate15)
    {L : ℕ} {a : Fin L → ℤ} {m : Fin L → ℕ}
    (c : OddCoverBridge.Cover a m) : 10 ≤ (univ.lcm m).primeFactors.card :=
  rank_ten_of_direct (direct_of_certificate h) c

end
end OddCoverGroups
#print axioms OddCoverGroups.vertex_full
#print axioms OddCoverGroups.direct_of_certificate
#print axioms OddCoverGroups.goal_of_certificate
#print axioms OddCoverGroups.layouts_of_certificate
#print axioms OddCoverGroups.rank_ten_of_certificate
#check OddCoverGroups.vertex_full
#check OddCoverGroups.rank_ten_of_certificate
