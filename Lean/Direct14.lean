import Fifty14

/-! A second route avoiding row membership and upper rounding. It suffices
to bound the actual unrounded prices for one rule at all vertices. -/
namespace OddCoverShape
open Finset OddCoverLive OddCoverMixed OddCoverMargin OddCoverQuantitative
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000
variable {n a b : ℕ} {d t : Table n} {F : Frame}

def Site.good (S : Site F) (a b : ℕ) (d : Table n) (P : LowPositions n)
    (s : ℕ) (W : Rule) : Prop :=
  ∀ i c j, 20/3 ≤ S.funds s W i (c,j) ∧
    0 ≤ S.surplus a b d P s W (49999999/50000000) i c j

theorem Region.direct (R : Region F d t a b) (ha : 1 ≤ a)
    (hd : ∀ i, d i 0 ≤ a+3) (he : ∀ i, d i 1 ≤ b+2)
    (s : ℕ) (W : Rule) (h : R.toSite.good a b d (low t) s W) :
    100 * ((3:ℝ)^a * 5^b) ≤ reserve a b s (window a b s d t F) (R.mix s W) ∧
    R.bill s W ≤ (49999999/50000000) * reserve a b s (window a b s d t F) (R.mix s W) := by
  let mass (k : Fin 140) := R.funds s W (vertexCode.symm k).1 (vertexCode.symm k).2
  have cost (k : Fin 140) :
      (20:ℝ)/3 ≤ mass k ∧ R.vertexBill s W k ≤ (49999999/50000000)*mass k := by
    rw [R.vertex_eq]
    obtain ⟨⟨i,c,j⟩,rfl⟩ := vertexCode.surjective k
    simp only [mass,Equiv.symm_apply_apply]
    exact ⟨(h i c j).1,sub_nonneg.mp (h i c j).2⟩
  have hm : reserve a b s (window a b s d t F) (R.mix s W) = ∑ k, R.coeff k * mass k := by
    rw [R.reserve_eq,R.weighted]
    simp only [mass,Equiv.symm_apply_apply]
  rw [hm]
  constructor
  · have hs := sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left (cost i).1 (R.coeff_nn i)
    rw [← sum_mul,R.coeff_sum] at hs
    linarith only [hs]
  · refine (R.bill_le_vertices ha hd he s W).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (cost i).2 (R.coeff_nn i)

theorem Region.direct_test (R : Region F d t a b) (hc : Clean d t F) (ha : 1 ≤ a)
    (hi : Function.Injective d) (hd : ∀ i, d i 0 ≤ a+3) (he : ∀ i, d i 1 ≤ b+2)
    (s : ℕ) (W : Rule) (h : R.toSite.good a b d (low t) s W) :
    OddCoverMargin.size (a+3) (b+2) * (1/703125000) <
      ∑ z ∈ box (a+3) (b+2), best d t z := by
  obtain ⟨hl,hu⟩ := R.direct ha hd he s W h
  have hg := aggregate_gap a b s _ (R.mix s W) hi hd he (prepared_window a b s hc) (R.discrete _ _)
  have hs : OddCoverMargin.size (a+3) (b+2) = 675 * (3^a * 5^b : ℝ) := by
    unfold OddCoverMargin.size
    rw [pow_add,pow_add]
    ring
  rw [hs]
  unfold Region.bill at hu
  change _ < ∑ z ∈ plane a b, best d t z
  linarith only [hl,hu,hg]

def Direct14 : Prop :=
  ∀ (F : Frame) (S : Site F) (P : LowPositions (OddCoverMargin.count compact14)),
    ∃ (s : ℕ) (W : Rule), S.good 18 12 (depths compact14) P s W

theorem goal_of_direct (h : Direct14) : Goal13 := by
  apply goal_of_compact
  intro P
  have ha : ∀ i, depths compact14 i 0 ≤ 18+3 := fun i => bounded compact14 i 0
  have hb : ∀ i, depths compact14 i 1 ≤ 12+2 := fun i => bounded compact14 i 1
  obtain ⟨F,hc,⟨R⟩,_⟩ := region_geometry _ (anchors compact14 P) 18 12
    (inj_depths compact14) (nonzero compact14) ha hb
  obtain ⟨s,W,hW⟩ := h F R.toSite (low (anchors compact14 P))
  exact R.direct_test hc (by decide) (inj_depths compact14) ha hb s W hW

theorem rank_ten_of_direct (h : Direct14) {L : ℕ} {a : Fin L → ℤ} {m : Fin L → ℕ}
    (c : OddCoverBridge.Cover a m) : 10 ≤ (univ.lcm m).primeFactors.card :=
  rank_ten_of_full (goal_of_direct h) c

end
end OddCoverShape
#print axioms OddCoverShape.Region.direct_test
#print axioms OddCoverShape.goal_of_direct
#print axioms OddCoverShape.rank_ten_of_direct
#check OddCoverShape.rank_ten_of_direct
