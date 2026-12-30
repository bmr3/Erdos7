import Lifting14
/-! Quantitative lifting for two different windows. The upper window
needs to be larger only on the first two axes. -/
namespace OddCoverMargin
open OddCoverLive OddCoverMixed OddCoverTriple OddCoverAnalytic OddCoverBridge Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
def compact14 : Height := ![21, 14, 12, 9, 9, 8, 7, 7, 7]
private def mult (j : Fin 9) := (plan7 3 le_rfl 0).c j / ((minimal j:ℝ)-1)
private lemma nine_sum (f : Fin 9 → ℝ) :
    ∑ j, f j = f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + f 8))))))) := by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  rfl
private lemma nine_prod (f : Fin 9 → ℝ) :
    ∏ j, f j = f 0 * (f 1 * (f 2 * (f 3 * (f 4 * (f 5 * (f 6 * (f 7 * f 8))))))) := by
  simp only [Fin.prod_univ_succ,Fin.prod_univ_zero,mul_one]
  rfl

private lemma formula (H : Height) :
    tailCost H = (∑ j, mult j / (minimal j:ℝ)^H j / (1+mult j)) *
      ∏ k, (1 + mult k) := by
  unfold tailCost
  rw [sum_mul]
  refine sum_congr rfl fun j _ => ?_
  have hm : 0 ≤ mult j :=
    div_nonneg ((plan7 3 le_rfl 0).hc j) (sub_nonneg.mpr (min_gt_one j).le)
  rw [← mul_prod_erase _ (fun k => 1+mult k) (mem_univ j),← mul_assoc,
    div_mul_cancel₀ _ (by positivity : 1+mult j ≠ 0)]
  rfl

theorem compact14_bound : tailCost compact14 < 1 / 703125000 - 1 / 5000000000000 := by
  rw [formula,nine_sum,nine_prod]
  simp only [show compact14 0 = 21 by rfl,
    show compact14 1 = 14 by rfl,
    show compact14 2 = 12 by rfl,
    show compact14 3 = 9 by rfl,
    show compact14 4 = 9 by rfl,
    show compact14 5 = 8 by rfl,
    show compact14 6 = 7 by rfl,
    show compact14 7 = 7 by rfl,
    show compact14 8 = 7 by rfl,
    show mult 0 = 1/((↑(3:ℕ):ℝ)-1) by rfl,
    show mult 1 = 1/((↑(5:ℕ):ℝ)-1) by rfl,
    show mult 2 = (cap7 3)/((↑(7:ℕ):ℝ)-1) by rfl,
    show mult 3 = (5/3)/((↑(11:ℕ):ℝ)-1) by rfl,
    show mult 4 = (3/2)/((↑(13:ℕ):ℝ)-1) by rfl,
    show mult 5 = (8/5)/((↑(17:ℕ):ℝ)-1) by rfl,
    show mult 6 = (9/5)/((↑(19:ℕ):ℝ)-1) by rfl,
    show mult 7 = (11/5)/((↑(23:ℕ):ℝ)-1) by rfl,
    show mult 8 = (7/3)/((↑(29:ℕ):ℝ)-1) by rfl,
    show minimal 0 = 3 by rfl,
    show minimal 1 = 5 by rfl,
    show minimal 2 = 7 by rfl,
    show minimal 3 = 11 by rfl,
    show minimal 4 = 13 by rfl,
    show minimal 5 = 17 by rfl,
    show minimal 6 = 19 by rfl,
    show minimal 7 = 23 by rfl,
    show minimal 8 = 29 by rfl]
  norm_num [cap7]


theorem goal_of_compact (h : FullTest compact14 (1 / 703125000)) : Goal13 :=
  enlarge (H:=compact14) (G:=fine) (by decide) (by decide)
    (by linarith only [compact14_bound]) h

open OddCoverQuantitative
theorem goal_of_compact_spatial (h : SpatialTest compact14 18 12) : Goal13 :=
  goal_of_compact (full_of_spatial rfl rfl h)

theorem layouts_of_compact_spatial (h : SpatialTest compact14 18 12) :
    CoversLayouts OddCoverAudit.rows := layouts_of_full (goal_of_compact_spatial h)

theorem rank_ten_of_compact_spatial (h : SpatialTest compact14 18 12)
    {L : ℕ} {a : Fin L → ℤ} {m : Fin L → ℕ} (c : Cover a m) :
    10 ≤ (univ.lcm m).primeFactors.card := rank_ten_of_full (goal_of_compact_spatial h) c
end
end OddCoverMargin
#print axioms OddCoverMargin.compact14_bound
#print axioms OddCoverMargin.goal_of_compact
#print axioms OddCoverMargin.layouts_of_compact_spatial
#print axioms OddCoverMargin.rank_ten_of_compact_spatial
