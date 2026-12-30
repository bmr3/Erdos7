import Finite13

namespace OddCoverMargin
open OddCoverLive OddCoverMixed OddCoverTriple OddCoverAnalytic OddCoverBridge Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

def short : Height := ![6,4,3,2,2,2,2,2,2]
def fine : Height := ![29,20,16,13,12,11,11,10,10]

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

theorem short_bound : tailCost short < 19749 / 1000000 := by
  rw [formula,nine_sum,nine_prod]
  simp only [show short 0 = 6 by rfl,
    show short 1 = 4 by rfl,
    show short 2 = 3 by rfl,
    show short 3 = 2 by rfl,
    show short 4 = 2 by rfl,
    show short 5 = 2 by rfl,
    show short 6 = 2 by rfl,
    show short 7 = 2 by rfl,
    show short 8 = 2 by rfl,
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

theorem fine_bound : tailCost fine < 1 / 5000000000000 := by
  rw [formula,nine_sum,nine_prod]
  simp only [show fine 0 = 29 by rfl,
    show fine 1 = 20 by rfl,
    show fine 2 = 16 by rfl,
    show fine 3 = 13 by rfl,
    show fine 4 = 12 by rfl,
    show fine 5 = 11 by rfl,
    show fine 6 = 11 by rfl,
    show fine 7 = 10 by rfl,
    show fine 8 = 10 by rfl,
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

theorem short_pass : tailCost short ≤ cutoff/8 :=
  short_bound.le.trans (by norm_num [cutoff])

theorem layouts_of_fine (test : FiniteTest fine (1 / 5000000000000)) :
    CoversLayouts OddCoverAudit.rows := covers_of_finite fine_bound.le test

end
end OddCoverMargin
#print axioms OddCoverMargin.short_bound
#print axioms OddCoverMargin.fine_bound
#print axioms OddCoverMargin.layouts_of_fine
