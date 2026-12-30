import Table14

/-! The unweighted early stage has an absolute reserve before averaging
over the 140 vertices. Each row loses mass on at most four cells. A column
has at most five cells and a block has at most three. -/

namespace OddCoverShape
open Finset OddCoverMixed OddCoverLive
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private theorem fibers : ∀ b r c, (b,r,c) ∈ forms →
    (∀ i, ((cells b r c).filter fun z => i = z.1).card ≤ 4) ∧
    (∀ k, ((cells b r c).filter fun z => k = z.2).card ≤ 5) ∧
    (∀ u, ((cells b r c).filter fun z => u = blockNumber b (branch z.1,z.2)).card ≤ 3) :=
  by decide +kernel

variable {F : Frame}

private lemma row_count (F : Frame) (i : Row) :
    ((F.active.filter fun z => i = z.1).card : ℝ) ≤ 4 := by
  exact_mod_cast (fibers _ _ _ F.form).1 i

private lemma col_count (F : Frame) (k : Col) :
    ((F.active.filter fun z => k = z.2).card : ℝ) ≤ 5 := by
  exact_mod_cast (fibers _ _ _ F.form).2.1 k

private lemma block_count (F : Frame) (u : Block) :
    ((F.active.filter fun z => u = F.block z).card : ℝ) ≤ 3 := by
  exact_mod_cast (fibers _ _ _ F.form).2.2 u

lemma Site.vx_sum_zero (S : Site F) (i : Row) :
    (∑ z ∈ F.active, S.vx 0 z i) ≤ 2 := by
  simp only [Site.vx,Site.horizontal,OddCoverClip.horizontal,xInd,decide_eq_true_eq,
    lt_self_iff_false, false_and, if_false, add_zero, ← sum_div, sum_add_distrib,
    ← sum_filter, sum_const, nsmul_eq_mul]
  linarith only [row_count F S.row,row_count F i]

lemma Site.vy_sum_zero (S : Site F) (j : VertY) :
    (∑ z ∈ F.active, S.vy 0 z j) ≤ 2 := by
  simp only [Site.vy,Site.vertical,OddCoverClip.vertical,cInd,bInd,decide_eq_true_eq,
    Nat.not_lt_zero, false_and, if_false, add_zero, ← sum_div, sum_add_distrib,
    ← sum_filter, sum_const, nsmul_eq_mul]
  linarith only [col_count F S.col,col_count F j.1,block_count F S.bl,block_count F j.2]

theorem Site.funds_floor_strong (S : Site F) (W : Rule)
    (hw : ∀ z ∈ F.active, W.mass z = 1) (i : Row) (j : VertY) :
    89/8 ≤ S.funds 0 W i j := by
  have h (z : Grid) (hz : z ∈ F.active) :
      1 - S.vx 0 z i - S.vy 0 z j ≤ (1-S.vx 0 z i)*(1-S.vy 0 z j)*W.mass z := by
    have hx : 0 ≤ S.vx 0 z i :=
      (OddCoverClip.horizontal_bounds _ _ (xInd_bounds z i).1 (xInd_bounds z i).2).1
    have hy : 0 ≤ S.vy 0 z j :=
      (OddCoverClip.vertical_bounds _ _ _ (cInd_bounds z j).1 (cInd_bounds z j).2
        (bInd_bounds F z j).1 (bInd_bounds F z j).2).1
    rw [hw z hz]
    linarith only [mul_nonneg hx hy]
  have hl := sum_le_sum h
  rw [sum_sub_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one] at hl
  have hc : (16:ℝ) ≤ F.active.card := by
    rw [Frame.active,form_size _ _ _ F.form]
    split <;> norm_num
  unfold Site.funds
  norm_num [cost]
  linarith only [hl,hc,S.vx_sum_zero i,S.vy_sum_zero j]

theorem Site.funds_floor (S : Site F) (W : Rule)
    (hw : ∀ z ∈ F.active, W.mass z = 1) (i : Row) (j : VertY) :
    20/3 ≤ S.funds 0 W i j :=
  le_trans (by norm_num) (S.funds_floor_strong W hw i j)

variable {n a b : ℕ} {d t : Table n}

theorem Region.reserve_floor_strong (R : Region F d t a b) (W : Rule)
    (hw : ∀ z ∈ F.active, W.mass z = 1) :
    (1335/8) * ((3:ℝ)^a * 5^b) ≤ reserve a b 0 (window a b 0 d t F) (R.mix 0 W) := by
  rw [R.reserve_eq]
  calc
    _ = cellArea a b * ∑ i, ∑ j, R.p i * R.q j * (89/8) := by
      simp only [← sum_mul, R.probability, cellArea, pow_succ]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sum_le_sum fun i _ => sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (R.funds_floor_strong W hw i j)
          (mul_nonneg (R.p_nn _) (R.q_nn _))) (by unfold cellArea; positivity)

theorem Region.reserve_floor (R : Region F d t a b) (W : Rule)
    (hw : ∀ z ∈ F.active, W.mass z = 1) :
    100 * ((3:ℝ)^a * 5^b) ≤ reserve a b 0 (window a b 0 d t F) (R.mix 0 W) :=
  le_trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
    (R.reserve_floor_strong W hw)

end
end OddCoverShape
#print axioms OddCoverShape.Site.funds_floor
#print axioms OddCoverShape.Region.reserve_floor
