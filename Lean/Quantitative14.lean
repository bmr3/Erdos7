import Full13

/-! A quantitative form of the spatial reduction. The loss due to offsets
is less than a factor of 2.1 uniformly for all three choices. -/
namespace OddCoverQuantitative
open Finset OddCoverLive OddCoverMixed OddCoverMargin OddCoverIntegral OddCoverAnalytic
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 5500
variable {n : ℕ} {d t : Table n}
theorem uniform_offset (i : Fin 3) : universal (knob i) < 13/25 := by
  let C := plan7 (knob i) (knob_le i) 0
  let p := (axis (0 : Table 0) 0 C 2).eraseTarget
  let qs := later7 (0 : Table 0) C
  have hc : ∀ q ∈ qs, Correct q (threshold q.p) := correct_later7 _ 0 (knob_le i) 0 0
  have h := ordinary_line p (stable_charges qs hc) (major_line qs hc) 1 (by decide)
  have eq : ordinary p (charges (profile qs)) 1 = universal (knob i) := by rfl
  rw [eq] at h
  apply lt_of_le_of_lt h
  let D : List (ℕ × ℝ) := [(11,5/3),(13,3/2),(17,8/5),(19,9/5),(23,11/5),(29,7/3)]
  change (major D).1 * (1 + cap7 (knob i) / ((7:ℝ)-1)) * (↑(1:ℕ) : ℝ) + (major D).2 < 13/25
  have H : major D = ((57121:ℝ)/64000, -(27:ℝ)/40) := by norm_num [D,major,threshold,denom]
  rw [H]
  fin_cases i <;> norm_num [cap7,knob]

def Discrete (m : Mix) (U : Finset Point) :=
  ∀ z ∈ U, ∃ x y : Fin 5, m.x z = (x.val:ℝ) ∧ m.y z = (y.val:ℝ)

lemma best_nn (d t : Table n) (z : Point) : 0 ≤ best d t z := by
  refine le_trans ?_ (le_sup' (margin d t z) (mem_univ ((0,0,0) : Choice)))
  unfold margin; split
  · exact le_min zero_le_one (le_max_left _ _)
  · exact le_rfl

lemma price_nn (d t : Table n) (z : Point) (i : Fin 3) {x y : ℝ}
    (hx : x ≤ 4) (hy : y ≤ 4) : 0 ≤ localPrice d t i x y z := by
  let k := knob i
  have hk := knob_le i
  let q := OddCoverTriple.axisK d k hk
  rw [localPrice,OddCoverTriple.expandK,OddCoverTriple.startK]
  refine add_nonneg (div_nonneg (sum_nonneg fun j _ =>
    mul_nonneg (by unfold geom7; positivity) (le_max_right _ _)) (by linarith)) ?_
  refine sum_nonneg fun j hj => mul_nonneg (mul_nonneg ?_ (q.law_nonneg q.total j hj))
    (charge_nn12 _ _ _)
  split
  · exact (gamma7_bounds hk hx hy).1
  · exact zero_le_one

lemma net_gap {c o B : ℝ} (ho : o < 13/25) (hb : 0 ≤ B)
    (h : 1-c ≤ B) : 1 ≤ net c o + (25/12)*B := by
  have hp : 0 < 1-o := by linarith
  rw [← sub_le_iff_le_add,net, le_div_iff₀ hp]
  nlinarith [mul_nonneg (show 0 ≤ 13/25-o by linarith) hb]

lemma point_gap (m : Mix) (z : Point)
    (hf : free d t z.1 z.2) {x y : Fin 5}
    (hx : m.x z = (x.val:ℝ)) (hy : m.y z = (y.val:ℝ)) :
    m.mass z ≤ (normalize m).bill d t z + (25/12)*best d t z := by
  rw [Mix.bill, if_pos hf]
  have hn := best_nn d t z
  have unit_gap (i : Fin 3) :
      m.wt z i ≤ (normalize m).wt z i *
        net (explicit7 d (weights d t z.1 z.2) (knob i) (knob_le i)
          ((normalize m).x z) ((normalize m).y z)) ((normalize m).off i) +
          m.wt z i * ((25/12)*best d t z) := by
    have hc : 1-localPrice d t i (m.x z) (m.y z) z ≤ best d t z := by
      refine le_trans ?_ (le_sup' (margin d t z) (mem_univ ((i,x,y) : Choice)))
      rw [margin,if_pos hf]
      exact le_min (sub_le_self _ (price_nn d t z i (m.hx z) (m.hy z)))
        (by rw [hx,hy];exact le_max_right _ _)
    have he := mul_le_mul_of_nonneg_left (net_gap (uniform_offset i) hn hc) (m.hw z i)
    rw [mul_one,mul_add] at he
    exact he
  have he := sum_le_sum (s:=univ) fun i _ => unit_gap i
  rw [sum_add_distrib,← sum_mul] at he
  exact he.trans (add_le_add le_rfl (mul_le_of_le_one_left (by positivity) (m.hw' z)))

theorem aggregate_gap (a b s : ℕ) (U : Finset Point) (m : Mix)
    (hi : Function.Injective d) (ha : ∀ k, d k 0 ≤ a+3) (hb : ∀ k, d k 1 ≤ b+2)
    (h : Prepared d t a b s U) (hm : Discrete m U) :
    reserve a b s U m < (∑ z ∈ U, marginalBill (normalize m) d t z) +
        (25/12) * ∑ z ∈ plane a b, best d t z := by
  have step (z : Point) (hz : z ∈ U) :
      m.mass z ≤ (marginalBill (normalize m) d t z + (25/12)*best d t z) +
        if z ∈ deleted a b s d t then 1 else 0 := by
    obtain ⟨x,y,hx,hy⟩ := hm z hz
    have hh := normalize_bound m d t z
    by_cases hf : free d t z.1 z.2
    · refine (point_gap m z hf hx hy).trans ?_
      exact le_add_of_le_of_nonneg (add_le_add hh le_rfl) (by split <;> norm_num)
    · have he : z ∈ deleted a b s d t :=
        Classical.byContradiction fun hc => hf (outside h hz hc)
      rw [Mix.bill,if_neg hf] at hh
      rw [if_pos he]
      exact (m.hw' z).trans (le_add_of_nonneg_left
        (add_nonneg hh (mul_nonneg (by norm_num) (best_nn _ _ _))))
  have aux := sum_le_sum step
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← sum_filter, sum_const,
    nsmul_eq_mul, mul_one] at aux
  have hsub : U.filter (fun z => z ∈ deleted a b s d t) ⊆ deleted a b s d t :=
    fun _ hz => (mem_filter.mp hz).2
  have ht := lt_of_le_of_lt (Nat.mul_le_mul_left 8 (card_le_card hsub)) (budget a b s d t hi ha hb)
  have ht' : (8:ℝ)*((U.filter fun z => z ∈ deleted a b s d t).card : ℝ) <
      (cost s : ℝ)*(3^a * 5^b) := by exact_mod_cast ht
  have hl : (∑ z ∈ U, best d t z) ≤ ∑ z ∈ plane a b, best d t z :=
    sum_le_sum_of_subset_of_nonneg h.1 (fun _ _ _ => best_nn _ _ _)
  unfold reserve
  linarith only [aux,ht',hl]

end
end OddCoverQuantitative
#print axioms OddCoverQuantitative.uniform_offset
#print axioms OddCoverQuantitative.aggregate_gap
