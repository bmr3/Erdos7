import Triple13

namespace OddCoverTriple
open OddCoverMixed OddCoverLive OddCoverAnalytic Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
variable {ι : Type*} [Fintype ι]

def step (p : ℕ) (c : ℝ) (B : Bound) : Bound :=
  let k := threshold p
  let t := (min k 6 : ℕ)
  let d := denom p k
  let D := next p c B
  ⟨D.slope + 3/d, D.intercept - (t:ℝ)/d, D.adjust + ((t:ℝ)-3)/d⟩

def model : List (Axis ι) → Bound
  | [] => ⟨0,0,0⟩
  | q::qs => step q.p q.c (model qs)

def Regular (qs : List (Axis ι)) :=
  ∀ q ∈ qs, Correct q (threshold q.p) ∧ 1 ≤ q.H ∧ 3 ≤ threshold q.p

lemma skip {q : Axis ι} {qs : List (Axis ι)} (h : Regular (q::qs)) : Regular qs :=
  fun r hr => h r (List.mem_cons_of_mem _ hr)

lemma slope_nn (qs : List (Axis ι)) (h : Regular qs) : 0 ≤ (model qs).slope := by
  induction qs with
  | nil => exact le_rfl
  | cons q qs ih =>
    have hp : (1:ℝ) < q.p := by exact_mod_cast q.hp
    have hd := (h q (List.mem_cons_self ..)).1.2.1
    have hc := q.hc
    have hb := ih (skip h)
    change 0 ≤ (model qs).slope * (1+q.c/((q.p:ℝ)-1)) + 3 / denom q.p (threshold q.p)
    have hpos := sub_pos.mpr hp
    positivity

lemma scalar {m k : ℕ} {d : ℝ} (hm : 0 < m) (hk : 3 ≤ k) (hd : 0 < d) :
    max ((3*(m:ℝ)-k)/d) 0 ≤ (3*m-(min k 6 : ℕ))/d +
      if m = 1 then (((min k 6 : ℕ):ℝ)-3)/d else 0 := by
  have h1 : (((min k 6 : ℕ):ℝ)) ≤ k := by exact_mod_cast min_le_left k 6
  have h2 : (((min k 6 : ℕ):ℝ)) ≤ 6 := by exact_mod_cast min_le_right k 6
  have h3 : (3:ℝ) ≤ k := by exact_mod_cast hk
  by_cases he : m = 1
  · subst m
    rw [if_pos rfl, ← add_div, Nat.cast_one]
    apply max_le
    · exact div_le_div_of_nonneg_right (by linarith) hd.le
    · exact div_nonneg (by linarith) hd.le
  · have h4 : (2:ℝ) ≤ m := by exact_mod_cast (by omega : 2 ≤ m)
    rw [if_neg he,add_zero]
    apply max_le
    · exact div_le_div_of_nonneg_right (by linarith) hd.le
    · exact div_nonneg (by linarith) hd.le

lemma price_step {q : Axis ι} {qs : List (Axis ι)} {w : ι → ℝ} {m : ℕ}
    (h : Regular (q::qs)) (hw : ∀ i, 0 ≤ w i) (hm : 0 < m)
    (hl : Limited (q::qs) w m) (B : Bound) :
    q.loss (endpoints q qs univ) w + (next q.p q.c B).eval m ≤
      (step q.p q.c B).eval m := by
  let k := threshold q.p
  let d := denom q.p k
  obtain ⟨⟨hz,hd,hc⟩,_,hk⟩ := h q (List.mem_cons_self ..)
  have hb := endpoint_budget hl hw hz
  have hloss : q.loss (endpoints q qs univ) w ≤ max ((3*(m:ℝ)-k)/d) 0 := by
    apply max_le_max _ le_rfl
    rw [hc, le_div_iff₀ (show 0 < d from hd)]
    change (1-((q.p:ℝ)-1)/d + ((q.p:ℝ)-1)/d * q.budget _ _) * d ≤ _
    rw [add_mul, sub_mul, one_mul, div_mul_cancel₀ _ hd.ne',
        mul_right_comm _ (q.budget _ _), div_mul_cancel₀ _ hd.ne']
    dsimp only [d,denom,k]
    linarith
  have ht := hloss.trans (scalar hm hk hd)
  refine (add_le_add ht le_rfl).trans_eq ?_
  simp only [d,k,step,Bound.eval]
  split_ifs <;> ring

theorem price_bound (qs : List (Axis ι)) (h : Regular qs) {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) {m : ℕ} (hm : 0 < m) (hl : Limited qs w m) :
    charge univ qs w ≤ (model qs).eval m := by
  induction qs generalizing m w with
  | nil => simp [charge,model,Bound.eval]
  | cons q qs ih =>
    have hs := skip h
    rw [charge,model]
    refine le_trans (add_le_add le_rfl ?_) (price_step h hw hm hl (model qs))
    refine le_trans ?_ (future q (h q (List.mem_cons_self ..)).2.1
      (model qs) (slope_nn qs hs) hm)
    refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (q.law_nonneg q.total j hj)
    exact ih hs (q.accept_nn j hw) (Nat.mul_pos hm (Nat.succ_pos _)) (limited_step hl j)

end
end OddCoverTriple
#print axioms OddCoverTriple.price_bound
