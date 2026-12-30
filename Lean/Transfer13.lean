import PressureBound13

/-!
# Transfer under arbitrary nonnegative additional labels

The atom at level zero need not be monotone when the cap changes.
First apply exact accounting for the original cap. Only then compare the
tail weights, which are monotone in the cap. No multiplicity hypothesis.
-/
namespace OddCoverTriple
open OddCoverMixed OddCoverLive OddCoverAnalytic OddCoverBridge Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
variable {n : ℕ}

def axisK (d : Table n) (k : ℝ) (hk : k ≤ 3) :=
  (axis d 0 (plan7 k hk 0) 2).eraseTarget

def startK (d : Table n) (v : Fin n → ℝ) (k x y : ℝ) :=
  (∑ e ∈ range (height7 d), geom7 e * max (completed7 d v x y e - k) 0)/(6-k)

theorem expandK (d : Table n) (v : Fin n → ℝ) (k : ℝ) (hk : k ≤ 3) (x y : ℝ) :
    explicit7 d v k hk x y = startK d v k x y +
      ∑ j ∈ (axisK d k hk).levels, ((if j = 0 then gamma7 k x y else 1) *
        (axisK d k hk).law 1 j) * charge univ (rest d) ((axisK d k hk).accept j v) := by
  rfl

lemma initial_extra (d : Table n) (v u : Fin n → ℝ) (hu : ∀ i, 0 ≤ u i)
    (k : ℝ) (hk : k ≤ 3) (x y : ℝ) :
    startK d (v+u) k x y ≤ startK d v k x y + direct (axisK d k hk) (rest d) u := by
  have hden : 0 < 6 - k := by linarith
  have he : direct (axisK d k hk) (rest d) u = (6*raw7 d u)/(6-k) := by
    change cap7 k * ∑ i ∈ endpoints (axisK d k hk) (rest d) univ,
      u i / (↑(7:ℕ):ℝ)^d i 2 = _
    have hm : endpoints (axisK d k hk) (rest d) univ = ends7 d := by
      ext i
      simp [endpoints,active,rest,later7,after11,axisK,axis,Axis.eraseTarget,ends7,
        or_and_right,exists_or]
    rw [hm,cap7,div_mul_eq_mul_div]
    rfl
  rw [he,raw7_sum,startK,startK,← add_div,← sum_add_distrib]
  apply div_le_div_of_nonneg_right _ hden.le
  refine sum_le_sum fun e _ => ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by unfold geom7; positivity)
  have hz : 0 ≤ count7 d u e := sum_nonneg fun i _ => by split <;> simp [hu i]
  apply max_le _ (add_nonneg (le_max_right _ _) hz)
  refine le_trans ?_ (add_le_add (le_max_left _ _) le_rfl)
  rw [completed7,completed7,sum_count]
  have a := le_max_left (count7 d v e) (1+mark7 x y e)
  have b := le_max_right (count7 d v e) (1+mark7 x y e)
  rw [sub_le_iff_le_add]
  exact max_le (by linarith) (by linarith)

lemma axisK_extra (d : Table n) (u : Fin n → ℝ) (hu : ∀ i, 0 ≤ u i)
    (k : ℝ) (hk : k ≤ 3) :
    extra (axisK d k hk :: rest d) u ≤ extra (seven d :: rest d) u := by
  have hc : cap7 k ≤ cap7 3 := by
    rw [show cap7 3 = 2 by norm_num [cap7],cap7]
    exact (div_le_iff₀ (by linarith : 0 < 6-k)).mpr (by linarith)
  have htail (m : ℕ) : (axisK d k hk).tail 1 m ≤ (seven d).tail 1 m := by
    unfold Axis.tail
    change (if m ≤ (seven d).H then (if m = 0 then 1 else cap7 k / (7:ℕ)^m) else 0) ≤
      (if m ≤ (seven d).H then (if m = 0 then 1 else cap7 3 / (7:ℕ)^m) else 0)
    split_ifs <;> first | exact le_rfl | exact div_le_div_of_nonneg_right hc (by positivity)
  unfold extra
  refine sum_le_sum fun i _ => ?_
  have ha : active (axisK d k hk :: rest d) i ↔ active (seven d :: rest d) i := by
    simp only [active,List.mem_cons,or_and_right,exists_or,exists_eq_left]
    rfl
  rw [ha]
  split
  · apply mul_le_mul_of_nonneg_right _ (hu _)
    exact mul_le_mul_of_nonneg_right (htail (d i 2)) (weight_nn _ _)
  · exact le_rfl

theorem transfer_cap (d : Table n) (v u : Fin n → ℝ) (hu : ∀ i, 0 ≤ u i)
    (k : ℝ) (hk : k ≤ 3) {x y : ℝ} (hx : x ≤ 4) (hy : y ≤ 4) :
    explicit7 d (v+u) k hk x y ≤
      explicit7 d v k hk x y + extra (seven d :: rest d) u := by
  refine le_trans ?_ (add_le_add le_rfl (axisK_extra d u hu k hk))
  rw [expandK,expandK,← accounting,add_add_add_comm,← sum_add_distrib]
  refine add_le_add (initial_extra d v u hu k hk x y) (sum_le_sum fun j hj => ?_)
  let q := axisK d k hk
  let g := if j = 0 then gamma7 k x y else 1
  have hg : 0 ≤ g ∧ g ≤ 1 := by
    unfold g
    split
    · exact gamma7_bounds hk hx hy
    · exact ⟨zero_le_one, le_rfl⟩
  have hl := q.law_nonneg q.total j hj
  have ha : q.accept j (v+u) = q.accept j v + q.accept j u := by
    funext i
    simp only [Axis.accept,Pi.add_apply]
    split <;> simp
  have hn : 0 ≤ extra (rest d) (q.accept j u) :=
    sum_nonneg fun i _ => by
      split
      · exact mul_nonneg (weight_nn _ _) (q.accept_nn j hu _)
      · exact le_rfl
  change (g*q.law 1 j) * charge univ (rest d) (q.accept j (v+u)) ≤ _
  rw [ha]
  refine le_trans (mul_le_mul_of_nonneg_left
    (additive_price (rest d) _ _ (q.accept_nn j hu)) (mul_nonneg hg.1 hl)) ?_
  rw [mul_add]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hl hg.2) hn)

theorem transfer (d : Table n) (v u : Fin n → ℝ) (hu : ∀ i, 0 ≤ u i)
    (i : Fin 3) {x y : ℝ} (hx : x ≤ 4) (hy : y ≤ 4) :
    explicit7 d (v+u) (knob i) (knob_le i) x y ≤
      explicit7 d v (knob i) (knob_le i) x y + extra (seven d :: rest d) u :=
  transfer_cap d v u hu (knob i) (knob_le i) hx hy

end
end OddCoverTriple
#print axioms OddCoverTriple.transfer_cap
#print axioms OddCoverTriple.transfer
