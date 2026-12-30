import Positive15

namespace OddCoverGroups
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverAnalytic OddCoverTriple
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 7000
variable {n : ℕ} {d : Table n} {K : Finset (Fin n)}

def later (d : Table n) (i : Fin n) (k : Fin 3) (x y : ℝ) (f : ℕ → ℝ) :=
  let q := axisK d (knob k) (knob_le k)
  ∑ j ∈ q.levels, ((if j = 0 then gamma7 (knob k) x y else 1)*q.law 1 j) *
    future i (rest d) (j+1) q.d (keep q univ j) f

theorem later_pos (d : Table n) (i : Fin n) (k : Fin 3) {x y : ℝ}
    (hx : x ≤ 4) (hy : y ≤ 4) : Positive (later d i k x y) := by
  let q := axisK d (knob k) (knob_le k)
  have hc : ∀ r ∈ rest d, Correct r (threshold r.p) := correct_later7 d 0 (knob_le k) 0 0
  change Positive (fun f => later d i k x y f)
  unfold later
  refine Positive.sum _ fun j hj =>
    Positive.smul (mul_nonneg ?_ (q.law_nonneg q.total j hj)) (future_pos _ hc (Nat.succ_pos _) _ _)
  split
  · exact (gamma7_bounds (knob_le k) hx hy).1
  · exact zero_le_one

theorem expand_later (hk : Reps d K) (W : Fin n → ℝ) (k : Fin 3) (x y : ℝ) :
    marginal7 d W (knob k) (knob_le k) x y = startK d W (knob k) x y +
      ∑ i ∈ K, later d i k x y (ramp (groupCount d W i)) := by
  let q := axisK d (knob k) (knob_le k)
  have H (j : ℕ) : Track d (rest d) (j+1) q.d (keep q univ j) := by
    have he : extend q j (fun _ => 0) = q.d := by funext i;simp [extend]
    have HH : Track d (rest d) (1*(j+1)) (extend q j (fun _ => 0)) (keep q univ j) :=
      (start d (plan7 (knob k) (knob_le k) 0)).step j
    rw [he,one_mul] at HH
    exact HH
  have hu (j : ℕ) : q.accept j W = mask (keep q univ j) W := mask_all _ _ _
  change startK d W (knob k) x y + (∑ j ∈ q.levels,
    ((if j = 0 then gamma7 (knob k) x y else 1)*q.law 1 j) *
      marginal univ (rest d) (j+1) q.d (q.accept j W)) = _
  simp only [hu, marginal_groups (H _) hk, mul_sum]
  rw [sum_comm]
  rfl

def mix (W : Rule) (z : Grid) (k : Fin 3) :=
  W.w z k / (1-universal (knob k))

lemma mix_nn (W : Rule) (z : Grid) (k : Fin 3) : 0 ≤ mix W z k :=
  div_nonneg (W.nn z k) (sub_nonneg.mpr (universal_small k).le)

def after (d : Table n) (W : Rule) (i : Fin n) (z : Grid) (f : ℕ → ℝ) :=
  ∑ k, mix W z k * later d i k (W.x z).val (W.y z).val f

def before (W : Rule) (e : ℕ) (z : Grid) (f : ℕ → ℝ) :=
  ∑ k, mix W z k * (geom7 e * f (k.val+1) / (6-knob k))

lemma positive_sum {α : Type} (S : Finset α) {B : α → Tariff}
    (h : ∀ i ∈ S, Positive (B i)) : Positive (fun f => ∑ i ∈ S, B i f) := by
  refine ⟨fun t => sum_le_sum fun i hi => (h i hi).order t,?_⟩
  intro a b f g
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i hi => (h i hi).linear a b f g

theorem after_pos (d : Table n) (W : Rule) (i : Fin n) (z : Grid) :
    Positive (after d W i z) := by
  change Positive (fun f => after d W i z f)
  unfold after
  refine positive_sum _ fun k _ => Positive.smul (mix_nn W z k) (later_pos _ _ _ ?_ ?_)
  · exact_mod_cast (show (W.x z).val ≤ 4 by omega)
  · exact_mod_cast (show (W.y z).val ≤ 4 by omega)

theorem before_pos (W : Rule) (e : ℕ) (z : Grid) : Positive (before W e z) := by
  change Positive (fun f => before W e z f)
  unfold before
  refine positive_sum _ fun k _ => Positive.smul (mix_nn W z k) (Positive.div ?_
    (Positive.smul (by unfold geom7;positivity) (Positive.eval _)))
  linarith [knob_le k]

theorem rate_eq (hk : Reps d K) (W : Rule) (z : Grid) (w : Fin n → ℝ) :
    W.rate z d w =
    (∑ e ∈ range (height7 d), before W e z
      (ramp (completed7 d w (W.x z).val (W.y z).val e))) +
    ∑ i ∈ K, after d W i z (ramp (groupCount d w i)) := by
  unfold Rule.rate before after
  conv_rhs => lhs; rw [sum_comm]
  conv_rhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [expand_later hk,← mul_sum,← mul_sum,← mul_add]
  have he (x : ℝ) : ramp x (k.val+1) = max (x-knob k) 0 := by simp [ramp,knob]
  simp only [startK,he,← sum_div,mix]
  ring

end
end OddCoverGroups
#print axioms OddCoverGroups.rate_eq
#print axioms OddCoverGroups.before_pos
#print axioms OddCoverGroups.after_pos
