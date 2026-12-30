import CompactProfile15

/-! Entry point for the upper cost computation. The terms in the
second sum of rate_le are independent of every axis height. -/
namespace OddCoverSlots
open Finset OddCoverLive OddCoverAnalytic OddCoverGroups OddCoverTriple OddCoverShape OddCoverMixed
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 6000
variable {n : ℕ} {d : Table n} {K : Finset (Fin n)}

lemma grow_track (N : ℕ) {qs : List (Axis (Fin n))} {m : ℕ} {b : Fin n → ℕ}
    {M : Finset (Fin n)} (H : Track d qs m b M) :
    Track d (qs.map (grow N)) m b M := by
  refine ⟨H.pos,H.bound,?_,?_⟩
  · intro i l h
    obtain ⟨hb,hm,hq⟩ := H.respects i l h
    refine ⟨hb,hm,fun r hr => ?_⟩
    obtain ⟨q,hq',rfl⟩ := List.mem_map.mp hr
    exact hq q hq'
  · intro i hi l hl he hq
    exact H.separates i hi l hl he fun r hr => hq (grow N r) (List.mem_map_of_mem hr)

theorem grown7_eq (N : ℕ) (hN : 15 ≤ N) (hk : Reps d K)
    (W : Fin n → ℝ) (k : Fin 3) (x y : ℝ) :
    grown7 N d W (knob k) (knob_le k) x y = startK d W (knob k) x y +
      ∑ i ∈ K, compactLater d i k x y (ramp (groupCount d W i)) := by
  let q := grow N (axisK d (knob k) (knob_le k))
  let qs := (rest d).map (grow N)
  have H (j : ℕ) : Track d qs (j+1) q.d (keep q univ j) := by
    have he : extend q j (fun _ => 0) = q.d := by funext i;simp [extend]
    have hh : Track d (q :: qs) 1 (fun _ => 0) univ :=
      grow_track N (start d (plan7 (knob k) (knob_le k) 0))
    have hh' := hh.step j
    rw [he,one_mul] at hh'
    exact hh'
  have hu (j : ℕ) : q.accept j W = mask (keep q univ j) W := mask_all _ _ _
  change startK d W (knob k) x y + (∑ j ∈ q.levels,
    ((if j = 0 then gamma7 (knob k) x y else 1)*q.law 1 j) *
      marginal univ qs (j+1) q.d (q.accept j W)) = _
  simp only [hu,marginal_groups (H _) hk,mul_sum,compactLater_eq N hN]
  rw [sum_comm]

theorem rate_le (hk : Reps d K) (W : Rule) (z : Grid) (w : Fin n → ℝ) :
    W.rate z d w ≤
    (∑ e ∈ range (height7 d), before W e z
      (ramp (completed7 d w (W.x z).val (W.y z).val e))) +
    ∑ i ∈ K, compactAfter d W i z (ramp (groupCount d w i)) := by
  unfold Rule.rate before compactAfter
  conv_rhs => lhs; rw [sum_comm]
  conv_rhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  rw [← mul_sum,← mul_sum,← mul_add]
  have he (x : ℝ) : ramp x (k.val+1) = max (x-knob k) 0 := by simp [ramp,knob]
  have hx : ((W.x z).val:ℝ) ≤ 4 := by exact_mod_cast (show (W.x z).val ≤ 4 by omega)
  have hy : ((W.y z).val:ℝ) ≤ 4 := by exact_mod_cast (show (W.y z).val ≤ 4 by omega)
  have h := marginal7_le_grown 15 d w (knob_le k) hx hy
  rw [grown7_eq 15 le_rfl hk] at h
  simp only [startK,he,← sum_div] at h ⊢
  rw [← mul_div_assoc, mul_comm (W.w z k), mul_div_assoc, mul_comm]
  exact mul_le_mul_of_nonneg_left h (mix_nn W z k)

end
end OddCoverSlots
#print axioms OddCoverSlots.grown7_eq
#print axioms OddCoverSlots.rate_le
