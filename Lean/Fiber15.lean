import LastTag15

/-! A finite family of distinct cofactor vectors with a common final
tag carries at most p/(p-1) total weight, independently of all heights. -/
namespace OddCoverSlots
open Finset OddCoverLive OddCoverAnalytic OddCoverGroups OddCoverShape OddCoverMixed
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

lemma lastTag_pos (v : Tail7) (i : Fin 7) : 0 < lastTag v i ↔ 0 < v i := by
  unfold lastTag
  split <;> omega

lemma lastIdx_tag (v : Tail7) : lastIdx (lastTag v) = lastIdx v := by
  simp only [lastIdx,lastTag_pos]

lemma lastTag_idem (v : Tail7) : lastTag (lastTag v) = lastTag v := by
  funext i
  rw [lastTag,lastIdx_tag]
  split
  · unfold lastTag
    split <;> omega
  · rfl

def extraPower (v : Tail7) := v (lastIdx v) - 1

lemma last_reconstruct (v : Tail7) :
    Function.update (lastTag v) (lastIdx v) (lastTag v (lastIdx v) + extraPower v) = v := by
  funext i
  by_cases h : i = lastIdx v
  · subst i
    rw [Function.update_self,lastTag,if_pos rfl,extraPower]
    omega
  · rw [Function.update_of_ne h,lastTag,if_neg h]

lemma last_injective {u v : Tail7} (he : lastTag u = lastTag v) (hx : extraPower u = extraPower v) : u = v := by
  have h : lastIdx u = lastIdx v := by rw [← lastIdx_tag u,he,lastIdx_tag]
  have hm := last_reconstruct u
  rw [he,h,hx,last_reconstruct v] at hm
  exact hm.symm

def lastMass (t : Tail7) : ℝ :=
  (primeAt (lastIdx t):ℝ)/((primeAt (lastIdx t):ℝ)-1)

lemma primeAt_gt (i : Fin 7) : 1 < primeAt i := by fin_cases i <;> decide

lemma geometric_finite (p : ℕ) (hp : 1 < p) (S : Finset ℕ) :
    (∑ j ∈ S, (1/(p:ℝ))^j) ≤ (p:ℝ)/((p:ℝ)-1) := by
  let N := S.sup id + 1
  have hS : S ⊆ range N := fun i hi =>
    mem_range.mpr (Nat.lt_succ_of_le (le_sup (f:=id) hi))
  have hp' : (1:ℝ) < p := by exact_mod_cast hp
  have hh : (0:ℝ) < p := by linarith
  have hk : 0 < 1-1/(p:ℝ) := by rw [sub_pos, div_lt_iff₀ hh,one_mul];exact hp'
  refine (sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => by positivity)).trans ?_
  apply le_of_mul_le_mul_right _ hk
  rw [show (p:ℝ)/((p:ℝ)-1)*(1-1/(p:ℝ)) = 1 by
    have : 0 < (p:ℝ)-1 := by linarith
    field_simp]
  have h := geom_sum_mul (1/(p:ℝ)) N
  have h0 : 0 ≤ (1/(p:ℝ))^N := by positivity
  linarith only [h,h0]

theorem lastWeight_sum (S : Finset Tail7) (t : Tail7)
    (h : ∀ v ∈ S, lastTag v = t) : (∑ v ∈ S, lastWeight v) ≤ lastMass t := by
  have hi : Set.InjOn extraPower S := fun _ hu _ hv he =>
    last_injective ((h _ hu).trans (h _ hv).symm) he
  have h' := geometric_finite _ (primeAt_gt (lastIdx t)) (S.image extraPower)
  rw [sum_image hi] at h'
  refine le_trans (sum_le_sum fun v hv => le_of_eq ?_) h'
  unfold lastWeight
  rw [← h v hv,lastIdx_tag]
  rfl

theorem sum_lastWeighted (S R : Finset Tail7) (g : Tail7 → ℝ)
    (ht : ∀ v ∈ S, lastTag v ∈ R) (hg : ∀ t ∈ R, 0 ≤ g t) :
    (∑ v ∈ S, lastWeight v * g (lastTag v)) ≤ ∑ t ∈ R, lastMass t * g t := by
  calc
    _ = ∑ v ∈ S, ∑ t ∈ R, if lastTag v = t then lastWeight v * g t else 0 := by
      refine sum_congr rfl fun v hv => ?_
      rw [sum_ite_eq, if_pos (ht v hv)]
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun t ht' => ?_
      rw [← sum_filter,← sum_mul]
      exact mul_le_mul_of_nonneg_right
        (lastWeight_sum _ _ (fun v hv => (mem_filter.mp hv).2)) (hg t ht')

end
end OddCoverSlots
#print axioms OddCoverSlots.lastWeight_sum
#print axioms OddCoverSlots.sum_lastWeighted
