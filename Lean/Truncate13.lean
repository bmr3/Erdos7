import Normalize13
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Uniform mass of all depth vectors outside an arbitrary finite box

Injectivity is the only restriction on the finite collection of depth vectors.
For each coordinate separately extend the depth vectors to a rectangular
product. The natural geometric bound for that coordinate includes its first
omitted level. A vector outside in more than one coordinate may be counted
repeatedly.
-/
namespace OddCoverAnalytic
open Finset OddCoverLive OddCoverBridge
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000

def factor (j : Fin 9) (e : ℕ) : ℝ :=
  if e = 0 then 1 else (plan7 3 le_rfl 0).c j / (minimal j:ℝ)^e

def tailCost (H : Fin 9 → ℕ) : ℝ :=
  ∑ j : Fin 9, ((plan7 3 le_rfl 0).c j / ((minimal j:ℝ)-1) / (minimal j:ℝ)^(H j)) *
    ∏ k ∈ (univ : Finset (Fin 9)).erase j, (1+(plan7 3 le_rfl 0).c k/((minimal k:ℝ)-1))

lemma min_gt_one (j : Fin 9) : (1:ℝ) < minimal j := by
  exact_mod_cast (by decide +kernel : ∀ j, 1 < minimal j) j

lemma factor_nonneg (j : Fin 9) (e : ℕ) : 0 ≤ factor j e := by
  unfold factor
  split
  · exact zero_le_one
  · exact div_nonneg ((plan7 3 le_rfl 0).hc j) (by positivity)

private def remMass (j : Fin 9) (d : ℕ) :=
  (plan7 3 le_rfl 0).c j / ((minimal j:ℝ)-1) / (minimal j:ℝ)^d

private lemma remMass_nn (j : Fin 9) (d : ℕ) : 0 ≤ remMass j d :=
  div_nonneg (div_nonneg ((plan7 3 le_rfl 0).hc j)
    (sub_nonneg.mpr (min_gt_one j).le)) (by positivity)

private lemma remMass_step (j : Fin 9) (d : ℕ) :
    factor j (d+1) = remMass j d - remMass j (d+1) := by
  have hp := min_gt_one j
  have hp' : 0 < (minimal j:ℝ) := by linarith
  have h : (minimal j:ℝ)-1 ≠ 0 := by linarith
  rw [factor, if_neg (Nat.succ_ne_zero _), remMass, remMass, pow_succ]
  field_simp

private lemma prefix_sum (j : Fin 9) (d : ℕ) :
    (∑ e ∈ range (d+1), factor j e) = 1 + remMass j 0 - remMass j d := by
  induction d with
  | zero => simp [factor]
  | succ d ih =>
    rw [sum_range_succ, ih, remMass_step]
    ring

lemma factor_sum_le (j : Fin 9) (d : ℕ) :
    (∑ e ∈ range (d+1), factor j e) ≤ 1 + (plan7 3 le_rfl 0).c j / ((minimal j:ℝ)-1) := by
  rw [prefix_sum]
  apply le_trans (sub_le_self _ (remMass_nn j d))
  simp [remMass]

lemma factor_tail_le (j : Fin 9) {h d : ℕ} (hd : h ≤ d) :
    (∑ e ∈ Ico (h+1) (d+1), factor j e) ≤
      (plan7 3 le_rfl 0).c j / ((minimal j:ℝ)-1) / (minimal j:ℝ)^h := by
  rw [sum_Ico_eq_sub _ (Nat.succ_le_succ hd), prefix_sum, prefix_sum]
  change _ ≤ remMass j h
  linarith [remMass_nn j d]

variable {n : ℕ}

lemma tree_box_le (d : Table n) (hi : Function.Injective d) (S : Finset (Fin n))
    (A : Fin 9 → Finset ℕ) (hA : ∀ i ∈ S, ∀ j, d i j ∈ A j) :
    (∑ i ∈ S, ∏ j, factor j (d i j)) ≤ ∏ j, ∑ e ∈ A j, factor j e := by
  let f (v : Fin 9 → ℕ) := ∏ j, factor j (v j)
  have sub : S.image d ⊆ Fintype.piFinset A := by
    intro v hv
    obtain ⟨i,his,rfl⟩ := mem_image.mp hv
    exact Fintype.mem_piFinset.mpr (hA i his)
  rw [prod_univ_sum]
  change (∑ i ∈ S, f (d i)) ≤ ∑ v ∈ Fintype.piFinset A, f v
  rw [← sum_image hi.injOn]
  exact sum_le_sum_of_subset_of_nonneg sub
    (fun v _ _ => prod_nonneg fun j _ => factor_nonneg j (v j))

lemma one_coordinate_le (d : Table n) (hi : Function.Injective d)
    (H : Fin 9 → ℕ) (j : Fin 9) :
    (∑ i ∈ univ.filter (fun i => H j < d i j), ∏ k, factor k (d i k)) ≤
      ((plan7 3 le_rfl 0).c j / ((minimal j:ℝ)-1) / (minimal j:ℝ)^(H j)) *
      ∏ k ∈ (univ : Finset (Fin 9)).erase j, (1+(plan7 3 le_rfl 0).c k/((minimal k:ℝ)-1)) := by
  let B (k : Fin 9) := max (H k) (univ.sup fun i => d i k)
  let A (k : Fin 9) := if k = j then Ico (H k+1) (B k+1) else range (B k+1)
  have inc (i : Fin n) (k : Fin 9) : d i k ≤ B k :=
    le_max_of_le_right (le_sup (f := fun i => d i k) (mem_univ i))
  have sub : ∀ i ∈ univ.filter (fun i => H j < d i j), ∀ k, d i k ∈ A k := by
    intro i hi' k
    unfold A
    split
    next he =>
      subst k
      exact mem_Ico.mpr ⟨(mem_filter.mp hi').2,Nat.lt_succ_of_le (inc i j)⟩
    · exact mem_range.mpr (Nat.lt_succ_of_le (inc i k))
  refine le_trans (tree_box_le d hi _ A sub) ?_
  rw [← mul_prod_erase _ _ (mem_univ j)]
  have left : (∑ e ∈ A j, factor j e) ≤ remMass j (H j) := by
    rw [show A j = Ico (H j+1) (B j+1) by simp [A]]
    exact factor_tail_le j (le_max_left _ _)
  refine mul_le_mul left ?_ (prod_nonneg fun k _ => sum_nonneg fun e _ => factor_nonneg k e)
    (remMass_nn j _)
  apply prod_le_prod (fun k _ => sum_nonneg fun e _ => factor_nonneg k e)
  intro k hk
  rw [show A k = range (B k+1) by simp [A,(mem_erase.mp hk).1]]
  exact factor_sum_le _ _

theorem discarded_le (d : Table n) (hi : Function.Injective d) (H : Fin 9 → ℕ) :
    (∑ i ∈ univ.filter (fun i => ¬ ∀ j, d i j ≤ H j), ∏ j, factor j (d i j)) ≤ tailCost H := by
  let w (i : Fin n) := ∏ j, factor j (d i j)
  have hw (i) : 0 ≤ w i := prod_nonneg fun j _ => factor_nonneg j (d i j)
  unfold tailCost
  refine le_trans ?_ (sum_le_sum (s := univ) fun j _ => one_coordinate_le d hi H j)
  change (∑ i ∈ univ.filter (fun i => ¬ ∀ j, d i j ≤ H j), w i) ≤
    ∑ j, ∑ i ∈ univ.filter (fun i => H j < d i j), w i
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  have hn (j : Fin 9) (_ : j ∈ univ) : (0:ℝ) ≤ if H j < d i j then w i else 0 := by
    split
    · exact hw i
    · exact le_rfl
  split
  next he =>
    push Not at he
    obtain ⟨j,hj⟩ := he
    apply le_trans _ (single_le_sum hn (mem_univ j))
    rw [if_pos hj]
  · exact sum_nonneg hn

end
end OddCoverAnalytic
#print axioms OddCoverAnalytic.factor_tail_le
#print axioms OddCoverAnalytic.tree_box_le
#print axioms OddCoverAnalytic.one_coordinate_le
#print axioms OddCoverAnalytic.discarded_le
