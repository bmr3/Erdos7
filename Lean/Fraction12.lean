import Split10
/-!
# Thresholds used by the mixed price table

For k > M the pure cofactor has the floor threshold. Each of the
M-1 other positions is charged a convex combination of two consecutive
hinges, using the same mixing fraction for every non-pure position.
For k ≤ M the formula with a constant excess is exact.
-/
namespace OddCoverSplit
open Finset OddCoverHinge
noncomputable section

def frac12 (k M : ℕ) : ℝ :=
  if M = 1 then 0 else ((k % M : ℕ) : ℝ) / ((M-1 : ℕ) : ℝ)

def blended12 (k M z : ℕ) : ℝ :=
  (1-frac12 k M)*hinge (k / M) z + frac12 k M*hinge (k / M + 1) z

lemma frac12_bounds (k : ℕ) {M : ℕ} (hM : 0 < M) :
    0 ≤ frac12 k M ∧ frac12 k M ≤ 1 := by
  unfold frac12
  split
  · norm_num
  next h =>
    have hp : (0:ℝ) < ((M-1:ℕ):ℝ) := by exact_mod_cast (by omega : 0 < M-1)
    have hu : k % M ≤ M - 1 := by have := Nat.mod_lt k hM; omega
    exact ⟨by positivity, (div_le_iff₀ hp).mpr (by rw [one_mul]; exact_mod_cast hu)⟩

lemma frac12_mul (k : ℕ) {M : ℕ} (hM : 0 < M) :
    ((M-1:ℕ):ℝ) * frac12 k M = ((k % M : ℕ) : ℝ) := by
  unfold frac12
  split
  next h => simp [h,Nat.mod_one]
  next h =>
    have hp : (0:ℝ) < ((M-1:ℕ):ℝ) := by exact_mod_cast (by omega : 0 < M - 1)
    rw [mul_div_cancel₀ _ hp.ne']

lemma blended12_nn (k z : ℕ) {M : ℕ} (hM : 0 < M) : 0 ≤ blended12 k M z := by
  obtain ⟨hf,hf'⟩ := frac12_bounds k hM
  unfold blended12 hinge
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hf') (by positivity))
    (mul_nonneg hf (by positivity))

lemma hinge_dominates12 (z k : ℕ) : (z:ℝ) - k ≤ hinge k z := by
  unfold hinge
  rw [sub_le_iff_le_add, ← Nat.cast_add, Nat.cast_le]
  omega

lemma blended12_lower (k z : ℕ) {M : ℕ} (hM : 0 < M) :
    (z:ℝ) - (((k/M : ℕ) : ℝ) + frac12 k M) ≤ blended12 k M z := by
  obtain ⟨hf,hf'⟩ := frac12_bounds k hM
  unfold blended12
  apply le_trans _ (add_le_add
    (mul_le_mul_of_nonneg_left (hinge_dominates12 z (k/M)) (sub_nonneg.mpr hf'))
    (mul_le_mul_of_nonneg_left (hinge_dominates12 z (k/M+1)) hf))
  push_cast
  exact le_of_eq (by ring)

lemma frac12_balance (k : ℕ) {M : ℕ} (hM : 0 < M) :
    ((k/M:ℕ) : ℝ) + ∑ _i ∈ Ico 1 M, (((k/M:ℕ) : ℝ) + frac12 k M) = k := by
  rw [sum_const, Nat.card_Ico, nsmul_eq_mul, mul_add, frac12_mul k hM]
  have hh := Nat.div_add_mod k M
  have hh' : (M:ℝ) * ((k/M : ℕ) : ℝ) + ((k%M:ℕ):ℝ) = k := by exact_mod_cast hh
  rw [Nat.cast_sub hM, Nat.cast_one]
  linarith

theorem fractional_split12 (k : ℕ) {M : ℕ} (hM : 0 < M) (Z : ℕ → ℕ) :
    hinge k (∑ i ∈ range M, Z i) ≤ hinge (k/M) (Z 0) +
      ∑ i ∈ Ico 1 M, blended12 k M (Z i) := by
  rcases le_total k (∑ i ∈ range M, Z i) with h | h
  · unfold hinge
    rw [Nat.cast_sub h, ← sum_range_add_sum_Ico _ hM, sum_range_one, Nat.cast_add,
        Nat.cast_sum, ← frac12_balance k hM, add_sub_add_comm, ← sum_sub_distrib]
    apply add_le_add (hinge_dominates12 _ _)
    exact sum_le_sum fun i _ => blended12_lower _ _ hM
  · rw [show hinge k (∑ i ∈ range M, Z i) = 0 by simp [hinge, Nat.sub_eq_zero_of_le h]]
    exact add_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => blended12_nn _ _ hM)

theorem saturated12 (k : ℕ) {M : ℕ} (hk : k ≤ M) (Z : ℕ → ℕ)
    (hz : ∀ i < M, 1 ≤ Z i) :
    hinge k (∑ i ∈ range M, Z i) = excess k M + ∑ i ∈ range M, hinge 1 (Z i) := by
  have hlo : k ≤ ∑ i ∈ range M, Z i := by
    apply hk.trans
    calc
      M = ∑ _i ∈ range M, 1 := by simp
      _ ≤ _ := sum_le_sum fun i hi => hz i (mem_range.mp hi)
  have hh (i) (hi : i ∈ range M) : hinge 1 (Z i) = (Z i : ℝ) - 1 :=
    by simp [hinge, Nat.cast_sub (hz i (mem_range.mp hi))]
  rw [sum_congr rfl hh, sum_sub_distrib]
  unfold hinge excess
  simp only [Nat.cast_sub hk, Nat.cast_sub hlo, Nat.cast_sum, sum_const, card_range,
    nsmul_eq_mul, mul_one]
  ring

theorem table_split12 (k : ℕ) {M : ℕ} (hM : 0 < M) (Z : ℕ → ℕ)
    (hz : ∀ i < M, 1 ≤ Z i) :
    hinge k (∑ i ∈ range M, Z i) ≤
      if M < k then hinge (k/M) (Z 0) + ∑ i ∈ Ico 1 M, blended12 k M (Z i)
      else excess k M + ∑ i ∈ range M, hinge 1 (Z i) := by
  split
  · exact fractional_split12 k hM Z
  next h => exact le_of_eq (saturated12 k (le_of_not_gt h) Z hz)

end
end OddCoverSplit
#print axioms OddCoverSplit.frac12_bounds
#print axioms OddCoverSplit.frac12_balance
#print axioms OddCoverSplit.saturated12
#print axioms OddCoverSplit.table_split12
