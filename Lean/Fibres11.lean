import Causal11
namespace OddCoverLive.Axis
open Finset
open scoped Classical
noncomputable section
variable {ι : Type*} (q : Axis ι)

def budget (L : Finset ι) (w : ι → ℝ) : ℝ := q.pad + ∑ i ∈ L, w i / (q.p:ℝ)^q.d i

def loss (L : Finset ι) (w : ι → ℝ) : ℝ := max (1-q.c+q.c*q.budget L w) 0

def good (L : Finset ι) (w : ι → ℝ) :=
  q.words.filter (fun z => ¬∃ i ∈ L, 1 ≤ w i ∧ q.Hit i z)

lemma surviving (L : Finset ι) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    1 - q.budget L w ≤ (q.good L w).card / (q.size:ℝ) := by
  let R (z : ℕ) := ¬∃ i ∈ L, 1 ≤ w i ∧ q.Hit i z
  have nn (z : ℕ) (i : ι) (_ : i ∈ L) : (0:ℝ) ≤ if q.Hit i z then w i else 0 := by
    split <;> simp [hw]
  have step (z : ℕ) (_ : z ∈ q.words) :
      (1:ℝ) ≤ (if R z then 1 else 0) + ∑ i ∈ L, if q.Hit i z then w i else 0 := by
    by_cases hr : R z
    · rw [if_pos hr]
      exact le_add_of_nonneg_right (sum_nonneg (nn z))
    · rw [if_neg hr, zero_add]
      obtain ⟨i, hi, h1, h2⟩ := not_not.mp hr
      apply le_trans _ (single_le_sum (nn z) hi)
      rw [if_pos h2]
      exact h1
  have h := sum_le_sum step
  rw [sum_add_distrib, sum_comm (s := q.words)] at h
  rw [← sum_filter (s := q.words) R (fun _ => (1:ℝ))] at h
  simp only [←sum_filter, sum_const, nsmul_eq_mul, mul_one] at h
  rw [show q.words.card = q.size by simp [words]] at h
  have h' : (q.size:ℝ) ≤ (q.good L w).card + q.size * q.budget L w := by
    apply le_trans h
    apply add_le_add le_rfl
    unfold budget
    rw [mul_add, mul_sum]
    apply le_add_of_nonneg_of_le (mul_nonneg q.size_posR.le q.hpad)
    exact sum_le_sum fun i _ => (mul_le_mul_of_nonneg_right (q.card_hitR i) (hw i)).trans_eq
      (by ring)
  rw [le_div_iff₀ q.size_posR]
  linarith

/-- Spread the mass left after the charged loss uniformly among the genuine survivors.
A completely covered fibre has zero mass. -/
theorem survive (L : Finset ι) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) {b : ℝ}
    (hb : q.c/q.p ≤ b) (hl : 1 - q.loss L w ≤ b) :
    ∃ a : ℝ, 0 ≤ a ∧ a ≤ q.c/q.size ∧
      1 ≤ q.loss L w + (∑ _z ∈ q.good L w, a) ∧ (∑ _z ∈ q.good L w, a) ≤ b := by
  let m := max (1 - q.loss L w) 0
  let N : ℝ := (q.good L w).card
  have hN : 0 ≤ N := by unfold N; positivity
  have hcap := div_nonneg q.hc q.size_posR.le
  have hm : m ≤ N * (q.c/q.size) := by
    apply max_le _ (mul_nonneg hN hcap)
    calc
      1 - q.loss L w ≤ q.c * (1 - q.budget L w) := by
        unfold loss
        linarith [le_max_left (1-q.c+q.c*q.budget L w) (0:ℝ)]
      _ ≤ q.c * (N/q.size) := mul_le_mul_of_nonneg_left (q.surviving L w hw) q.hc
      _ = _ := by ring
  have h0 : 0 ≤ b := (div_nonneg q.hc q.pposR.le).trans hb
  have h1 : 1 - q.loss L w ≤ m := le_max_left _ _
  by_cases hn : N = 0
  · rw [hn,zero_mul] at hm
    refine ⟨0, le_rfl, hcap, ?_, ?_⟩
    · rw [sum_const_zero,add_zero]; linarith
    · simpa using h0
  · refine ⟨m/N, div_nonneg (le_max_right _ _) hN, ?_, ?_, ?_⟩
    · rw [div_le_iff₀ (lt_of_le_of_ne hN (Ne.symm hn)), mul_comm]
      exact hm
    · rw [sum_const,nsmul_eq_mul,show ((q.good L w).card:ℝ) = N from rfl,mul_div_cancel₀ _ hn]
      linarith
    · rw [sum_const,nsmul_eq_mul,show ((q.good L w).card:ℝ) = N from rfl,mul_div_cancel₀ _ hn]
      exact max_le hl h0

lemma caps (U : Finset ℕ) (hsub : U ⊆ q.words) {a b : ℝ} (ha : 0 ≤ a)
    (hd : a ≤ q.c/q.size) (hm : (∑ _z ∈ U, a) ≤ b) (i : ι) :
    (∑ z ∈ U, if q.Hit i z then a else 0) ≤
      ∑ k ∈ q.levels, if q.d i ≤ k then q.law b k else 0 := by
  rw [q.marginal b _ (q.hd i), tail, if_pos (q.hd i)]
  split
  · apply le_trans _ hm
    exact sum_le_sum (fun z _ => by split <;> simp [ha])
  · apply le_trans (sum_le_sum_of_subset_of_nonneg hsub
      (f := fun z => if q.Hit i z then a else 0) (by intros; dsimp only; split <;> simp [ha]))
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    apply (mul_le_mul (q.card_hitR i) hd ha (by positivity)).trans_eq
    have h := q.size_posR
    have h' := q.pposR
    field_simp

lemma total : q.c/q.p ≤ 1 := by
  rw [div_le_iff₀ q.pposR,one_mul]
  exact q.hc'

def actual (z : ℕ) (w : ι → ℝ) (i : ι) := if q.Hit i z then w i else 0

def accept (k : ℕ) (w : ι → ℝ) (i : ι) := if q.d i ≤ k then w i else 0

lemma actual_nn (z : ℕ) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) : ∀ i, 0 ≤ q.actual z w i := by
  intro i
  unfold actual
  split <;> simp [hw]

lemma accept_nn (k : ℕ) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) : ∀ i, 0 ≤ q.accept k w i := by
  intro i
  unfold accept
  split <;> simp [hw]

end
end OddCoverLive.Axis
#print axioms OddCoverLive.Axis.survive
#print axioms OddCoverLive.Axis.caps
