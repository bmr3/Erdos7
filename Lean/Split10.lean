import Hinge10

/-!
# Integer threshold allocation with one fixed cofactor

The M active cofactors of a state are numbered 0,...,M-1. The first is
the pure cofactor d = 1. Its load can vary with the exponent of the current
prime but is held fixed across auxiliary states for a given exponent.
Indices 1,...,M-1 may use arbitrary and unrelated loads.

The results apply to natural loads of arbitrary height. The rectangle
measure, the geometric price bounds and the initial covering inequality
are inputs, as are the sums of the auxiliary laws.
-/
namespace OddCoverSplit
open Finset OddCoverHinge
noncomputable section

/-- Allocate the larger threshold to the first k mod M slots. -/
def cut (k M i : ℕ) : ℕ := k / M + if i < k % M then 1 else 0

def first (k M : ℕ) : ℕ := cut k M 0

def positiveCut (k M i : ℕ) : ℕ := max 1 (cut k M i)

/-- The remaining price after excluding the pure slot. -/
def rest (k M : ℕ) (H : ℕ → ℝ) : ℝ := ∑ i ∈ Ico 1 M, H (positiveCut k M i)

def excess (k M : ℕ) : ℝ := ((M-k : ℕ) : ℝ)

lemma cuts_sum (k M : ℕ) (hM : 0 < M) : ∑ i ∈ range M, cut k M i = k := by
  have hr := Nat.mod_lt k hM
  have he : (range M).filter (fun i => i < k%M) = range (k%M) := by
    ext i
    simp only [mem_filter, mem_range]
    omega
  simp only [cut, sum_add_distrib, ← sum_filter, he, sum_const, card_range, smul_eq_mul, mul_one]
  exact Nat.div_add_mod k M

/-- The pure slot receives the ceiling of k/M, including the divisible case. -/
theorem first_ceiling (k M : ℕ) (hM : 0 < M) :
    first k M = (k+M-1)/M := by
  have hr := Nat.mod_lt k hM
  have he := Nat.div_add_mod k M
  rw [Nat.mul_comm] at he
  symm
  apply Nat.div_eq_of_lt_le <;> unfold first cut <;>
    split <;> simp only [Nat.add_mul, Nat.one_mul, Nat.zero_mul] <;> omega

lemma first_pos {k M : ℕ} (hk : 0 < k) (_hM : 0 < M) : 1 ≤ first k M := by
  have he := Nat.div_add_mod k M
  unfold first cut
  split
  · exact Nat.succ_pos _
  · have hn : k/M ≠ 0 := by intro h; rw [h, Nat.mul_zero] at he; omega
    exact Nat.pos_of_ne_zero hn

lemma first_small {k M : ℕ} (hk : 0 < k) (h : k ≤ M) : first k M = 1 := by
  rw [first_ceiling _ _ (by omega)]
  apply Nat.div_eq_of_lt_le <;> omega

lemma cut_le_first (k M i : ℕ) : cut k M i ≤ first k M := by
  unfold first cut
  split <;> split <;> omega

lemma count_cut (k M : ℕ) (hM : 0 < M) (H : ℕ → ℝ) :
    ∑ i ∈ range M, H (cut k M i) =
      ((M-k%M : ℕ) : ℝ)*H (k/M) + (k%M : ℕ)*H (k/M+1) := by
  have hr := Nat.mod_lt k hM
  have he : (range M).filter (fun i => i < k%M) = range (k%M) := by
    ext i
    simp only [mem_filter, mem_range]
    omega
  have hz (i : ℕ) : H (cut k M i) =
      H (k/M) + (if i < k%M then H (k/M+1) - H (k/M) else 0) := by
    unfold cut
    split <;> simp
  simp only [hz, sum_add_distrib, ← sum_filter, he, sum_const, card_range, nsmul_eq_mul,
    Nat.cast_sub hr.le]
  ring

lemma count_zero (k M : ℕ) (hM : 0 < M) :
    (∑ i ∈ range M, if cut k M i = 0 then (1:ℝ) else 0) = excess k M := by
  rw [count_cut k M hM (fun j => if j = 0 then 1 else 0)]
  rcases lt_or_ge k M with h | h
  · simp [Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h, excess]
  · have hq := Nat.div_pos h hM
    simp [hq.ne', excess, Nat.sub_eq_zero_of_le h]

/-- Exact coefficients in the non-pure rows of the pricing calculation. -/
theorem rest_formula {k M : ℕ} (hk : 0 < k) (hM : 0 < M) (H : ℕ → ℝ) :
    rest k M H =
      if k ≤ M then ((M-1 : ℕ) : ℝ) * H 1
      else ((M-k%M : ℕ) : ℝ)*H (k/M) + (k%M : ℕ)*H (k/M+1) - H (first k M) := by
  split
  · rename_i h
    have ht (i : ℕ) : positiveCut k M i = 1 := by
      apply max_eq_left
      exact (cut_le_first k M i).trans_eq (first_small hk h)
    simp [rest, ht]
  · rename_i h
    have hq := Nat.div_pos (by omega : M ≤ k) hM
    have ht (i : ℕ) : positiveCut k M i = cut k M i := by
      apply max_eq_right
      unfold cut
      omega
    simp only [rest, ht]
    rw [← count_cut k M hM H, ← sum_range_add_sum_Ico _ hM, sum_range_one]
    unfold first
    ring

/-- A zero threshold costs exactly one extra unit because every load is at least one. -/
lemma hinge_zero {x : ℕ} (hx : 1 ≤ x) : hinge 0 x = 1 + hinge 1 x := by
  simp [hinge, Nat.cast_sub hx]

lemma lift_cut {x : ℕ} (hx : 1 ≤ x) (j : ℕ) :
    hinge j x = (if j = 0 then 1 else 0) + hinge (max 1 j) x := by
  cases j with
  | zero => simpa using hinge_zero hx
  | succ n => simp

lemma split_identity {k M : ℕ} (hk : 0 < k) (hM : 0 < M) (Z : ℕ → ℕ)
    (hZ : ∀ i < M, 1 ≤ Z i) :
    ∑ i ∈ range M, hinge (cut k M i) (Z i) =
      excess k M + hinge (first k M) (Z 0) +
        ∑ i ∈ Ico 1 M, hinge (positiveCut k M i) (Z i) := by
  have h (i : ℕ) (hi : i ∈ range M) := lift_cut (hZ i (mem_range.mp hi)) (cut k M i)
  rw [sum_congr rfl h, sum_add_distrib, count_zero k M hM,
    ← sum_range_add_sum_Ico _ hM, sum_range_one, ← add_assoc]
  have ht : max 1 (cut k M 0) = first k M := max_eq_right (first_pos hk hM)
  rw [ht]
  rfl

/-- Subadditivity with the exact integer allocation. -/
theorem integer_split {k M : ℕ} (hk : 0 < k) (hM : 0 < M) (Z : ℕ → ℕ)
    (hZ : ∀ i < M, 1 ≤ Z i) :
    hinge k (∑ i ∈ range M, Z i) ≤
      excess k M + hinge (first k M) (Z 0) +
        ∑ i ∈ Ico 1 M, hinge (positiveCut k M i) (Z i) := by
  rw [← split_identity hk hM Z hZ]
  unfold hinge
  rw [← Nat.cast_sum, Nat.cast_le, Nat.sub_le_iff_le_add]
  calc
    _ ≤ ∑ i ∈ range M, ((Z i - cut k M i) + cut k M i) := sum_le_sum fun i _ => by omega
    _ = _ := by rw [sum_add_distrib, cuts_sum k M hM]

/-- On the diagonal the integer allocation loses nothing. -/
lemma diagonal {k M x : ℕ} (hk : 0 < k) (hM : 0 < M) (hx : 0 < x) :
    hinge k (M*x) = excess k M + hinge (first k M) x +
      rest k M (fun j => hinge j x) := by
  unfold rest
  rw [← split_identity hk hM (fun _ => x) (fun _ _ => hx)]
  rcases le_or_gt x (k/M) with h | h
  · have h₁ : M*x ≤ k := (Nat.mul_le_mul_left M h).trans (Nat.mul_div_le k M)
    have h₂ (i : ℕ) : x ≤ cut k M i := h.trans (Nat.le_add_right _ _)
    simp [hinge, Nat.sub_eq_zero_of_le h₁, Nat.sub_eq_zero_of_le (h₂ _)]
  · have h₁ (i : ℕ) : cut k M i ≤ x := by
      unfold cut
      split
      · exact h
      · exact h.le
    have h₂ : k ≤ M*x := by
      calc
        k = ∑ i ∈ range M, cut k M i := (cuts_sum k M hM).symm
        _ ≤ ∑ _i ∈ range M, x := sum_le_sum fun i _ => h₁ i
        _ = _ := by simp
    unfold hinge
    rw [Nat.cast_sub h₂, Nat.cast_mul]
    simp only [Nat.cast_sub (h₁ _), sum_sub_distrib, sum_const, card_range, nsmul_eq_mul,
      ← Nat.cast_sum, cuts_sum k M hM]

/-- Exact agreement with the earlier stage price when all loads coincide. -/
theorem stage_price {k M x : ℕ} (hk : 0 < k) (hM : 0 < M) (hx : 0 < x) (d : ℝ) :
    stage (M : ℝ) (k : ℝ) d x =
      (excess k M + hinge (first k M) x + rest k M (fun j => hinge j x))/d := by
  rw [← diagonal hk hM hx]
  unfold stage hinge
  rw [← Nat.cast_mul]
  rcases le_total k (M*x) with h | h
  · rw [Nat.cast_sub h, max_eq_left (sub_nonneg.mpr (Nat.cast_le.mpr h))]
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, max_eq_right (sub_nonpos.mpr (Nat.cast_le.mpr h))]

variable {Ω A E : Type*}

/-- First integrate each state. The base excess is charged only to the
survivor mass B. The remaining terms use the larger rectangle weights w. -/
def cost (k M : ℕ) (S : Finset Ω) (p : Ω → ℝ) (Z : ℕ → Ω → ℕ) : ℝ :=
  ∑ z ∈ S, p z * hinge k (∑ i ∈ range M, Z i z)

theorem state_price {k M : ℕ} (hk : 0 < k) (hM : 0 < M)
    (S : Finset Ω) (p w : Ω → ℝ) (Z : ℕ → Ω → ℕ) (X : Ω → ℕ)
    (H : ℕ → ℝ) {B : ℝ} (hB : ∑ z ∈ S, p z = B)
    (hp : ∀ z ∈ S, 0 ≤ p z) (hw : ∀ z ∈ S, p z ≤ w z)
    (hZ : ∀ i < M, ∀ z ∈ S, 1 ≤ Z i z) (hX : Z 0 = X)
    (hH : ∀ i ∈ Ico 1 M, (∑ z ∈ S, w z * hinge (positiveCut k M i) (Z i z))
       ≤ H (positiveCut k M i)) :
    cost k M S p Z ≤ excess k M * B +
      (∑ z ∈ S, w z * hinge (first k M) (X z)) + rest k M H := by
  have hpoint (z : Ω) (hz : z ∈ S) :
      p z * hinge k (∑ i ∈ range M, Z i z) ≤
        excess k M * p z + w z * hinge (first k M) (X z) +
        ∑ i ∈ Ico 1 M, w z * hinge (positiveCut k M i) (Z i z) := by
    apply (mul_le_mul_of_nonneg_left
      (integer_split hk hM (fun i => Z i z) (fun i hi => hZ i hi z hz)) (hp z hz)).trans
    rw [mul_add, mul_add, mul_comm (p z) (excess k M), ← hX, mul_sum]
    refine add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right (hw z hz) ?_))
      (sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hw z hz) ?_) <;> unfold hinge <;> positivity
  apply (sum_le_sum hpoint).trans
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, hB, sum_comm]
  exact add_le_add le_rfl (sum_le_sum hH)

/-- The large-state part M ≥ k needs just its mass t and its moment μ.
The index type A can be the subtype of those states. The weights may
already include the factor 1/(p-1-k). -/
theorem tail_prices {k : ℕ} (hk : 0 < k) (M : A → ℕ) (π : A → ℝ)
    (hM : ∀ r, k ≤ M r) {t μ : ℝ}
    (ht : HasSum π t) (hμ : HasSum (fun r => π r * (M r : ℝ)) μ) (H : ℕ → ℝ) :
    HasSum (fun r => π r * excess k (M r)) (μ - t*k) ∧
    (∀ x, HasSum (fun r => π r * hinge (first k (M r)) x) (t * hinge 1 x)) ∧
    HasSum (fun r => π r * rest k (M r) H) ((μ - t) * H 1) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [excess, Nat.cast_sub (hM _), mul_sub] using hμ.sub (ht.mul_right (k : ℝ))
  · intro x
    simpa only [first_small hk (hM _)] using ht.mul_right (hinge 1 x)
  · have he (r : A) : rest k (M r) H = ((M r : ℝ)-1)*H 1 := by
      rw [rest_formula hk (hk.trans_le (hM r)), if_pos (hM r),
        Nat.cast_sub (le_trans hk (hM r)), Nat.cast_one]
    simpa only [he, ← mul_assoc, mul_sub, mul_one] using (hμ.sub ht).mul_right (H 1)

/-- Sum over states before bounding the distinguished pure placement.
Crucially X is shared across all states, while the other Z r i may differ. -/
theorem states_price {k : ℕ} (hk : 0 < k) (M : A → ℕ) (π : A → ℝ)
    (hM : ∀ r, 0 < M r) (hπ : ∀ r, 0 ≤ π r)
    (S : Finset Ω) (p w : Ω → ℝ) (Z : A → ℕ → Ω → ℕ) (X : Ω → ℕ)
    (H F : ℕ → ℝ) {B d U L : ℝ} (hB : ∑ z ∈ S, p z = B)
    (hp : ∀ z ∈ S, 0 ≤ p z) (hw : ∀ z ∈ S, p z ≤ w z)
    (hZ : ∀ r, ∀ i < M r, ∀ z ∈ S, 1 ≤ Z r i z) (hX : ∀ r, Z r 0 = X)
    (hH : ∀ r, ∀ i ∈ Ico 1 (M r), (∑ z ∈ S, w z * hinge (positiveCut k (M r) i) (Z r i z))
       ≤ H (positiveCut k (M r) i))
    (hd : HasSum (fun r => π r * excess k (M r)) d)
    (hF : ∀ x, HasSum (fun r => π r * hinge (first k (M r)) x) (F x))
    (hU : HasSum (fun r => π r * rest k (M r) H) U)
    (hL : HasSum (fun r => π r * cost k (M r) S p (Z r)) L) :
    L ≤ d*B + (∑ z ∈ S, w z * F (X z)) + U := by
  have pure_sum : HasSum (fun r => π r * (∑ z ∈ S, w z * hinge (first k (M r)) (X z)))
      (∑ z ∈ S, w z * F (X z)) := by
    simp only [mul_sum]
    refine hasSum_sum (f := fun z r => π r * (w z * hinge (first k (M r)) (X z))) ?_
    intro z _
    simpa only [mul_left_comm (w z)] using (hF (X z)).mul_left (w z)
  apply hasSum_le _ hL (((hd.mul_right B).add pure_sum).add hU)
  intro r
  rw [mul_assoc, ← mul_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left (state_price hk (hM r) S p w (Z r) X H hB hp hw
    (hZ r) (hX r) (hH r)) (hπ r)

/-- A prime may have infinitely many exponents and states. If each pure
power with its common price has integral at most P, their weighted average
costs at most P. The weights π include the denominator of this stage. -/
theorem prime_price {k : ℕ} (hk : 0 < k) (M : A → ℕ) (π : A → ℝ)
    (hM : ∀ r, 0 < M r) (hπ : ∀ r, 0 ≤ π r)
    (S : Finset Ω) (p w : Ω → ℝ) (Z : E → A → ℕ → Ω → ℕ) (X : E → Ω → ℕ)
    (H F : ℕ → ℝ) {B d U P C : ℝ} (hB : ∑ z ∈ S, p z = B)
    (hp : ∀ z ∈ S, 0 ≤ p z) (hw : ∀ z ∈ S, p z ≤ w z)
    (hZ : ∀ e r, ∀ i < M r, ∀ z ∈ S, 1 ≤ Z e r i z) (hX : ∀ e r, Z e r 0 = X e)
    (hH : ∀ e r, ∀ i ∈ Ico 1 (M r), (∑ z ∈ S, w z * hinge (positiveCut k (M r) i) (Z e r i z))
       ≤ H (positiveCut k (M r) i))
    (hd : HasSum (fun r => π r * excess k (M r)) d)
    (hF : ∀ x, HasSum (fun r => π r * hinge (first k (M r)) x) (F x))
    (hU : HasSum (fun r => π r * rest k (M r) H) U)
    (hP : ∀ e, ∑ z ∈ S, w z * F (X e z) ≤ P)
    (L wt : E → ℝ) (hL : ∀ e, HasSum (fun r => π r * cost k (M r) S p (Z e r)) (L e))
    (hwt : ∀ e, 0 ≤ wt e) (hs : HasSum wt 1) (hC : HasSum (fun e => wt e * L e) C) :
    C ≤ d*B + P + U := by
  have hsum := hs.mul_right (d*B + P + U)
  rw [one_mul] at hsum
  apply hasSum_le _ hC hsum
  intro e
  apply mul_le_mul_of_nonneg_left _ (hwt e)
  exact (states_price hk M π hM hπ S p w (Z e) (X e) H F hB hp hw
    (hZ e) (hX e) (hH e) hd hF hU (hL e)).trans
      (add_le_add (add_le_add le_rfl (hP e)) le_rfl)

/-- Sum the stages and divide by the remaining mass factor. -/
theorem necessary_split (Q : Finset A) (C d P U : A → ℝ) {B R : ℝ}
    (hcover : B ≤ ∑ q ∈ Q, C q) (hQ : ∀ q ∈ Q, C q ≤ d q * B + P q + U q)
    (hd : ∑ q ∈ Q, d q < 1) (hR : R ≤ B) :
    R ≤ ∑ q ∈ Q, (P q + U q) / (1 - ∑ r ∈ Q, d r) := by
  have h := hcover.trans (sum_le_sum hQ)
  rw [sum_add_distrib, sum_add_distrib, ← sum_mul] at h
  rw [← sum_div, sum_add_distrib]
  exact hR.trans ((le_div_iff₀ (sub_pos.mpr hd)).mpr (by linarith))

/-- The positive thresholds used by both price tables lie between 1 and k. -/
theorem thresholds {k M : ℕ} (hk : 0 < k) (hM : 0 < M) :
    first k M ∈ Icc 1 k ∧ ∀ i, positiveCut k M i ∈ Icc 1 k := by
  have ht : first k M ≤ k := by
    have h : cut k M 0 ≤ ∑ i ∈ range M, cut k M i :=
      single_le_sum (f := cut k M) (fun _ _ => Nat.zero_le _) (mem_range.mpr hM)
    rw [cuts_sum k M hM] at h
    exact h
  exact ⟨mem_Icc.mpr ⟨first_pos hk hM, ht⟩, fun i => mem_Icc.mpr
    ⟨le_max_left _ _, max_le hk ((cut_le_first k M i).trans ht)⟩⟩

/-- The comparison over exponents that precedes splitting. Z e can be the
sum of all active loads for the fixed state and exponent e. -/
theorem power_jensen (k : ℕ) (wt : E → ℝ) (Z : E → ℕ)
    {u v : ℝ} (hwt : ∀ e, 0 ≤ wt e) (hs : HasSum wt 1)
    (hu : HasSum (fun e => wt e * Z e) u)
    (hv : HasSum (fun e => wt e * hinge k (Z e)) v) :
    max (u-k) 0 ≤ v := by
  have h := hs.mul_right (k : ℝ)
  rw [one_mul] at h
  apply max_le
  · refine hasSum_le ?_ (hu.sub h) hv
    intro e
    rw [← mul_sub]
    apply mul_le_mul_of_nonneg_left _ (hwt e)
    unfold hinge
    rcases le_total k (Z e) with h₁ | h₁
    · rw [Nat.cast_sub h₁]
    · rw [Nat.sub_eq_zero_of_le h₁, Nat.cast_zero]
      exact sub_nonpos.mpr (Nat.cast_le.mpr h₁)
  · exact hasSum_le (fun e => mul_nonneg (hwt e) (by unfold hinge; positivity)) hasSum_zero hv

end
end OddCoverSplit

#print axioms OddCoverSplit.first_ceiling
#print axioms OddCoverSplit.hinge_zero
#print axioms OddCoverSplit.rest_formula
#print axioms OddCoverSplit.integer_split
#print axioms OddCoverSplit.stage_price
#print axioms OddCoverSplit.tail_prices
#print axioms OddCoverSplit.state_price
#print axioms OddCoverSplit.states_price
#print axioms OddCoverSplit.prime_price
#print axioms OddCoverSplit.necessary_split
#print axioms OddCoverSplit.thresholds
#print axioms OddCoverSplit.power_jensen
