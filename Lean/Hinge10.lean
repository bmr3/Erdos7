import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# From hinge bounds to a necessary covering inequality

All masses may be unnormalised. An index can encode a prime, an auxiliary
state, and a cofactor in that state. Different indices can use different
loads on the same space. Hinge thresholds in the mathematics are 1,...,J.
A zero-based sum index i refers to threshold i+1.

The geometric bounds for the rectangular weights, the lower bound on
survivor mass, and the covering inequality after the prefix comparisons
are input hypotheses. The argument below does not impose a height bound
on an individual load.
-/
namespace OddCoverHinge
open Finset
noncomputable section

/-- Positive part on integer loads. -/
def hinge (j x : ℕ) : ℝ := ((x - j : ℕ) : ℝ)

/-- The leftmost slope is zero, implementing the convention f(0) = f(1). -/
def slope (f : ℕ → ℝ) (x : ℕ) : ℝ :=
  if x = 0 then 0 else f (x+1) - f x

/-- The coefficient at threshold i+1. -/
def jump (f : ℕ → ℝ) (i : ℕ) : ℝ := slope f (i+1) - slope f i

/-- Discrete convexity, an initial nonnegative slope, and affine tail from J. -/
structure Profile (J : ℕ) (f : ℕ → ℝ) : Prop where
  convex : ∀ i < J, 0 ≤ jump f i
  affine : ∀ x, J ≤ x → slope f x = slope f J

/-- A price against the list of hinge bounds H(1),...,H(J). -/
def charge (J : ℕ) (f : ℕ → ℝ) (H : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range J, jump f i * H (i+1)

lemma jump_first (f : ℕ → ℝ) : jump f 0 = f 2 - f 1 := by simp [jump, slope]

lemma jump_later (f : ℕ → ℝ) (i : ℕ) (hi : 0 < i) :
    jump f i = f (i+2) - 2*f (i+1) + f i := by
  simp [jump, slope, hi.ne']
  ring

lemma hinge_step (i x : ℕ) :
    hinge (i+1) (x+1) - hinge (i+1) x = if i < x then 1 else 0 := by
  unfold hinge
  split
  · rw [show x+1-(i+1) = (x-(i+1))+1 by omega, Nat.cast_add, Nat.cast_one]
    ring
  · rw [show x+1-(i+1) = 0 by omega, show x-(i+1) = 0 by omega]
    simp

lemma charge_step (J : ℕ) (f : ℕ → ℝ) (x : ℕ) :
    charge J f (fun j => hinge j (x+1)) - charge J f (fun j => hinge j x) =
      slope f (min J x) := by
  have h : (range J).filter (fun i => i < x) = range (min J x) := by
    ext i
    simp
  simp only [charge, ← sum_sub_distrib, ← mul_sub, hinge_step, mul_ite,
    mul_one, mul_zero, ← sum_filter, h]
  unfold jump
  rw [sum_range_sub]
  simp [slope]

/-- Exact expansion even beyond the last knot. Only the affine hypothesis is needed. -/
theorem expansion {J : ℕ} {f : ℕ → ℝ} (hf : Profile J f) (x : ℕ) (hx : 1 ≤ x) :
    f x = f 1 + charge J f (fun j => hinge j x) := by
  induction x, hx using Nat.le_induction with
  | base =>
    have hz (i : ℕ) : 1 - (i+1) = 0 := by omega
    simp [charge, hinge, hz]
  | succ x hx ih =>
    have hs : slope f (min J x) = slope f x := by
      rcases le_total J x with h | h
      · rw [min_eq_left h, hf.affine x h]
      · rw [min_eq_right h]
    have hc := charge_step J f x
    rw [hs, slope, if_neg (by omega : x ≠ 0)] at hc
    linarith

/-- For the losses in Section 5, a = m*s, b = k + b_q, d = q-1-k. -/
def stage (a b d : ℝ) (x : ℕ) : ℝ := max (a*(x : ℝ)-b) 0 / d

lemma stage_affine {J : ℕ} (hJ : 1 ≤ J) {a b d : ℝ} (ha : 0 ≤ a)
    (hcut : b ≤ a*J) {x : ℕ} (hx : J ≤ x) : slope (stage a b d) x = a/d := by
  have h (n : ℕ) (hn : J ≤ n) : 0 ≤ a*(n:ℝ)-b :=
    sub_nonneg.mpr (hcut.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) ha))
  rw [slope, if_neg (by omega : x ≠ 0), stage, stage, max_eq_left (h (x+1) (by omega)),
    max_eq_left (h x hx), Nat.cast_add, Nat.cast_one]
  ring

theorem stage_profile {J : ℕ} (hJ : 1 ≤ J) {a b d : ℝ} (ha : 0 ≤ a)
    (hd : 0 < d) (hcut : b ≤ a*J) : Profile J (stage a b d) := by
  constructor
  · intro i _
    cases i with
    | zero =>
      rw [jump_first, sub_nonneg]
      unfold stage
      apply div_le_div_of_nonneg_right _ hd.le
      exact max_le_max (by norm_num; linarith) le_rfl
    | succ n =>
      let u := fun x : ℕ => a*(x : ℝ)-b
      have hj : 2*max (u (n+2)) 0 ≤ max (u (n+3)) 0 + max (u (n+1)) 0 := by
        have h : 2*u (n+2) = u (n+3) + u (n+1) := by unfold u; push_cast; ring
        rcases le_total 0 (u (n+2)) with hmid | hmid
        · rw [max_eq_left hmid, h]
          exact add_le_add (le_max_left _ _) (le_max_left _ _)
        · rw [max_eq_right hmid, mul_zero]
          exact add_nonneg (le_max_right _ _) (le_max_right _ _)
      rw [jump_later _ _ (Nat.succ_pos n)]
      unfold stage
      have hh := div_le_div_of_nonneg_right hj hd.le
      rw [add_div, mul_div_assoc] at hh
      unfold u at hh
      linarith
  · intro x hx
    rw [stage_affine hJ ha hcut hx, stage_affine hJ ha hcut le_rfl]

variable {ι Ω : Type*}

/-- The Jensen step for a family of active cofactors. Their unnormalised
coefficients have total a. This version permits arbitrary individual weights. -/
theorem stage_jensen (T : Finset ι) (w : ι → ℝ) (Z : ι → ℕ)
    {a b d : ℝ} (ha : 0 < a) (hd : 0 < d)
    (hw : ∀ i ∈ T, 0 ≤ w i) (hs : ∑ i ∈ T, w i = a) :
    max ((∑ i ∈ T, w i * Z i)-b) 0 / d ≤
      ∑ i ∈ T, (w i / a) * stage a b d (Z i) := by
  have h₁ : a * max ((∑ i ∈ T, w i * Z i)-b) 0 ≤
      ∑ i ∈ T, w i * max (a*(Z i : ℝ)-b) 0 := by
    rw [mul_max_of_nonneg _ _ ha.le, mul_zero]
    apply max_le
    · calc
        _ = ∑ i ∈ T, w i * (a*(Z i : ℝ)-b) := by
          simp only [mul_sub, sum_sub_distrib, ← sum_mul, hs, mul_sum]
          congr 1
          exact sum_congr rfl fun i _ => by ring
        _ ≤ _ := sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
          (le_max_left _ _) (hw i hi)
    · exact sum_nonneg fun i hi => mul_nonneg (hw i hi) (le_max_right _ _)
  simp only [stage, div_mul_div_comm, ← sum_div]
  rw [div_le_div_iff₀ hd (mul_pos ha hd)]
  linarith [mul_le_mul_of_nonneg_right h₁ hd.le]

/-- A single cofactor. p is the surviving mass and w the rectangular mass.
The constant term is charged only against M. -/
theorem one_price (S : Finset Ω) (p w : Ω → ℝ) (Z : Ω → ℕ)
    {J : ℕ} {f : ℕ → ℝ} (hf : Profile J f) (H : ℕ → ℝ) {M : ℝ}
    (hm : ∑ z ∈ S, p z = M) (hw : ∀ z ∈ S, p z ≤ w z)
    (hZ : ∀ z ∈ S, 1 ≤ Z z)
    (hH : ∀ i < J, (∑ z ∈ S, w z * hinge (i+1) (Z z)) ≤ H (i+1)) :
    (∑ z ∈ S, p z * f (Z z)) ≤ f 1 * M + charge J f H := by
  have h (z : Ω) (hz : z ∈ S) : p z * f (Z z) =
      f 1 * p z + ∑ i ∈ range J, jump f i * (p z * hinge (i+1) (Z z)) := by
    rw [expansion hf (Z z) (hZ z hz), mul_add, mul_comm (p z) (f 1)]
    unfold charge
    rw [mul_sum]
    exact congrArg (fun t => f 1 * p z + t) (sum_congr rfl fun i _ => by ring)
  rw [sum_congr rfl h, sum_add_distrib, ← mul_sum, hm, sum_comm]
  apply add_le_add le_rfl
  refine sum_le_sum fun i hi => ?_
  rw [← mul_sum]
  have hi' := mem_range.mp hi
  apply mul_le_mul_of_nonneg_left _ (hf.convex i hi')
  exact (sum_le_sum (fun z hz => mul_le_mul_of_nonneg_right (hw z hz)
    (show 0 ≤ hinge (i+1) (Z z) by unfold hinge; positivity))).trans (hH i hi')

/-- The aggregate profile and the total cost after Jensen. -/
def aggregate (T : Finset ι) (π : ι → ℝ) (f : ι → ℕ → ℝ) (x : ℕ) : ℝ :=
  ∑ i ∈ T, π i * f i x

def loss (T : Finset ι) (π : ι → ℝ) (f : ι → ℕ → ℝ)
    (S : Finset Ω) (p : Ω → ℝ) (Z : ι → Ω → ℕ) : ℝ :=
  ∑ i ∈ T, π i * ∑ z ∈ S, p z * f i (Z i z)

lemma aggregate_slope (T : Finset ι) (π : ι → ℝ) (f : ι → ℕ → ℝ) (x : ℕ) :
    slope (aggregate T π f) x = ∑ i ∈ T, π i * slope (f i) x := by
  by_cases hx : x = 0 <;> simp [slope, aggregate, hx, mul_sub, sum_sub_distrib]

lemma aggregate_jump (T : Finset ι) (π : ι → ℝ) (f : ι → ℕ → ℝ) (x : ℕ) :
    jump (aggregate T π f) x = ∑ i ∈ T, π i * jump (f i) x := by
  simp only [jump, aggregate_slope, mul_sub, sum_sub_distrib]

lemma aggregate_charge (T : Finset ι) (π : ι → ℝ) (f : ι → ℕ → ℝ) (J : ℕ) (H : ℕ → ℝ) :
    charge J (aggregate T π f) H = ∑ i ∈ T, π i * charge J (f i) H := by
  simp only [charge, aggregate_jump, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

/-- Each cofactor may be priced separately, using its own load and its own
upper bounds H i. The index weights need not sum to one. -/
theorem priced_loss (T : Finset ι) (π : ι → ℝ) (f : ι → ℕ → ℝ)
    (S : Finset Ω) (p w : Ω → ℝ) (Z : ι → Ω → ℕ) {J : ℕ}
    (H : ι → ℕ → ℝ) {M : ℝ}
    (hm : ∑ z ∈ S, p z = M) (hw : ∀ z ∈ S, p z ≤ w z)
    (hπ : ∀ i ∈ T, 0 ≤ π i) (hf : ∀ i ∈ T, Profile J (f i))
    (hZ : ∀ i ∈ T, ∀ z ∈ S, 1 ≤ Z i z)
    (hH : ∀ i ∈ T, ∀ j < J, (∑ z ∈ S, w z * hinge (j+1) (Z i z)) ≤ H i (j+1)) :
    loss T π f S p Z ≤ aggregate T π f 1 * M + ∑ i ∈ T, π i * charge J (f i) (H i) := by
  unfold loss aggregate
  rw [sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [mul_assoc, ← mul_add]
  exact mul_le_mul_of_nonneg_left (one_price S p w (Z i) (hf i hi) (H i) hm hw
    (hZ i hi) (hH i hi)) (hπ i hi)

/-- Uniform hinge prices permit aggregation into a single function D. -/
theorem uniform_loss (T : Finset ι) (π : ι → ℝ) (f : ι → ℕ → ℝ)
    (S : Finset Ω) (p w : Ω → ℝ) (Z : ι → Ω → ℕ) {J : ℕ}
    (H : ℕ → ℝ) {M : ℝ}
    (hm : ∑ z ∈ S, p z = M) (hw : ∀ z ∈ S, p z ≤ w z)
    (hπ : ∀ i ∈ T, 0 ≤ π i) (hf : ∀ i ∈ T, Profile J (f i))
    (hZ : ∀ i ∈ T, ∀ z ∈ S, 1 ≤ Z i z)
    (hH : ∀ i ∈ T, ∀ j < J, (∑ z ∈ S, w z * hinge (j+1) (Z i z)) ≤ H (j+1)) :
    loss T π f S p Z ≤ aggregate T π f 1 * M + charge J (aggregate T π f) H := by
  rw [aggregate_charge]
  exact priced_loss T π f S p w Z (fun _ => H) hm hw hπ hf hZ hH

/-- The scalar step from the first incidence inequality to a lower bound on
the ratio. No sign hypothesis on individual entries of H is used here. -/
lemma ratio {M R B P : ℝ} (h : M ≤ B*M + P) (hB : B < 1)
    (hR : 0 < R) (hM : R ≤ M) : 1 ≤ P / ((1-B)*R) := by
  have h₀ := sub_pos.mpr hB
  rw [le_div_iff₀ (mul_pos h₀ hR), one_mul]
  exact (mul_le_mul_of_nonneg_left hM h₀.le).trans (by linarith)

/-- The necessary ratio with different prices for different cofactors. -/
theorem necessary_priced (T : Finset ι) (π : ι → ℝ) (f : ι → ℕ → ℝ)
    (S : Finset Ω) (p w : Ω → ℝ) (Z : ι → Ω → ℕ) {J : ℕ}
    (H : ι → ℕ → ℝ) {M R : ℝ}
    (hm : ∑ z ∈ S, p z = M) (hw : ∀ z ∈ S, p z ≤ w z)
    (hπ : ∀ i ∈ T, 0 ≤ π i) (hf : ∀ i ∈ T, Profile J (f i))
    (hZ : ∀ i ∈ T, ∀ z ∈ S, 1 ≤ Z i z)
    (hH : ∀ i ∈ T, ∀ j < J, (∑ z ∈ S, w z * hinge (j+1) (Z i z)) ≤ H i (j+1))
    (hcover : M ≤ loss T π f S p Z) (hB : aggregate T π f 1 < 1)
    (hR : 0 < R) (hM : R ≤ M) :
    1 ≤ (∑ i ∈ T, π i * charge J (f i) (H i)) / ((1 - aggregate T π f 1)*R) :=
  ratio (hcover.trans (priced_loss T π f S p w Z H hm hw hπ hf hZ hH)) hB hR hM

/-- The finite necessary condition in Section 5 with D = aggregate T π f. -/
theorem necessary (T : Finset ι) (π : ι → ℝ) (f : ι → ℕ → ℝ)
    (S : Finset Ω) (p w : Ω → ℝ) (Z : ι → Ω → ℕ) {J : ℕ}
    (H : ℕ → ℝ) {M R : ℝ}
    (hm : ∑ z ∈ S, p z = M) (hw : ∀ z ∈ S, p z ≤ w z)
    (hπ : ∀ i ∈ T, 0 ≤ π i) (hf : ∀ i ∈ T, Profile J (f i))
    (hZ : ∀ i ∈ T, ∀ z ∈ S, 1 ≤ Z i z)
    (hH : ∀ i ∈ T, ∀ j < J, (∑ z ∈ S, w z * hinge (j+1) (Z i z)) ≤ H (j+1))
    (hcover : M ≤ loss T π f S p Z) (hB : aggregate T π f 1 < 1)
    (hR : 0 < R) (hM : R ≤ M) :
    1 ≤ charge J (aggregate T π f) H / ((1 - aggregate T π f 1)*R) :=
  ratio (hcover.trans (uniform_loss T π f S p w Z H hm hw hπ hf hZ hH)) hB hR hM

/-! The infinite version avoids interchanging two infinite series. The
load space remains finite. It suffices to have the aggregate sums at the
finite knot values 1,...,J+1 and the given lower bound on covered mass. -/

/-- Linearity of the finite list of hinge coefficients for a convergent sum. -/
theorem charge_hasSum (π : ι → ℝ) (f : ι → ℕ → ℝ) (D : ℕ → ℝ)
    (J : ℕ) (H : ℕ → ℝ)
    (hD : ∀ x, 1 ≤ x → x ≤ J+1 → HasSum (fun i => π i * f i x) (D x)) :
    HasSum (fun i => π i * charge J (f i) H) (charge J D H) := by
  have hs (x : ℕ) (hx : x ≤ J) : HasSum (fun i => π i * slope (f i) x) (slope D x) := by
    by_cases h : x = 0
    · simp [slope, h]
    · simpa only [slope, if_neg h, mul_sub] using
        (hD (x+1) (by omega) (by omega)).sub (hD x (by omega) (by omega))
  have hj (j : ℕ) (hj : j ∈ range J) :
      HasSum (fun i => π i * jump (f i) j * H (j+1)) (jump D j * H (j+1)) := by
    have hj' := mem_range.mp hj
    simpa only [jump, mul_sub] using
      ((hs (j+1) (by omega)).sub (hs j (by omega))).mul_right (H (j+1))
  simpa only [charge, mul_sum, mul_assoc] using
    (hasSum_sum (f := fun j i => π i * jump (f i) j * H (j+1)) hj)

theorem necessary_infinite (π : ι → ℝ) (f : ι → ℕ → ℝ) (D : ℕ → ℝ)
    (S : Finset Ω) (p w : Ω → ℝ) (Z : ι → Ω → ℕ) {J : ℕ}
    (H : ℕ → ℝ) {M L R : ℝ}
    (hm : ∑ z ∈ S, p z = M) (hw : ∀ z ∈ S, p z ≤ w z)
    (hπ : ∀ i, 0 ≤ π i) (hf : ∀ i, Profile J (f i))
    (hZ : ∀ i, ∀ z ∈ S, 1 ≤ Z i z)
    (hH : ∀ i, ∀ j < J, (∑ z ∈ S, w z * hinge (j+1) (Z i z)) ≤ H (j+1))
    (hD : ∀ x, 1 ≤ x → x ≤ J+1 → HasSum (fun i => π i * f i x) (D x))
    (hL : HasSum (fun i => π i * ∑ z ∈ S, p z * f i (Z i z)) L)
    (hcover : M ≤ L) (hB : D 1 < 1) (hR : 0 < R) (hM : R ≤ M) :
    1 ≤ charge J D H / ((1 - D 1)*R) := by
  have hlim := ((hD 1 le_rfl (by omega)).mul_right M).add (charge_hasSum π f D J H hD)
  apply ratio (hcover.trans (hasSum_le _ hL hlim)) hB hR hM
  intro i
  rw [mul_assoc, ← mul_add]
  exact mul_le_mul_of_nonneg_left
    (one_price S p w (Z i) (hf i) H hm hw (hZ i) (hH i)) (hπ i)

/-! A state can encode both the prime and all auxiliary coordinates, before
Jensen. The cofactor labels and weights may depend on the state. -/

def stateLoss (T : Finset ι) (wt : ι → ℝ) (b d : ℝ)
    (S : Finset Ω) (p : Ω → ℝ) (Z : ι → Ω → ℕ) : ℝ :=
  ∑ z ∈ S, p z * (max ((∑ i ∈ T, wt i * Z i z)-b) 0 / d)

/-- The whole one-state bound, from an unaveraged positive part to prices. -/
theorem state_bound (T : Finset ι) (wt : ι → ℝ) {a b d : ℝ}
    (S : Finset Ω) (p w : Ω → ℝ) (Z : ι → Ω → ℕ)
    {J : ℕ} (hJ : 1 ≤ J) (H : ℕ → ℝ) {M : ℝ}
    (hm : ∑ z ∈ S, p z = M) (hp : ∀ z ∈ S, 0 ≤ p z) (hw : ∀ z ∈ S, p z ≤ w z)
    (ha : 0 < a) (hd : 0 < d) (hcut : b ≤ a*J)
    (hwt : ∀ i ∈ T, 0 ≤ wt i) (hs : ∑ i ∈ T, wt i = a)
    (hZ : ∀ i ∈ T, ∀ z ∈ S, 1 ≤ Z i z)
    (hH : ∀ i ∈ T, ∀ j < J, (∑ z ∈ S, w z * hinge (j+1) (Z i z)) ≤ H (j+1)) :
    stateLoss T wt b d S p Z ≤ stage a b d 1 * M + charge J (stage a b d) H := by
  let f := stage a b d
  have hf := stage_profile hJ ha.le hd hcut
  let P := f 1 * M + charge J f H
  have hcost : stateLoss T wt b d S p Z ≤
      ∑ z ∈ S, p z * (∑ i ∈ T, (wt i / a) * f (Z i z)) :=
    sum_le_sum fun z hz => mul_le_mul_of_nonneg_left
      (stage_jensen T wt (fun i => Z i z) ha hd hwt hs) (hp z hz)
  apply hcost.trans
  simp only [mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ i ∈ T, (wt i / a) * P := by
      refine sum_le_sum fun i hi => ?_
      have h := mul_le_mul_of_nonneg_left (one_price S p w (Z i) hf H hm hw
        (hZ i hi) (hH i hi)) (div_nonneg (hwt i hi) ha.le)
      rw [mul_sum] at h
      simpa only [f, P, mul_left_comm (p _) (wt i / a)] using h
    _ = _ := by rw [← sum_mul, ← sum_div, hs, div_self ha.ne', one_mul]

variable {A : Type*}

/-- All finite stages, directly from the loss before Jensen. State r has
multiplicity parameter a r, threshold b r, denominator d r and weight μ r.
The knot condition b r ≤ a r * J supplies an affine tail for every state. -/
theorem necessary_stages (U : Finset A) (μ a b d : A → ℝ)
    (T : A → Finset ι) (wt : A → ι → ℝ)
    (S : Finset Ω) (p w : Ω → ℝ) (Z : A → ι → Ω → ℕ)
    {J : ℕ} (hJ : 1 ≤ J) (H : ℕ → ℝ) {M R : ℝ}
    (hm : ∑ z ∈ S, p z = M) (hp : ∀ z ∈ S, 0 ≤ p z) (hw : ∀ z ∈ S, p z ≤ w z)
    (hμ : ∀ r ∈ U, 0 ≤ μ r) (ha : ∀ r ∈ U, 0 < a r) (hd : ∀ r ∈ U, 0 < d r)
    (hcut : ∀ r ∈ U, b r ≤ a r*J)
    (hwt : ∀ r ∈ U, ∀ i ∈ T r, 0 ≤ wt r i) (hs : ∀ r ∈ U, ∑ i ∈ T r, wt r i = a r)
    (hZ : ∀ r ∈ U, ∀ i ∈ T r, ∀ z ∈ S, 1 ≤ Z r i z)
    (hH : ∀ r ∈ U, ∀ i ∈ T r, ∀ j < J,
      (∑ z ∈ S, w z * hinge (j+1) (Z r i z)) ≤ H (j+1))
    (hcover : M ≤ ∑ r ∈ U, μ r * stateLoss (T r) (wt r) (b r) (d r) S p (Z r))
    (hB : aggregate U μ (fun r => stage (a r) (b r) (d r)) 1 < 1)
    (hR : 0 < R) (hM : R ≤ M) :
    let D := aggregate U μ (fun r => stage (a r) (b r) (d r))
    1 ≤ charge J D H / ((1-D 1)*R) := by
  dsimp only
  apply ratio (hcover.trans _) hB hR hM
  rw [aggregate_charge, aggregate, sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun r hr => ?_
  rw [mul_assoc, ← mul_add]
  exact mul_le_mul_of_nonneg_left
    (state_bound (T r) (wt r) S p w (Z r) hJ H hm hp hw (ha r hr) (hd r hr)
      (hcut r hr) (hwt r hr) (hs r hr) (hZ r hr) (hH r hr)) (hμ r hr)

/-! Passage to vertices. The interpolation hypotheses encode the separate
convexity of the geometric bounds and the separate affinity of R. -/

theorem aggregate_profile (T : Finset ι) (π : ι → ℝ) (f : ι → ℕ → ℝ) {J : ℕ}
    (hπ : ∀ i ∈ T, 0 ≤ π i) (hf : ∀ i ∈ T, Profile J (f i)) :
    Profile J (aggregate T π f) := by
  constructor
  · intro j hj
    rw [aggregate_jump]
    exact sum_nonneg fun i hi => mul_nonneg (hπ i hi) ((hf i hi).convex j hj)
  · intro x hx
    rw [aggregate_slope, aggregate_slope]
    exact sum_congr rfl fun i hi => by rw [(hf i hi).affine x hx]

theorem vertex_witness (V : Finset A) (t r : A → ℝ) (K : A → ℕ → ℝ)
    {D H : ℕ → ℝ} {J : ℕ} {R : ℝ} (hf : Profile J D)
    (hB : D 1 < 1) (hR : 0 < R) (h : 1 ≤ charge J D H / ((1-D 1)*R))
    (ht : ∀ v ∈ V, 0 ≤ t v) (hr : ∀ v ∈ V, 0 < r v)
    (ha : ∑ v ∈ V, t v * r v = R)
    (hc : ∀ j < J, H (j+1) ≤ ∑ v ∈ V, t v * K v (j+1)) :
    ∃ v ∈ V, 1 ≤ charge J D (K v) / ((1-D 1)*r v) := by
  have h₀ := sub_pos.mpr hB
  rw [le_div_iff₀ (mul_pos h₀ hR), one_mul] at h
  have hprice : charge J D H ≤ ∑ v ∈ V, t v * charge J D (K v) := by
    unfold charge
    simp only [mul_sum]
    rw [sum_comm (s := V)]
    refine sum_le_sum fun j hj => ?_
    have hj' := mem_range.mp hj
    apply (mul_le_mul_of_nonneg_left (hc j hj') (hf.convex j hj')).trans_eq
    rw [mul_sum]
    exact sum_congr rfl fun v _ => by ring
  by_contra! hneg
  have hex : ∃ v ∈ V, 0 < t v := by
    by_contra! hn
    have hz : ∑ v ∈ V, t v * r v = 0 := sum_eq_zero fun v hv => by
      rw [le_antisymm (hn v hv) (ht v hv), zero_mul]
    linarith
  have hbad (v : A) (hv : v ∈ V) : charge J D (K v) < (1-D 1)*r v := by
    have hx := hneg v hv
    rwa [div_lt_iff₀ (mul_pos h₀ (hr v hv)), one_mul] at hx
  have hstrict : ∑ v ∈ V, t v * charge J D (K v) < (1-D 1)*R := by
    rw [← ha, mul_sum]
    obtain ⟨u, hu, hu'⟩ := hex
    apply sum_lt_sum
    · intro v hv
      rw [mul_left_comm (1-D 1)]
      exact mul_le_mul_of_nonneg_left (hbad v hv).le (ht v hv)
    · exact ⟨u, hu, by rw [mul_left_comm (1-D 1)]; exact mul_lt_mul_of_pos_left (hbad u hu) hu'⟩
  exact (lt_irrefl _) ((h.trans hprice).trans_lt hstrict)

end
end OddCoverHinge

#print axioms OddCoverHinge.expansion
#print axioms OddCoverHinge.stage_profile
#print axioms OddCoverHinge.stage_jensen
#print axioms OddCoverHinge.one_price
#print axioms OddCoverHinge.priced_loss
#print axioms OddCoverHinge.uniform_loss
#print axioms OddCoverHinge.necessary_priced
#print axioms OddCoverHinge.necessary
#print axioms OddCoverHinge.necessary_infinite
#print axioms OddCoverHinge.state_bound
#print axioms OddCoverHinge.necessary_stages
#print axioms OddCoverHinge.aggregate_profile
#print axioms OddCoverHinge.vertex_witness
