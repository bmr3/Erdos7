import Necessary11
import Support10
import Fixed11
/-!
# A finite weighted certificate for a two-coordinate layout

The anchor is a set of points represented by natural-number pairs.
Multiple entries at a point allow mixtures of density caps. The formulation
normalizes the price by 1-d before adding the entries. Each vertex checks
an integer upper bound for the cost and an integer lower bound for the reserve.
Construction of these witnesses for all layouts remains a separate obligation.
-/
namespace OddCoverIntegral
open OddCoverLive OddCoverBridge OddCoverSupport Finset
noncomputable section
variable {n : ℕ}

/-- Normalize each comparison before combining caps at a point. -/
def net (x d : ℝ) := (x-d)/(1-d)

lemma net_ge {x d : ℝ} (h : 1 ≤ x) (hd : d < 1) : 1 ≤ net x d :=
  (le_div_iff₀ (sub_pos.mpr hd)).mpr (by linarith)

/-- The mixture is taken over vertices, not over possible placements of the marks. -/
structure Certificate (d : Table n) (a b : Fin n → ℕ) where
  A : Finset ℕ
  u : ℕ → ℕ
  v : ℕ → ℕ
  cfg : ℕ → Config
  wt : ℕ → ℝ
  off : ℕ → ℝ
  freeAt : ∀ i ∈ A, free d (layout a b) (u i) (v i)
  nonneg : ∀ i ∈ A, 0 ≤ wt i
  offset : ∀ i ∈ A, off i < 1
  vertices : Finset ℕ
  prob : ℕ → ℝ
  prob_nn : ∀ i ∈ vertices, 0 ≤ prob i
  prob_one : ∑ i ∈ vertices, prob i = 1
  cost : ℕ → ℕ
  reserve : ℕ → ℕ
  unit : ℝ
  positive : 0 < unit
  charge_bound :
    (∑ i ∈ A, wt i * net (price d (cfg i) (weights d (layout a b) (u i) (v i))) (off i)) ≤
      ∑ j ∈ vertices, prob j * (unit * cost j)
  reserve_bound :
    (∑ j ∈ vertices, prob j * (unit * reserve j)) ≤ ∑ i ∈ A, wt i
  integer_check : ∀ i ∈ vertices, cost i < reserve i

theorem choose_low {d : Table n} {a b : Fin n → ℕ} (t : Certificate d a b) :
    ∃ u v, free d (layout a b) u v ∧ ∃ C, price d C (weights d (layout a b) u v) < 1 := by
  by_contra! h
  have le : (∑ i ∈ t.A, t.wt i) ≤
      ∑ i ∈ t.A, t.wt i *
        net (price d (t.cfg i) (weights d (layout a b) (t.u i) (t.v i))) (t.off i) := by
    refine sum_le_sum fun i hi => ?_
    apply le_mul_of_one_le_right (t.nonneg i hi)
    exact net_ge (h _ _ (t.freeAt i hi) (t.cfg i)) (t.offset i hi)
  have strict := primary_mixture t.vertices t.prob 0 0
      (fun j => t.unit * t.cost j - t.unit * t.reserve j) t.prob_nn t.prob_one
      (fun j hj => by
        rw [zero_add, sub_neg]
        exact mul_lt_mul_of_pos_left (by exact_mod_cast t.integer_check j hj) t.positive)
  simp only [zero_add, mul_sub, sum_sub_distrib, sub_neg] at strict
  exact (not_lt_of_ge (t.reserve_bound.trans (le.trans t.charge_bound))) strict

def Complete : Prop :=
  ∀ n (d : Table n) (a b : Fin n → ℕ), Function.Injective d →
    (∀ k, d k ≠ 0) → Nonempty (Certificate d a b)

theorem rank_from_certificates (h : Complete)
    {a : Fin n → ℤ} {m : Fin n → ℕ} (c : Cover a m) :
    10 ≤ (univ.lcm m).primeFactors.card := by
  refine rank_from_anchor ?_ c
  intro l d a b hi hn
  obtain ⟨t⟩ := h l d a b hi hn
  exact choose_low t

/-- Splitting the first exponent from all higher ones. The term i can be
selected after observing the first four projected marks. -/
theorem first_exponent {p a b x y : ℝ} (hp : 1 < p) (hx : x ≤ a) (hy : y ≤ b) :
    ((p-1)*x + y)/p ≤ b - ((p-1)*(b-a))/p := by
  have e : 0 < p := by linarith
  rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ e]
  have hh := mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hp.le)
  linarith

/-- Safe credit after integer rounding. -/
theorem round_down {p a b : ℕ} (hp : 0 < p) (h : a ≤ b) :
    (p-1)*a+b ≤ p*(b-((p-1)*(b-a))/p) := by
  have hdiv := Nat.mul_div_le ((p-1)*(b-a)) p
  have hmul : p*b = (p-1)*b+b := by
    nth_rw 1 [← Nat.sub_add_cancel hp]
    rw [Nat.add_mul]
    simp
  rw [Nat.mul_sub]
  have eid : (p-1)*(b-a) = (p-1)*b-(p-1)*a := Nat.mul_sub _ _ _
  have he := hdiv.trans_eq eid
  have ha := Nat.mul_le_mul_left (p-1) h
  omega
end
end OddCoverIntegral
#print axioms OddCoverIntegral.choose_low
#print axioms OddCoverIntegral.rank_from_certificates
#print axioms OddCoverIntegral.first_exponent
#print axioms OddCoverIntegral.round_down
