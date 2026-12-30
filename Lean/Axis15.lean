import Base13

/-! Finite and completed geometric laws for the variable prices.
For a height H, index j is the number of positive choices, and j+1
is the number of available slots. A finite law has a terminal atom at H.
The affine correction beyond H is kept separate. -/
namespace OddCoverAnalytic
open Finset OddCoverLive
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 4000
variable {ι : Type*}

/-- Nonterminal mass, parametrized solely by prime and cap. -/
def density15 (p : ℕ) (c : ℝ) (j : ℕ) :=
  if j = 0 then 1 - c/(p:ℝ) else c*((p:ℝ)-1)/(p:ℝ)^(j+1)

lemma law_zero (q : Axis ι) (hh : 1 ≤ q.H) :
    q.law 1 0 = 1 - q.c/(q.p:ℝ) := by
  simp [Axis.law, Axis.tail, hh]

lemma law_inside (q : Axis ι) {j : ℕ} (hj : j < q.H) :
    q.law 1 j = density15 q.p q.c j := by
  by_cases hz : j = 0
  · subst j
    exact law_zero q hj
  have hu : j+1 ≤ q.H := hj
  have hp := q.pposR
  simp only [Axis.law, Axis.tail, if_pos hj.le, if_pos hu, if_neg hz,
    Nat.succ_ne_zero, if_false, density15, pow_succ]
  field_simp

lemma law_terminal (q : Axis ι) (hh : 1 ≤ q.H) :
    q.law 1 q.H = q.c/(q.p:ℝ)^q.H := by
  simp [Axis.law, Axis.tail, Nat.ne_of_gt hh]

lemma law_positive (q : Axis ι) (hh : 1 ≤ q.H) :
    (∑ j ∈ q.levels, if 0 < j then q.law 1 j else 0) = q.c/(q.p:ℝ) := by
  simpa [Axis.tail,hh] using q.marginal 1 1 hh

lemma law_at_least (q : Axis ι) {r : ℕ} (hr : 0 < r) :
    (∑ j ∈ q.levels, if r ≤ j then q.law 1 j else 0) =
      if r ≤ q.H then q.c/(q.p:ℝ)^r else 0 := by
  by_cases h : r ≤ q.H
  · rw [q.marginal _ _ h, Axis.tail, if_pos h, if_pos h,if_neg hr.ne']
  rw [if_neg h]
  refine sum_eq_zero fun j hj => if_neg ?_
  have := mem_range.mp hj
  omega

lemma law_average (q : Axis ι) :
    (∑ j ∈ q.levels, q.law 1 j * (j:ℝ)) =
      q.c/((q.p:ℝ)-1) - adj q q.H := by
  rw [by_parts q (fun j => (j:ℝ))]
  simp only [Nat.cast_zero,zero_add,Nat.cast_add,Nat.cast_one,add_sub_cancel_left,mul_one,
    ← adj_diff, sum_range_sub']
  simp [adj]

lemma slot_average (q : Axis ι) :
    (∑ j ∈ q.levels, q.law 1 j * ((j:ℝ)+1)) =
      1 + q.c/((q.p:ℝ)-1) - adj q q.H := by
  simp only [mul_add,mul_one,sum_add_distrib,law_average,q.law_mass]
  ring

lemma positive_slots (q : Axis ι) (hh : 1 ≤ q.H) :
    (∑ j ∈ q.levels, if 0 < j then q.law 1 j * ((j:ℝ)+1) else 0) =
      q.c/(q.p:ℝ) + q.c/((q.p:ℝ)-1) - adj q q.H := by
  have h (j : ℕ) : (if 0 < j then q.law 1 j * ((j:ℝ)+1) else 0) =
      q.law 1 j * (j:ℝ) + if 0 < j then q.law 1 j else 0 := by
    cases j <;> simp [mul_add]
  simp only [h, sum_add_distrib, law_average, law_positive q hh]
  ring

/-- Below a fixed product threshold, enumerate the original small
states only. For m*(j+1)<k the condition j<(k-1)/m is exact. -/
theorem short_slots (q : Axis ι) {m k : ℕ} (hm : 0 < m) (hk : 0 < k) (g : ℕ → ℝ) :
    (∑ j ∈ q.levels, if m*(j+1)<k then q.law 1 j * g j else 0) =
      ∑ j ∈ range (min (q.H+1) ((k-1)/m)), q.law 1 j * g j := by
  rw [← sum_filter]
  have he : q.levels.filter (fun j => m*(j+1) < k) =
      range (min (q.H+1) ((k-1)/m)) := by
    ext j
    simp only [mem_filter,Axis.levels,mem_range,lt_min_iff]
    rw [show j < (k-1)/m ↔ j+1 ≤ (k-1)/m by omega, Nat.le_div_iff_mul_le hm,mul_comm (j+1)]
    omega
  rw [he]

theorem short_density (q : Axis ι) {m k : ℕ} (hm : 0 < m) (hk : 0 < k)
    (hh : (k-1)/m ≤ q.H) (g : ℕ → ℝ) :
    (∑ j ∈ q.levels, if m*(j+1)<k then q.law 1 j * g j else 0) =
      ∑ j ∈ range ((k-1)/m), density15 q.p q.c j * g j := by
  rw [short_slots q hm hk,min_eq_right (by omega : (k-1)/m ≤ q.H+1)]
  exact sum_congr rfl fun j hj => by rw [law_inside q ((mem_range.mp hj).trans_le hh)]

end
end OddCoverAnalytic
#print axioms OddCoverAnalytic.law_inside
#print axioms OddCoverAnalytic.law_terminal
#print axioms OddCoverAnalytic.slot_average
#print axioms OddCoverAnalytic.positive_slots
#print axioms OddCoverAnalytic.short_density
