import Entries15

/-! Each cofactor contributes a positive linear functional of its
hinges. It can be evaluated once and used at every cell and vertex. -/
namespace OddCoverGroups
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverAnalytic OddCoverHinge OddCoverSplit
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
variable {n : ℕ} {d : Table n} {q : Axis (Fin n)}
  {qs : List (Axis (Fin n))} {b : Fin n → ℕ} {m : ℕ} {M K : Finset (Fin n)}

abbrev Tariff := (ℕ → ℝ) → ℝ
def ramp (x : ℝ) (j : ℕ) := max (x-j) 0

def blend (k m j : ℕ) (f : ℕ → ℝ) :=
  if m < k then
    (if j = 0 then f (k/m)
     else (1-frac12 k m)*f (k/m) + frac12 k m*f (k/m+1))
  else f 1

lemma ramp_max (x c : ℕ) (hc : 1 ≤ c) : ramp x c = hinge c (max 1 x) := by
  unfold ramp hinge
  by_cases h : c ≤ x
  · rw [max_eq_right (hc.trans h),Nat.cast_sub h,max_eq_left (sub_nonneg.mpr (Nat.cast_le.mpr h))]
  · rw [Nat.sub_eq_zero_of_le (max_le hc (by omega)),Nat.cast_zero,
      max_eq_right (sub_nonpos.mpr (Nat.cast_le.mpr (by omega)))]

lemma blend_eq (k j x : ℕ) (hm : 0 < m) :
    piece k m j (max 1 x) = blend k m j (ramp x) := by
  by_cases h : m < k
  · have he : 1 ≤ k / m := (Nat.le_div_iff_mul_le hm).mpr (by simpa using h.le)
    simp only [piece,blend,blended12,if_pos h,ramp_max x _ he,ramp_max x _ (Nat.succ_pos _)]
  · simp only [piece,blend,if_neg h,ramp_max x 1 le_rfl]

def instant (q : Axis (Fin n)) (qs : List (Axis (Fin n))) (m : ℕ)
    (b : Fin n → ℕ) (M : Finset (Fin n)) (i : Fin n) (f : ℕ → ℝ) :=
  (∑ r ∈ range q.H, geom q.p r *
    (if live q qs M r i then blend (threshold q.p) m (b i) f else 0)) /
      denom q.p (threshold q.p)

def future (i : Fin n) : List (Axis (Fin n)) → ℕ → (Fin n → ℕ) →
    Finset (Fin n) → Tariff
  | [], _, _, _, _ => 0
  | q::qs, m, b, M, f =>
      instant q qs m b M i f +
        ∑ j ∈ q.levels, q.law 1 j *
          future i qs (m*(j+1)) (extend q j b) (keep q M j) f

lemma stage_groups (H : Track d (q::qs) m b M) (hk : Reps d K) (W : Fin n → ℝ) :
    variableStage q (endpoints q qs univ) (threshold q.p) m b (mask M W) =
    ∑ i ∈ K, instant q qs m b M i (ramp (groupCount d W i)) := by
  unfold variableStage instant
  simp_rw [entry_groups H hk,blend_eq _ _ _ H.pos,mul_sum]
  rw [sum_comm,sum_div]

theorem marginal_groups (H : Track d qs m b M) (hk : Reps d K) (W : Fin n → ℝ) :
    marginal univ qs m b (mask M W) =
      ∑ i ∈ K, future i qs m b M (ramp (groupCount d W i)) := by
  induction qs generalizing m b M with
  | nil => simp [marginal,future]
  | cons q qs ih =>
    have go (j : ℕ) :
        marginal univ qs (m*(j+1)) (extend q j b) (q.accept j (mask M W)) =
        ∑ i ∈ K, future i qs (m*(j+1)) (extend q j b) (keep q M j) (ramp (groupCount d W i)) := by
      rw [accept_mask]
      exact ih (H.step j)
    simp only [marginal,future,stage_groups H hk,go,mul_sum,sum_add_distrib]
    rw [sum_comm (s:=q.levels)]

end
end OddCoverGroups
#print axioms OddCoverGroups.stage_groups
#print axioms OddCoverGroups.marginal_groups
