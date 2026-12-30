import Fraction12
import Plane12

/-!
# Charging one actual endpoint set at all heights

The cofactor state has M slots, slot 0 for the zero vector. No restriction on
the heights of prefixes is imposed. Each surviving incidence carries a single
slot number. An empty slot is padded to one, giving the lower bound on the
load required by the saturated threshold calculation.
-/

namespace OddCoverAnalytic
open Finset OddCoverLive OddCoverSplit OddCoverHinge
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000

variable {ι : Type*}

def Admissible (M : ℕ) (b : ι → ℕ) (w : ι → ℝ) : Prop :=
  ∀ i, w i = 0 ∨ (w i = 1 ∧ b i < M)

def geom (p : ℕ) (a : ℕ) : ℝ := ((p:ℝ)-1)/(p:ℝ)^(a+1)

def count (q : Axis ι) (L : Finset ι) (b : ι → ℕ) (w : ι → ℝ) (a j : ℕ) : ℕ :=
  (L.filter fun i => q.d i = a+1 ∧ b i = j ∧ w i = 1).card

def padded (q : Axis ι) (L : Finset ι) (b : ι → ℕ) (w : ι → ℝ) (a j : ℕ) : ℕ :=
  max 1 (count q L b w a j)

def entry (k M : ℕ) (Z : ℕ → ℕ) : ℝ :=
  if M < k then hinge (k/M) (Z 0) + ∑ j ∈ Ico 1 M, blended12 k M (Z j)
  else excess k M + ∑ j ∈ range M, hinge 1 (Z j)

def denom (p k : ℕ) : ℝ := (p:ℝ)-1-k

def Correct (q : Axis ι) (k : ℕ) : Prop :=
  q.pad = 0 ∧ 0 < denom q.p k ∧ q.c = ((q.p:ℝ)-1)/denom q.p k

def stage (q : Axis ι) (L : Finset ι) (k M : ℕ) (b : ι → ℕ) (w : ι → ℝ) : ℝ :=
  (∑ a ∈ range q.H, geom q.p a * entry k M (padded q L b w a)) / denom q.p k

lemma geom_nonneg (q : Axis ι) (a : ℕ) : 0 ≤ geom q.p a :=
  div_nonneg (sub_nonneg.mpr (by exact_mod_cast q.hp.le)) (pow_nonneg q.pposR.le _)

lemma geom_mass (q : Axis ι) (n : ℕ) :
    (∑ a ∈ range n, geom q.p a) = 1 - 1/(q.p:ℝ)^n := by
  have h := q.pposR
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, geom, pow_succ]
    field_simp
    ring

lemma count_cast (q : Axis ι) (L : Finset ι) {M : ℕ} {b : ι → ℕ} {w : ι → ℝ}
    (hw : Admissible M b w) (a : ℕ) :
    ((∑ j ∈ range M, count q L b w a j : ℕ) : ℝ) =
      ∑ i ∈ L, if q.d i = a+1 then w i else 0 := by
  rw [Nat.cast_sum]
  have h (j : ℕ) : (count q L b w a j : ℝ) =
      ∑ i ∈ L, if q.d i = a+1 ∧ b i = j ∧ w i = 1 then (1:ℝ) else 0 := by
    simp [count]
  simp only [h]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rcases hw i with he|⟨he,hb⟩
  · simp [he]
  · by_cases hd : q.d i = a+1 <;> simp [he,hd,hb]

lemma charge_identity (q : Axis ι) (L : Finset ι) {M : ℕ} {b : ι → ℕ} {w : ι → ℝ}
    (hw : Admissible M b w) (hd : ∀ i ∈ L, 0 < q.d i) (hpad : q.pad = 0) :
    ((q.p:ℝ)-1) * q.budget L w =
      ∑ a ∈ range q.H, geom q.p a * ((∑ j ∈ range M, count q L b w a j : ℕ) : ℝ) := by
  simp only [Axis.budget, hpad, zero_add, count_cast q L hw, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  have pos := hd i hi
  have up := q.hd i
  rw [sum_eq_single_of_mem (q.d i - 1) (mem_range.mpr (by omega))]
  · rw [geom, Nat.sub_add_cancel pos, if_pos rfl]
    ring
  · intro a _ ne
    rw [if_neg (by omega : q.d i ≠ a+1), mul_zero]

lemma entry_nonneg (k : ℕ) {M : ℕ} (hm : 0 < M) (Z : ℕ → ℕ) (hz : ∀ j < M, 1 ≤ Z j) :
    0 ≤ entry k M Z :=
  le_trans (Nat.cast_nonneg _) (table_split12 k hm Z hz)

lemma entry_dominates (q : Axis ι) (L : Finset ι) (k : ℕ) {M : ℕ}
    (hm : 0 < M) (b : ι → ℕ) (w : ι → ℝ) (a : ℕ) :
    ((∑ j ∈ range M, count q L b w a j : ℕ) : ℝ) - k ≤
      entry k M (padded q L b w a) := by
  apply le_trans _ (table_split12 k hm (padded q L b w a) (fun _ _ => le_max_left _ _))
  apply le_trans _ (hinge_dominates12 _ _)
  exact sub_le_sub (Nat.cast_le.mpr (sum_le_sum fun j _ => le_max_right _ _)) le_rfl

theorem loss_le_stage (q : Axis ι) (L : Finset ι) {k M : ℕ} {b : ι → ℕ} {w : ι → ℝ}
    (hw : Admissible M b w) (hm : 0 < M) (hd : ∀ i ∈ L, 0 < q.d i)
    (h : Correct q k) : q.loss L w ≤ stage q L k M b w := by
  obtain ⟨hp, hden, hc⟩ := h
  unfold Axis.loss stage
  apply max_le
  · rw [hc, le_div_iff₀ hden]
    calc
      _ = ((q.p:ℝ)-1)*q.budget L w - k := by
          rw [add_mul, sub_mul, one_mul, div_mul_cancel₀ _ hden.ne',
            mul_right_comm _ (q.budget L w), div_mul_cancel₀ _ hden.ne']
          unfold denom
          ring
      _ ≤ ∑ a ∈ range q.H, geom q.p a *
          (((∑ j ∈ range M, count q L b w a j : ℕ) : ℝ) - k) := by
        rw [charge_identity q L hw hd hp]
        simp only [mul_sub, sum_sub_distrib, ← sum_mul, geom_mass]
        exact sub_le_sub le_rfl (mul_le_of_le_one_left (Nat.cast_nonneg _)
          (sub_le_self _ (div_nonneg zero_le_one (pow_nonneg q.pposR.le _))))
      _ ≤ _ := sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
        (entry_dominates q L k hm b w a) (geom_nonneg q a)
  · exact div_nonneg (sum_nonneg fun a _ => mul_nonneg (geom_nonneg q a)
      (entry_nonneg k hm _ (fun _ _ => le_max_left _ _))) hden.le

end
end OddCoverAnalytic
#print axioms OddCoverAnalytic.charge_identity
#print axioms OddCoverAnalytic.loss_le_stage
