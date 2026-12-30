import Axis15

/-! A finite sum for an unbounded geometric axis. It includes the expected
slot count, a base contribution, the indicator of a positive digit and
the exact corrections on products below the threshold. -/
namespace OddCoverAnalytic
open Finset OddCoverLive
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 4500
variable {ι : Type*}

def adjust15 (m k : ℕ) (A B C : ℝ) (g : ℕ → ℝ) (j : ℕ) : ℝ :=
  ((j:ℝ)+1)*A + B + (if 0 < j then C else 0) +
    (if m*(j+1) < k then g j else 0)

def finite15 (p : ℕ) (c : ℝ) (m k : ℕ) (A B C : ℝ) (g : ℕ → ℝ) : ℝ :=
  (1 + c/((p:ℝ)-1))*A + B + c/(p:ℝ)*C +
    ∑ j ∈ range ((k-1)/m), density15 p c j * g j

lemma average_adjust15 (q : Axis ι) {m k : ℕ} (hm : 0 < m) (hk : 0 < k)
    (h1 : 1 ≤ q.H) (hh : (k-1)/m ≤ q.H) (A B C : ℝ) (g : ℕ → ℝ) :
    (∑ j ∈ q.levels, q.law 1 j * adjust15 m k A B C g j) + adj q q.H * A =
      finite15 q.p q.c m k A B C g := by
  have E (j : ℕ) : q.law 1 j * adjust15 m k A B C g j =
      q.law 1 j * ((j:ℝ)+1) * A + q.law 1 j * B +
      (if 0 < j then q.law 1 j else 0) * C +
      (if m*(j+1) < k then q.law 1 j * g j else 0) := by
    simp only [adjust15, mul_add, mul_ite, mul_zero, ite_mul, zero_mul]
    ring
  simp only [E,sum_add_distrib,← sum_mul]
  rw [slot_average, q.law_mass, law_positive q h1, short_density q hm hk hh]
  unfold finite15
  ring

lemma adjusted_difference {m k : ℕ} (hm : 0 < m) (hk : k ≤ 16)
    (A B C : ℝ) (g : ℕ → ℝ) (j : ℕ) (hj : 16 ≤ j) :
    adjust15 m k A B C g (j+1) - adjust15 m k A B C g j = A := by
  have h : k ≤ m*(j+1) :=
    (hk.trans (hj.trans (Nat.le_succ j))).trans (Nat.le_mul_of_pos_left _ hm)
  have h' := h.trans (Nat.mul_le_mul_left m (Nat.le_succ (j+1)))
  simp only [adjust15, if_neg (not_lt.mpr h), if_neg (not_lt.mpr h'),
    if_pos (show 0 < j by omega), if_pos (Nat.succ_pos _), Nat.cast_add, Nat.cast_one]
  ring

theorem finite15_dominates (q : Axis ι) {m k : ℕ} (hm : 0 < m) (hk : 0 < k)
    (hu : k ≤ 16) (A B C : ℝ) (g : ℕ → ℝ)
    (h : ∀ j, adjust15 m k A B C g j ≤ adjust15 m k A B C g (j+1)) :
    (∑ j ∈ q.levels, q.law 1 j * adjust15 m k A B C g j) ≤
      finite15 q.p q.c m k A B C g := by
  have hh : (k-1)/m ≤ (trunc q).H := (Nat.div_le_self _ _).trans
    (show k-1 ≤ 16 by omega)
  have D := adjusted_difference hm hu A B C g
  have F := full_dominates q (adjust15 m k A B C g) h fun j hj =>
    (D j hj).trans (D 16 le_rfl).symm
  rw [D 16 le_rfl] at F
  have h1 : 1 ≤ (trunc q).H := by change 1 ≤ 16;decide
  exact F.trans_eq (average_adjust15 (trunc q) hm hk h1 hh A B C g)

theorem finite15_constant (q : Axis ι) {m k : ℕ} (hm : 0 < m)
    (hk : 0 < k) (hu : k ≤ 16) :
    ordinary q (fun n => ((n-k:ℕ):ℝ)) m =
      (1 + q.c/((q.p:ℝ)-1)) * m - k +
        ∑ j ∈ range ((k-1)/m), density15 q.p q.c j * ((k:ℝ)-m*((j:ℝ)+1)) := by
  let g (j : ℕ) := (k:ℝ)-m*((j:ℝ)+1)
  have e (j : ℕ) :
      ((m*(j+1) - k : ℕ) : ℝ) = adjust15 m k m (-(k:ℝ)) 0 g j := by
    unfold adjust15 g
    by_cases h : m*(j+1) < k
    · rw [if_pos h, Nat.sub_eq_zero_of_le h.le]
      simp only [ite_self,Nat.cast_zero]
      ring
    · rw [if_neg h, Nat.cast_sub (not_lt.mp h)]
      simp only [ite_self, Nat.cast_mul,Nat.cast_add,Nat.cast_one]
      ring
  have hh : (k-1)/m ≤ (trunc q).H := (Nat.div_le_self _ _).trans
    (show k-1 ≤ 16 by omega)
  have h1 : 1 ≤ (trunc q).H := by change 1 ≤ 16;decide
  have E := average_adjust15 (trunc q) hm hk h1 hh m (-(k:ℝ)) 0 g
  have e' : ((m*18 - k : ℕ) : ℝ) - ((m*17 - k : ℕ) : ℝ) = m := by
    change ((m*(17+1) - k : ℕ) : ℝ) - ((m*(16+1) - k : ℕ) : ℝ) = m
    rw [e,e,adjusted_difference hm hu _ _ _ _ _ le_rfl]
  unfold ordinary
  rw [e']
  simp_rw [e]
  refine E.trans ?_
  simp only [finite15,trunc,g,mul_zero,add_zero,sub_eq_add_neg]

end
end OddCoverAnalytic
#print axioms OddCoverAnalytic.average_adjust15
#print axioms OddCoverAnalytic.finite15_dominates
#print axioms OddCoverAnalytic.finite15_constant
