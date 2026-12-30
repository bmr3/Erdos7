import Split10
import Spatial10
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum
/-!
Local inequalities for the paired 7 and 49 layers, fractional threshold
assignment, interpolation, and the conditional support sieve. No result in
this file identifies a genuine covering system with the external certificate.
-/
namespace OddCoverSupport
open Finset
noncomputable section
variable {ι : Type*}

def pos (x : ℝ) := max x 0

def blend (t x a : ℝ) := (1-t)*pos (x-a) + t*pos (x-(a+1))

lemma blend_bounds {t : ℝ} (x a : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 ≤ blend t x a ∧ x-a-t ≤ blend t x a := by
  unfold blend pos
  have h := sub_nonneg.mpr ht'
  constructor
  · exact add_nonneg (mul_nonneg h (le_max_right _ _))
      (mul_nonneg ht (le_max_right _ _))
  · calc
      x-a-t = (1-t)*(x-a) + t*(x-(a+1)) := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) h)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) ht)

theorem allocation (T : Finset ι) (x t : ι → ℝ) (a k : ℝ)
    (h : ∀ i ∈ T, t i ∈ Set.Icc (0:ℝ) 1)
    (hk : ∑ i ∈ T, (a+t i) = k) :
    pos ((∑ i ∈ T, x i)-k) ≤ ∑ i ∈ T, blend (t i) (x i) a := by
  unfold pos
  apply max_le
  · rw [← hk, ← sum_sub_distrib]
    refine sum_le_sum fun i hi => ?_
    rw [← sub_sub]
    exact (blend_bounds _ _ (h i hi).1 (h i hi).2).2
  · exact sum_nonneg fun i hi => (blend_bounds _ _ (h i hi).1 (h i hi).2).1

theorem balanced (m b h : ℝ) (hm : 1 < m) (hb : h ≤ b) (hb' : b-h ≤ m-1) :
    (b-h)/(m-1) ∈ Set.Icc (0:ℝ) 1 ∧ h+(m-1)*((b-h)/(m-1))=b := by
  have hp := sub_pos.mpr hm
  refine ⟨⟨div_nonneg (sub_nonneg.mpr hb) hp.le, (div_le_iff₀ hp).mpr ?_⟩, ?_⟩
  · simpa using hb'
  · rw [mul_div_cancel₀ _ hp.ne']
    ring

lemma pair (x y : ℝ) : pos (7*x+y) ≤ 7*pos x + pos y := by
  unfold pos
  have a := le_max_left x (0:ℝ)
  have b := le_max_left y (0:ℝ)
  have c := le_max_right x (0:ℝ)
  have d := le_max_right y (0:ℝ)
  exact max_le (by linarith) (by linarith)

/-- Bounds A,B are separate suprema. J is the joint-layer bound. -/
theorem joint_credit {A B J D u v z : ℝ}
    (hd : 0 ≤ D) (hd' : D < 1)
    (h : J ≤ 7*A+B) (hj : z ≤ J) (hu : A ≤ u) (hv : B ≤ v) :
    (6/196/(1-D))*z + (7*A+B-J)/33 ≤ (6/196/(1-D))*(7*u+v) := by
  have t := sub_pos.mpr hd'
  have hq : (1:ℝ)/33 ≤ 6/196/(1-D) := by
    apply (le_div_iff₀ t).mpr
    linarith
  have hq' : 0 ≤ (6:ℝ)/196/(1-D) := by linarith
  have he := mul_le_mul_of_nonneg_right hq (sub_nonneg.mpr h)
  have hf := mul_le_mul_of_nonneg_left (show z + (7*A+B-J) ≤ 7*u+v by linarith) hq'
  linarith

theorem primary_mixture (T : Finset ι) (p : ι → ℝ) (a b : ℝ)
    (f : ι → ℝ) (hp : ∀ i ∈ T, 0 ≤ p i) (hs : ∑ i ∈ T, p i = 1)
    (h : ∀ i ∈ T, a+f i < b) : a+∑ i ∈ T, p i*f i < b := by
  have hex : ∃ i ∈ T, 0 < p i := by
    by_contra! hn
    have hz : ∑ i ∈ T, p i ≤ 0 := sum_nonpos hn
    linarith
  have aux : ∑ i ∈ T, p i*(a+f i) < ∑ i ∈ T, p i*b := by
    apply sum_lt_sum
    · exact fun i hi => mul_le_mul_of_nonneg_left (h i hi).le (hp i hi)
    · obtain ⟨i,hi,hp'⟩ := hex
      exact ⟨i,hi,mul_lt_mul_of_pos_left (h i hi) hp'⟩
  simpa only [mul_add, sum_add_distrib, ← sum_mul, hs, one_mul] using aux

def trial (p : ℕ) : Prop := p % 2 ≠ 0 ∧ p % 3 ≠ 0 ∧ p % 5 ≠ 0
instance (p : ℕ) : Decidable (trial p) := by unfold trial; infer_instance

lemma trial_prime {p : ℕ} (hp : p.Prime) (hl : 19 < p) : trial p := by
  have f (d : ℕ) (hd : 1 < d) (hd' : d < p) : p % d ≠ 0 := by
    intro h
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h) with e|e <;> omega
  exact ⟨f 2 (by decide) (by omega), f 3 (by decide) (by omega),
    f 5 (by decide) (by omega)⟩

lemma check : ∀ a : Fin 41, ∀ b : Fin 41, 19 < a.val → a.val < b.val →
    trial a.val → trial b.val → ¬(29 ≤ a.val ∧ 31 ≤ b.val) →
    a.val = 23 ∧ (b.val=29 ∨ b.val=31 ∨ b.val=37) := by
  decide +kernel

/-- The two geometric exclusions here are hypotheses. -/
theorem sieve {a b : ℕ} (ha : a.Prime) (hb : b.Prime) (hl : 19 < a) (hab : a < b)
    (exA : ¬(23 ≤ a ∧ 41 ≤ b)) (exB : ¬(29 ≤ a ∧ 31 ≤ b)) :
    a = 23 ∧ (b = 29 ∨ b = 31 ∨ b = 37) := by
  have u := trial_prime ha hl
  have v := trial_prime hb (by omega)
  have h : 23 ≤ a := by unfold trial at u; omega
  have h' : b < 41 := by omega
  exact check ⟨a,by omega⟩ ⟨b,h'⟩ hl hab u v exB

end
end OddCoverSupport
#print axioms OddCoverSupport.allocation
#print axioms OddCoverSupport.balanced
#print axioms OddCoverSupport.pair
#print axioms OddCoverSupport.joint_credit
#print axioms OddCoverSupport.primary_mixture
#print axioms OddCoverSupport.sieve
