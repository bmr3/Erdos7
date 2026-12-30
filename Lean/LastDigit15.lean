import TailPrice15

/-! Geometric scaling in the final positive digit. Only that digit
produces an endpoint charge. Earlier digits are left unchanged because
they determine acceptance and the slot mix. -/
namespace OddCoverSlots
open Finset OddCoverLive OddCoverAnalytic OddCoverGroups OddCoverShape OddCoverMixed
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000

def dormant (qs : List Digit) := ¬ ∃ q ∈ qs, 0 < q.e

def normDigits : List Digit → List Digit
  | [] => []
  | q::qs => if dormant qs ∧ 0 < q.e then {q with e := 1}::qs else q::normDigits qs

def digitWeight : List Digit → ℝ
  | [] => 1
  | q::qs => if dormant qs ∧ 0 < q.e then (1/(q.p:ℝ))^(q.e-1) else digitWeight qs

lemma dormant_cons (q : Digit) (qs : List Digit) :
    dormant (q :: qs) ↔ q.e = 0 ∧ dormant qs := by
  simp [dormant]

lemma norm_dormant (qs : List Digit) : dormant (normDigits qs) ↔ dormant qs := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    rw [normDigits]
    split
    · next h => simp [dormant_cons, h.2.ne']
    · simp only [dormant_cons, ih]

lemma charge_dormant {qs : List Digit} (h : dormant qs) (m s : ℕ) (f : ℕ → ℝ) :
    charge qs m s f = 0 := by
  induction qs generalizing m s with
  | nil => rfl
  | cons q qs ih =>
    obtain ⟨he, hq⟩ := (dormant_cons q qs).mp h
    simp [charge,paid,he,collapse,ih hq]

lemma collapse_smul (p : ℕ) (c : ℝ) (d m : ℕ) (G : ℕ → ℝ) (w : ℝ) :
    collapse p c d m (fun x => w * G x) = w * collapse p c d m G := by
  unfold collapse
  rw [mul_add,mul_sum]
  exact congrArg₂ (· + ·) (sum_congr rfl fun j _ => mul_left_comm _ _ _) (mul_left_comm _ _ _)

lemma firstCollapse_smul (p : ℕ) (c γ : ℝ) (d : ℕ) (G : ℕ → ℝ) (w : ℝ) :
    firstCollapse p c γ d (fun x => w * G x) = w * firstCollapse p c γ d G := by
  unfold firstCollapse
  rw [collapse_smul,mul_add]
  split <;> ring

lemma geom_scaling (p a : ℕ) : geom p a = (1/(p:ℝ))^a * geom p 0 := by
  simp only [geom,zero_add,pow_succ,div_eq_mul_inv,mul_inv_rev,one_mul,inv_pow]
  ring

lemma paid_last (q : Digit) (qs : List Digit) (h : dormant qs) (hp : 0 < q.e)
    (m s : ℕ) (f : ℕ → ℝ) :
    paid q qs m s f =
      (1/(q.p:ℝ))^(q.e-1) * paid {q with e := 1} qs m s f := by
  unfold dormant at h
  simp only [paid,if_pos (And.intro hp h),if_pos (And.intro (show 0 < 1 by decide) h),Nat.sub_self]
  rw [geom_scaling q.p (q.e-1)]
  ring

theorem charge_normal (qs : List Digit) (m s : ℕ) (f : ℕ → ℝ) :
    charge qs m s f = digitWeight qs * charge (normDigits qs) m s f := by
  induction qs generalizing m s with
  | nil => simp [charge,normDigits,digitWeight]
  | cons q qs ih =>
    rw [normDigits,digitWeight]
    by_cases h : dormant qs ∧ 0 < q.e
    · rw [if_pos h,if_pos h,charge,charge,paid_last q qs h.1 h.2]
      simp [collapse,charge_dormant h.1]
    · have hn : ¬ (0 < q.e ∧ dormant qs) := fun p => h p.symm
      have hn' : ¬ (0 < q.e ∧ dormant (normDigits qs)) := by rwa [norm_dormant]
      unfold dormant at hn hn'
      rw [if_neg h,if_neg h,charge,charge,paid,paid,if_neg hn,if_neg hn',zero_add,zero_add]
      simp only [ih,collapse_smul]

def discounted (γ : ℝ) (qs : List Digit) (f : ℕ → ℝ) :=
  match qs with
  | [] => 0
  | q::rs => firstCollapse q.p q.c γ q.e (fun a => charge rs a q.e f)

theorem discounted_normal (γ : ℝ) (qs : List Digit) (f : ℕ → ℝ) :
    discounted γ qs f = digitWeight qs * discounted γ (normDigits qs) f := by
  cases qs with
  | nil => simp [discounted,normDigits,digitWeight]
  | cons q qs =>
    rw [normDigits,digitWeight]
    by_cases h : dormant qs ∧ 0 < q.e
    · rw [if_pos h,if_pos h]
      simp [discounted,firstCollapse,collapse,charge_dormant h.1]
    · rw [if_neg h,if_neg h,discounted,discounted]
      conv_lhs => arg 5; ext a; rw [charge_normal]
      exact firstCollapse_smul _ _ _ _ _ _

end
end OddCoverSlots
#print axioms OddCoverSlots.charge_normal
#print axioms OddCoverSlots.discounted_normal
