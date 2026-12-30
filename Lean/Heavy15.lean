import Six15

/-! The residual tariff only needs the three states 0, 1 and at least 2
for the sum of preceding exponents. The digit that ends a cofactor is
normalized to one when testing the threshold. -/
namespace OddCoverSlots
open Finset OddCoverLive OddCoverAnalytic OddCoverGroups OddCoverShape OddCoverMixed
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500

theorem heavy_cons (q : Digit) (qs : List Digit) (s : ℕ) :
    heavy (q::qs) s ↔ (dormant qs ∧ (q.e = 0 ∨ 2 ≤ s)) ∨
      (¬dormant qs ∧ heavy qs (s+q.e)) := by
  by_cases hd : dormant qs
  · by_cases he : q.e = 0
    · simp [heavy,dormant_cons,hd,he]
    · have hp : 0 < q.e := by omega
      rw [heavy,normDigits,if_pos (And.intro hd hp)]
      simp [dormant_cons,hd,he,zeros_sum hd]
  · simp [heavy,dormant_cons,hd,normDigits,add_assoc]

theorem heavy_cap (qs : List Digit) (s : ℕ) :
    heavy qs s ↔ heavy qs (min 2 s) := by
  induction qs generalizing s with
  | nil => simp [heavy,dormant]
  | cons q qs ih =>
    rw [heavy_cons,heavy_cons,ih (s+q.e),ih (min 2 s+q.e),
      show min 2 (s+q.e) = min 2 (min 2 s+q.e) by omega,
      show 2 ≤ min 2 s ↔ 2 ≤ s by omega]

lemma charge_slot_eq (qs : List Digit) (m s t : ℕ) (f : ℕ → ℝ)
    (h : s = 0 ↔ t = 0) : charge qs m s f = charge qs m t f := by
  induction qs generalizing m s t with
  | nil => rfl
  | cons q qs ih =>
    rw [charge,charge]
    refine congrArg₂ (· + ·) ?_ ?_
    · simp only [paid,blend,h]
    · exact congrArg (collapse q.p q.c q.e m) (funext fun a =>
        ih a (s+q.e) (t+q.e) (by omega))

theorem charge_cap (qs : List Digit) (m s : ℕ) (f : ℕ → ℝ) :
    charge qs m s f = charge qs m (min 2 s) f :=
  charge_slot_eq qs m s _ f (by omega)

def resCharge (qs : List Digit) (m s : ℕ) (f : ℕ → ℝ) : ℝ :=
  if heavy qs s then charge qs m s f else 0

lemma resCharge_cap (qs : List Digit) (m s : ℕ) (f : ℕ → ℝ) :
    resCharge qs m s f = resCharge qs m (min 2 s) f := by
  unfold resCharge
  rw [heavy_cap qs s,charge_cap qs m s f]

lemma resCharge_dormant {qs : List Digit} (hd : dormant qs) (m s : ℕ) (f : ℕ → ℝ) :
    resCharge qs m s f = 0 := by
  simp [resCharge,charge_dormant hd]

theorem resCharge_cons (q : Digit) (qs : List Digit) (m s : ℕ) (f : ℕ → ℝ) :
    resCharge (q::qs) m s f =
    (if 2 ≤ s then paid q qs m s f else 0) +
      collapse q.p q.c q.e m (fun a => resCharge qs a (min 2 (s+min 2 q.e)) f) := by
  rw [show min 2 (s+min 2 q.e) = min 2 (s+q.e) by omega]
  simp only [← resCharge_cap qs _ (s+q.e)]
  by_cases hd : dormant qs
  · simp only [resCharge_dormant hd,collapse,mul_zero,sum_const_zero,add_zero]
    by_cases he : q.e = 0
    · have hd' := (dormant_cons q qs).mpr ⟨he,hd⟩
      simp [resCharge_dormant hd',paid,he]
    · simp [resCharge,heavy_cons,hd,he,charge,collapse,charge_dormant hd]
  · have hn : ¬(0 < q.e ∧ ¬ ∃ r ∈ qs, 0 < r.e) := fun h => hd h.2
    have hp : paid q qs m s f = 0 := if_neg hn
    by_cases hh : heavy qs (s+q.e) <;>
      simp [resCharge,heavy_cons,hd,hh,charge,hp,collapse]

end
end OddCoverSlots
#print axioms OddCoverSlots.heavy_cons
#print axioms OddCoverSlots.heavy_cap
#print axioms OddCoverSlots.charge_cap
#print axioms OddCoverSlots.resCharge_cons
