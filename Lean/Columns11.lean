import Rank11

namespace OddCoverFinal
open OddCoverForced OddCoverBridge Finset

/-- The entries hold the four primary indices for 49,11,13,17. -/
abbrev Entry := Fin 4 → ℕ
def replaceColumn (x : Entry) (k : Fin 4) (c : ℕ) : Entry :=
  fun i => if i = k then replaceDigit (x k) 7 4 c else x i

/-- The geometric certificate bounds every completion of an absent mark. -/
def ColumnCompletion (R : Set Entry) (k : Fin 4) (m : ℕ) : Prop :=
  ∀ {L : ℕ} {a : Fin L → ℤ} {q : Fin L → ℕ}, Cover a q →
    (univ.lcm q).primeFactors.card ≤ 9 → (∀ j, q j ≠ m) →
    ∃ x ∈ R, ∀ c < 4, replaceColumn x k c ∈ R

def MissingColumn (R : Set Entry) (k : Fin 4) : Prop :=
  ∀ x ∈ R, ∃ c < 4, replaceColumn x k c ∉ R

theorem column_forces {R : Set Entry} {k : Fin 4} {m : ℕ}
    (h : ColumnCompletion R k m) (g : MissingColumn R k) : Forced m := by
  intro L a q hc hr
  by_contra! hm
  obtain ⟨x,hx,hfull⟩ := h hc hr hm
  obtain ⟨b,hb,hne⟩ := g x hx
  exact hne (hfull b hb)

def required := [3,5,7,9,11,13,15,17,21,25,27,33,35,39,45,49,55,63,65,75,85,99,105,117,165,195,245]

theorem twenty_seven (a : Forced 27) (b : Forced 45) (c : Forced 75)
    (f : Forced 63) (g : Forced 105)
    (h₁ : Completion 99 A 28 5) (h₂ : Completion 165 A 1 7) (h₃ : Completion 195 B 1 7)
    (h₄ : Completion 117 B 28 5) (R : Set Entry)
    (h₅ : ColumnCompletion R 0 245) (h₆ : ColumnCompletion R 3 85)
    (n₀ : MissingColumn R 0) (n₃ : MissingColumn R 3) :
    ∀ x ∈ required, Forced x := by
  have h : required.all (fun x => decide
      (x ∈ 117 :: mods ∨ (1 < x ∧ (x ∣ 245 ∨ x ∣ 85)))) = true := by decide +kernel
  intro x hx L u m hc hr
  rcases of_decide_eq_true (List.all_eq_true.mp h x hx) with hx'|⟨hlt,hd|hd⟩
  · exact twenty_three a b c f g h₁ h₂ h₃ h₄ x hx' hc hr
  · apply OddCoverForced.divisor _ hlt hd hc hr
    intro l t p cp rp
    exact column_forces h₅ n₀ cp rp
  · apply OddCoverForced.divisor _ hlt hd hc hr
    intro l t p cp rp
    exact column_forces h₆ n₃ cp rp

end OddCoverFinal
#print axioms OddCoverFinal.twenty_seven
