import Bridge11
/-! Divisor closure of forced moduli, and exact no-line tests for the
two projected vocabularies. Membership in the vocabularies is external. -/
namespace OddCoverForced
open Finset OddCoverBridge

def Forced (x : ℕ) : Prop :=
  ∀ {L : ℕ} {a : Fin L → ℤ} {m : Fin L → ℕ}, Cover a m →
    (univ.lcm m).primeFactors.card ≤ 9 → ∃ k, m k = x

theorem divisor {x y : ℕ} (h : Forced x) (hy : 1 < y) (hd : y ∣ x) :
    Forced y := by
  intro L a m hc hr
  obtain ⟨k,hk⟩ := h hc hr
  by_contra! he
  let p : Fin L → ℕ := fun j => if j = k then y else m j
  have dv (j) : p j ∣ m j := by
    by_cases hj : j = k
    · simpa [p,hj,hk] using hd
    · simp [p,hj]
  have cov : Cover a p := by
    refine ⟨?_,?_,?_,?_⟩
    · intro z
      obtain ⟨j,hj⟩ := hc.1 z
      exact ⟨j, Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr (dv j)) hj⟩
    · intro j
      unfold p
      split
      · exact hy
      · exact hc.2.1 _
    · exact fun j => Odd.of_dvd_nat (hc.2.2.1 j) (dv j)
    · intro i j hij
      by_cases hi : i = k <;> by_cases hj : j = k
      · exact hi.trans hj.symm
      · exact (he j (by simpa [p,hi,hj] using hij.symm)).elim
      · exact (he i (by simpa [p,hi,hj] using hij)).elim
      · exact hc.2.2.2 (by simpa [p,hi,hj] using hij)
  have hQ : univ.lcm m ≠ 0 := lcm_ne_zero_iff.mpr
    (fun j _ => (Nat.zero_lt_of_lt (hc.2.1 j)).ne')
  have dq : univ.lcm p ∣ univ.lcm m :=
    lcm_dvd (fun j hj => (dv j).trans (dvd_lcm hj))
  obtain ⟨i,hi⟩ := h cov ((card_le_card (Nat.primeFactors_mono dq hQ)).trans hr)
  by_cases e : i = k
  · apply he k
    exact hk.trans (by simpa [p,e] using hi.symm)
  · have eq : i = k := hc.2.2.2 ((by simpa [p,e] using hi : m i = x).trans hk.symm)
    exact e eq

def A : List ℕ := [8,9,10,11,15,16,17,19,22,23,24,27,36,44,52,215,223,243,244,250,251,271,272,278,279]
def B : List ℕ := [8,9,10,11,15,16,17,19,22,23,24,27,36,43,44,45,47,50,52,55,195,215,216,222,223,236,237,242,243,244,249,250,251,264,265,270,271,272,277,278,279]

def replaceDigit (x d s b : ℕ) := x - x / d % s * d + b * d
def noLine (l : List ℕ) (d s : ℕ) : Bool :=
  l.all fun x => (List.range s).any fun b => !(l.contains (replaceDigit x d s b))

def Completion (m : ℕ) (l : List ℕ) (d s : ℕ) : Prop :=
  ∀ {L : ℕ} {a : Fin L → ℤ} {q : Fin L → ℕ}, Cover a q →
    (univ.lcm q).primeFactors.card ≤ 9 → (∀ k, q k ≠ m) →
    ∃ x ∈ l, ∀ b < s, replaceDigit x d s b ∈ l

theorem line_forces {m d s : ℕ} {l : List ℕ} (h : Completion m l d s)
    (hn : noLine l d s = true) : Forced m := by
  intro L a q hc hr
  by_contra! hm
  obtain ⟨x,hx,he⟩ := h hc hr hm
  obtain ⟨b,hb,hne⟩ := List.any_eq_true.mp (List.all_eq_true.mp hn x hx)
  have hy := he b (List.mem_range.mp hb)
  simp [hy] at hne

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
theorem tests : noLine A 140 2 = true ∧ noLine A 28 5 = true ∧
    noLine A 7 4 = true ∧ noLine A 1 7 = true ∧
    noLine B 7 4 = true ∧ noLine B 1 7 = true := by decide +kernel

theorem test_row : noLine B 28 5 = true := by decide +kernel

theorem row13 (h : Completion 117 B 28 5) : Forced 117 := by
  intro L t m hc hr
  exact line_forces h test_row hc hr

theorem additional (h₁ : Completion 99 A 28 5) (h₂ : Completion 165 A 1 7)
    (h₃ : Completion 195 B 1 7) :
    Forced 11 ∧ Forced 13 ∧ Forced 33 ∧ Forced 39 ∧ Forced 55 ∧ Forced 65 ∧
    Forced 99 ∧ Forced 165 ∧ Forced 195 := by
  have a : Forced 99 := by intro L t m hc hr; exact line_forces h₁ tests.2.1 hc hr
  have b : Forced 165 := by intro L t m hc hr; exact line_forces h₂ tests.2.2.2.1 hc hr
  have c : Forced 195 := by intro L t m hc hr; exact line_forces h₃ tests.2.2.2.2.2 hc hr
  exact ⟨divisor a (by decide) (by decide),divisor c (by decide) (by decide),
    divisor a (by decide) (by decide),divisor c (by decide) (by decide),
    divisor b (by decide) (by decide),divisor c (by decide) (by decide),a,b,c⟩
end OddCoverForced
#print axioms OddCoverForced.divisor
#print axioms OddCoverForced.tests
#print axioms OddCoverForced.additional

#print axioms OddCoverForced.row13
