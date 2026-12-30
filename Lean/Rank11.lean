import Forced11
import Last11
import Integral11

namespace OddCoverFinal
open Finset OddCoverBridge OddCoverForced

/-- This theorem records the external support and height inputs explicitly. -/
theorem minimal_and_divisor (e31 : ¬ Grid (model 23 31))
    (e3 : HeightExclusion 0 5) (e5 : HeightExclusion 1 3)
    (e7 : HeightExclusion 2 2) (e11 : HeightExclusion 3 2) (e13 : HeightExclusion 4 2)
    {L : ℕ} {a : Fin L → ℤ} {m : Fin L → ℕ} (c : Cover a m)
    (hr : (univ.lcm m).primeFactors.card ≤ 9) :
    Set.range minimal = ↑(univ.lcm m).primeFactors ∧
    6557114959770375 ∣ univ.lcm m ∧ 6557114959770375 ≤ univ.lcm m := by
  obtain ⟨he,_⟩ := one_profile e31 c hr
  obtain ⟨t,ht,hQ,hd,hle⟩ := two_profiles_and_divisor (exclude37 e31)
    (excludePair e31) e3 e5 e7 e11 e13 c hr
  refine ⟨he, ?_, hle⟩
  rcases ht with rfl|rfl
  · exact hd
  · have hh : 31 ∈ Set.range minimal := by rw [he,← hQ]; exact ⟨8,rfl⟩
    obtain ⟨i,hi⟩ := hh
    exact ((by decide +kernel : ∀ j, minimal j ≠ 31) i hi).elim

def mods : List ℕ := [3,5,7,9,11,13,15,21,25,27,33,35,39,45,55,63,65,75,99,105,165,195]

/-- The hypotheses refer to the exceptional shape, the 7 placement and
the two finite tests of admissible 11 and 13 placements. -/
theorem twenty_two (a : Forced 27) (b : Forced 45) (c : Forced 75)
    (f : Forced 63) (g : Forced 105)
    (h₁ : Completion 99 A 28 5) (h₂ : Completion 165 A 1 7) (h₃ : Completion 195 B 1 7) :
    ∀ x ∈ mods, Forced x := by
  obtain ⟨_,_,_,_,_,_,p,q,r⟩ := additional h₁ h₂ h₃
  have chk : mods.all (fun x => decide (1 < x ∧
      (x ∣ 27 ∨ x ∣ 45 ∨ x ∣ 75 ∨ x ∣ 63 ∨ x ∣ 105 ∨ x ∣ 99 ∨ x ∣ 165 ∨ x ∣ 195))) = true :=
    by decide +kernel
  intro x hx L u m hc hr
  have h := of_decide_eq_true (List.all_eq_true.mp chk x hx)
  rcases h with ⟨hlt,h|h|h|h|h|h|h|h⟩
  · exact OddCoverForced.divisor a hlt h hc hr
  · exact OddCoverForced.divisor b hlt h hc hr
  · exact OddCoverForced.divisor c hlt h hc hr
  · exact OddCoverForced.divisor f hlt h hc hr
  · exact OddCoverForced.divisor g hlt h hc hr
  · exact OddCoverForced.divisor p hlt h hc hr
  · exact OddCoverForced.divisor q hlt h hc hr
  · exact OddCoverForced.divisor r hlt h hc hr
theorem twenty_three (a : Forced 27) (b : Forced 45) (c : Forced 75)
    (f : Forced 63) (g : Forced 105)
    (h₁ : Completion 99 A 28 5) (h₂ : Completion 165 A 1 7) (h₃ : Completion 195 B 1 7)
    (h₄ : Completion 117 B 28 5) :
    ∀ x ∈ (117 :: mods), Forced x := by
  intro x hx L u m hc hr
  rcases List.mem_cons.mp hx with rfl|hm
  · exact row13 h₄ hc hr
  · exact twenty_two a b c f g h₁ h₂ h₃ x hm hc hr
end OddCoverFinal
#print axioms OddCoverFinal.minimal_and_divisor
#print axioms OddCoverFinal.twenty_two
#print axioms OddCoverBridge.rank_ten_iff
#print axioms OddCoverLive.residual_of_cover
#print axioms OddCoverIntegral.rank_from_certificates

#print axioms OddCoverFinal.twenty_three
