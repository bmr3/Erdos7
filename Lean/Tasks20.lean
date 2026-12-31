import Charges20
import Low20
import Closure20

/-! Sufficient tests that explicitly separate the selected common marks,
the layer maxima, the fixed low tariff and the final additions. -/
namespace OddCoverClosure20
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverGroups OddCoverSlots
  OddCoverCoarse OddCoverInteger OddCoverSummary OddCoverSecondary OddCoverPacked
  OddCoverVectors OddCoverDirect20 OddCoverBits20 OddCoverRows18 OddCoverRows19 OddCoverAxes
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 18000
attribute [local irreducible] groups17 maps18 selected20 looseWord20

abbrev Budget := Profile15 → ℕ → Places → ℕ

def Common (B : Budget) : Prop :=
  ∀ z ∈ OddCoverBits20.jobs,
    (cache19 z.1.1 z.1.2.1 z.2).eval z.1.2.2 ≤ B z.1.1 z.1.2.1 z.1.2.2

def Separate (B : Budget) : Prop :=
  ∀ r, ∀ z ∈ plans19 r, ∀ x ∈ leaders19 z.1, ∀ y ∈ OddCoverCols20.ys z.1,
    (r,z.1,(x,y)) ∉ selected20 → ∀ b : Fin 2,
    (cut 1 11 8 (keptLayer20 retain20 r z.1 z.2 b)).eval (x,y) ≤ B r z.1 (x,y)

def SumTest (L H : ℕ → Places → ℕ) (B : Budget) : Prop :=
  ∀ g ∈ groups17, ∀ p : Places, L g p + H g p +
    (∑ r, OddCoverCols20.restore B r (address18 g r) p) +
    tailBill (frame16 (g/560)).active.card 12 9 1377820778 ≤ looseCost20 g p

structure Tasks (H : ℕ → Places → ℕ) (L : ℕ → Places → ℕ) (B : Budget) : Prop where
  low : OddCoverLow20.Reduced L
  common : Common B
  separate : Separate B
  total : SumTest L H B

theorem from_tasks {H L : ℕ → Places → ℕ} {B : Budget}
    (high : ∀ g ∈ groups17, ∀ p, rawPeak (frame16 (g/560)) 12 9 (firstPrice true mainW) p ≤ H g p)
    (h : Tasks H L B) : Costs20 proposed20 := by
  apply initial_iff20.mp
  refine ⟨B,?_,?_⟩
  · rintro r ⟨g,w⟩ hw x hx y hy
    unfold reducedPeak20
    split
    · next hs => exact Finset.sup_le fun q hq => h.common ⟨(r,g,(x,y)),q⟩ (job_mem hs hw hq)
    · next hn => exact Finset.sup_le fun b _ => h.separate r (g,w) hw x hx y hy hn b
  · intro g hg p
    exact le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (OddCoverLow20.sound h.low g hg p) (high g hg p)) le_rfl) le_rfl) (h.total g hg p)

theorem exact_rank20 (h : OddCoverCols20.Tables retain20) (k : Later20)
    {L : ℕ} {a : Fin L → ℤ} {m : Fin L → ℕ} (c : OddCoverBridge.Cover a m) :
    10 ≤ (univ.lcm m).primeFactors.card :=
  rank_ten_of_checks17 (checks_of_later18 (exact20.mpr h) (later_iff.mp k)) c

end
end OddCoverClosure20
#print axioms OddCoverClosure20.from_tasks
#print axioms OddCoverClosure20.exact_rank20
