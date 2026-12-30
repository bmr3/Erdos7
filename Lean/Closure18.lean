import Later18
import Discount18
import SharpHigh18

/-! A sufficient condition for the rank bound, with the entire high
component of the initial branch already certified. The remaining
inequalities are stated as explicit hypotheses. -/
namespace OddCoverPacked
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverGroups OddCoverSlots
  OddCoverInteger OddCoverCoarse OddCoverSummary OddCoverAxes.Scan18
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000
attribute [local irreducible] groups17 costWord

def LowCost18 (g : ℕ) (p : Places) :=
  rawShort (frame16 (g/560)) 12 9 (firstPrice false mainW) (decodeQ16 (g/2%280)) p

def shape18 {g : ℕ} (hg : g ∈ groups17) : Fin 6 :=
  ⟨g/560,by unfold groups17 at hg; have h : g < 3360 := members_lt hg; omega⟩

/-- The low mark is fixed by the group. Continuations use the shared
table index. The central high price and the tail require no new bounds. -/
def Initial18 : Prop :=
  ∃ (L : ℕ → Places → ℕ) (B : Profile15 → ℕ → Places → ℕ),
    (∀ g ∈ groups17, ∀ p, LowCost18 g p ≤ L g p) ∧
    (∀ r, ∀ j ∈ keys18 r, ∀ p, continuation18 j r p ≤ B r j p) ∧
    ∀ g, ∀ hg : g ∈ groups17, ∀ p : Places,
      L g p + highCost (shape18 hg) p + (∑ r, B r (address18 g r) p) +
        tailBill (frame16 (g/560)).active.card 12 9 1377820778 ≤ ceilingCost g p

theorem initial18_sound (H : Initial18) : CostCaps17 rates16 := by
  obtain ⟨L,B,hl,hb,ht⟩ := H
  refine tables18_iff.mpr ⟨B,hb,?_⟩
  intro g hg p
  exact le_trans (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (hl g hg p) (high_certified (shape18 hg) p)) le_rfl) le_rfl) (ht g hg p)

end
end OddCoverPacked

namespace OddCoverVectors
open Finset OddCoverSummary OddCoverPacked OddCoverInteger OddCoverMixed
set_option maxHeartbeats 1800000

theorem checks18 (h : Initial18) (k : Later18) : Checks16 rates16 :=
  checks_of_later18 (initial18_sound h) k

theorem layouts18 (h : Initial18) (k : Later18) : CoversLayouts OddCoverAudit.rows :=
  layouts_of_checks17 (checks18 h k)

theorem rank_ten18 (h : Initial18) (k : Later18)
    {L : ℕ} {a : Fin L → ℤ} {m : Fin L → ℕ} (c : OddCoverBridge.Cover a m) :
    10 ≤ (univ.lcm m).primeFactors.card :=
  rank_ten_of_checks17 (checks18 h k) c

end OddCoverVectors
#print axioms OddCoverPacked.initial18_sound
#print axioms OddCoverVectors.layouts18
#print axioms OddCoverVectors.rank_ten18
#check OddCoverVectors.rank_ten18
