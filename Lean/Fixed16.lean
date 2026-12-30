import Book16
import Round16
import Checks16

/-! Separate the fixed rational estimates from the geometric tests.
Repeated exponents at the last index have already been summed by lastMass.
Every residual profile has just one potentially nonzero coefficient. -/
namespace OddCoverInteger
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverGroups OddCoverSlots OddCoverCoarse
  OddCoverAnalytic OddCoverSummary
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000

def tagMask (v : Tail7) := ∑ j : Fin 7, if v j = 0 then 0 else (2:ℕ)^j.val

def bookEntry (r : Profile15) (a : Bool) (i : Fin 16) : ℕ × ℕ :=
  match r with
  | .inl v => lightBook (tagMask v.val) a i
  | .inr t => if t.1 = a ∧ i.val = t.2.val then residualBook t else (0,0)

def rates16 : TableRates := fun r k a i => rounded (bookEntry r a i) k a

structure BaseEstimates16 : Prop where
  light : ∀ (v : ↥lightTags) (a : Bool), (a = true ∨ v.val 0 = 0) → ∀ i : Fin 16,
    lastMass v.val * part v.val a (atom (i.val+1)) ≤ evalPair (lightBook (tagMask v.val) a i)
  residual : ∀ t : Residual, completedResidual t ≤ evalPair (residualBook t)

lemma evalPair_nn (p : ℕ × ℕ) : 0 ≤ evalPair p := by unfold evalPair;positivity

lemma BaseEstimates16.entry (h : BaseEstimates16) (r : Profile15) (a : Bool) (i : Fin 16) :
    baseAt r a i ≤ evalPair (bookEntry r a i) := by
  cases r with
  | inl v =>
    by_cases he : a = true ∨ v.val 0 = 0
    · exact h.light v a he i
    push Not at he
    simp only [baseAt,part,if_neg he.1,if_neg he.2,mul_zero]
    exact evalPair_nn _
  | inr t =>
    by_cases he : t.1 = a
    · by_cases hi : i.val = t.2.val
      · simpa only [baseAt,bookEntry,completedMass,he,hi,atom,if_true,mul_one,and_self]
          using h.residual t
      · simp only [baseAt,if_pos he,atom,Nat.add_right_cancel_iff,if_neg hi,mul_zero]
        exact evalPair_nn _
    · simp only [baseAt,if_neg he,mul_zero]
      exact evalPair_nn _

theorem BaseEstimates16.accuracy (h : BaseEstimates16) (r : Profile15) :
    Accuracy r (rates16 r) :=
  fun k a i => round_le _ k a (h.entry r a i)

theorem primary_of_rates (hb : BaseEstimates16) (hs : Checks16 rates16) : Primary15 :=
  primary_of_spatial (spatial_of_checks hb.accuracy hs)

theorem layouts_of_rates (hb : BaseEstimates16) (hs : Checks16 rates16) :
    CoversLayouts OddCoverAudit.rows :=
  layouts_of_spatial (spatial_of_checks hb.accuracy hs)

theorem rank_ten_of_rates (hb : BaseEstimates16) (hs : Checks16 rates16)
    {L : ℕ} {a : Fin L → ℤ} {m : Fin L → ℕ}
    (c : OddCoverBridge.Cover a m) : 10 ≤ (univ.lcm m).primeFactors.card :=
  rank_ten_of_checks hb.accuracy hs c

end
end OddCoverInteger
#print axioms OddCoverInteger.BaseEstimates16.accuracy
#print axioms OddCoverInteger.primary_of_rates
#print axioms OddCoverInteger.layouts_of_rates
#print axioms OddCoverInteger.rank_ten_of_rates
#check OddCoverInteger.rank_ten_of_rates
