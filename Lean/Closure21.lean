import HighSum21
import TailClose21
import MiddleCornerProof21
import RowClose21

/-! Sufficient inequalities for the rank bound. In the initial stage
all prices, high costs, interior layers and final additions have already
been checked. Initial low still needs both edges. The separate marks
only need v = 0. The selected common marks still need full comparisons. -/
namespace OddCoverClosure21
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverGroups OddCoverSlots
  OddCoverCoarse OddCoverInteger OddCoverSummary OddCoverSecondary OddCoverPacked
  OddCoverVectors OddCoverDirect20 OddCoverBits20 OddCoverMargin OddCoverClosure20
  OddCoverCorners21
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
attribute [local irreducible] groups17 selected20 looseWord20 vectorMiddle pairedMain18

structure Initial21 : Prop where
  lowRows : ∀ g ∈ groups17, ∀ x, (pieces g).rows x ≤ rowCap g x
  lowCols : ∀ g ∈ groups17, ∀ y, (pieces g).cols y ≤ colCap g y
  common : Common OddCoverSum21.budget
  columns : OddCoverBatch21.Columns OddCoverSum21.budget

theorem initial_sound (h : Initial21) : Costs20 proposed20 :=
  from_tasks OddCoverSum21.initial_high (OddCoverSum21.tasks
    (OddCoverTails21.reduced_edges h.lowRows h.lowCols)
    h.common ((OddCoverBatch21.columns_iff _).mpr h.columns))

structure Later21 : Prop where
  middle : OddCoverPrefix21.Corner.Remaining21
  ordinary : ∀ a e w, (a,e,w) ∈ pairedMain18 → Reduced a e
  secondary : GroupedCaps18

theorem later_sound (h : Later21) : Later20 :=
  ⟨OddCoverPrefix21.middle_sound (OddCoverPrefix21.High.sufficient
    (OddCoverPrefix21.Corner.sufficient h.middle)),h.ordinary,h.secondary⟩

theorem layouts21 (h : Initial21) (k : Later21) : CoversLayouts OddCoverAudit.rows :=
  layouts20 (initial_sound h) (later_sound k)

theorem rank_ten21 (h : Initial21) (k : Later21)
    {L : ℕ} {a : Fin L → ℤ} {m : Fin L → ℕ} (c : OddCoverBridge.Cover a m) :
    10 ≤ (univ.lcm m).primeFactors.card :=
  rank_ten20 (initial_sound h) (later_sound k) c

end
end OddCoverClosure21
#print axioms OddCoverClosure21.initial_sound
#print axioms OddCoverClosure21.later_sound
#print axioms OddCoverClosure21.layouts21
#print axioms OddCoverClosure21.rank_ten21
#check OddCoverClosure21.rank_ten21
