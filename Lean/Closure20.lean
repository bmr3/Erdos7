import Reduced20
import DirectCount20
import Routes20
import Join20

/-! Two remaining systems of inequalities. The first can use independent
layer maxima outside the selected triples. The second compares the shared
direct bills with minimum budgets and retains the secondary columns. -/
namespace OddCoverClosure20
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverGroups OddCoverSlots
  OddCoverCoarse OddCoverInteger OddCoverSummary OddCoverSecondary OddCoverPacked
  OddCoverVectors OddCoverDirect20 OddCoverBits20 OddCoverMargin
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 18000
attribute [local irreducible] groups17 selected20 looseWord20

theorem initial_iff20 : Initial20 retain20 ↔ Costs20 proposed20 := initial_costs20 good20

theorem primary20 (h : Costs20 proposed20) (k : Later20) : Primary15 :=
  primary_of_later20 (coarse_of_flexible rates17 (flexible_of_costs20 h)) (later_iff.mp k)

theorem direct20 (h : Costs20 proposed20) (k : Later20) : Direct14 :=
  direct_of_primary (primary20 h k)

theorem goal20 (h : Costs20 proposed20) (k : Later20) : Goal13 :=
  goal_of_direct (direct20 h k)

theorem layouts20 (h : Costs20 proposed20) (k : Later20) : CoversLayouts OddCoverAudit.rows :=
  layouts_of_certificate (certificate_of_primary (primary20 h k))

theorem rank_ten20 (h : Costs20 proposed20) (k : Later20)
    {L : ℕ} {a : Fin L → ℤ} {m : Fin L → ℕ} (c : OddCoverBridge.Cover a m) :
    10 ≤ (univ.lcm m).primeFactors.card :=
  rank_ten_of_primary (primary20 h k) c

end
end OddCoverClosure20
#print axioms OddCoverClosure20.initial_iff20
#print axioms OddCoverClosure20.layouts20
#print axioms OddCoverClosure20.rank_ten20
#check OddCoverClosure20.rank_ten20
