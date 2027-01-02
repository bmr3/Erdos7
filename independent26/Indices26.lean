import Joined26

/-! The three fiber comparisons characterize the original split obligation.
All price identifiers are checked independently of the inequalities. -/
namespace LocalBridge26
open OddCoverReplay24 OddCoverReplay25 OddCoverSymmetry25 OddCoverShape OddCoverCols20
open OddCoverInteger OddCoverGroups OddCoverBridge26 CommonCorner26 Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 90000000
set_option maxRecDepth 50000
set_option Elab.async false
attribute [local irreducible] IndependentData OddCoverBatch21.price OddCoverSum21.select

theorem indices : IndependentData.all (fun xs => xs.all fun e => decide (plane e.tag < 39)) = true :=
  by decide +kernel

end
end LocalBridge26
#print axioms LocalBridge26.indices
