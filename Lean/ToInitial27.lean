import ColumnsDefs27

/-! Use the original scaled price functions, the actual job set, the
historical cache and the retained independent layer. -/
namespace OddCoverIntegration27
open Finset OddCoverShape OddCoverGroups OddCoverSlots OddCoverCoarse OddCoverInteger
open OddCoverSummary OddCoverPacked OddCoverRows18 OddCoverClosure20 OddCoverClosure23
open OddCoverReplay25 OddCoverBridge26
open scoped Classical
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 50000
set_option Elab.async false
attribute [local irreducible] OddCoverBatch21.price selected20 OddCoverSum21.select frame16
  OddCoverBits20.retain20

def originalTable : Source := fun r g p =>
  let F := frame16 (g/560)
  weighted (leadingSite F p) 0 (vertexCode p) (tariff18 g F r)

theorem exact_jobs (hi : InitialBills) (hs : SplitOrigins) :
    Common OddCoverSum21.budget ∧ Separate OddCoverSum21.budget := by
  have h := initial_scaled hi hs originalTable (fun r g p => scaled_eq g r p)
  exact ⟨h.1,h.2⟩

/-- The sole historical transfer argument is RowClose21.columns_iff,
specialized to the FinalSum21 budget. -/
theorem to_initial23 (hi : InitialBills) (hs : SplitOrigins)
    (columns_iff : Separate OddCoverSum21.budget ↔
      OddCoverBatch21.Columns OddCoverSum21.budget) : Initial23 := by
  obtain ⟨hc,hd⟩ := exact_jobs hi hs
  exact ⟨hc, columns_iff.mp hd⟩

end
end OddCoverIntegration27
#print axioms OddCoverRows18.scaled_eq
#print axioms OddCoverIntegration27.exact_jobs
#print axioms OddCoverIntegration27.to_initial23
