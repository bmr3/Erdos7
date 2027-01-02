import Finish25
import PartOrigins25
import Budget25

namespace OddCoverReplay25
open OddCoverReplay24 OddCoverSymmetry25 OddCoverShape OddCoverGroups
noncomputable section
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
set_option Elab.async false

theorem initial_components (hp : LocalPieces IndependentData CommonData) : InitialBills :=
  initial25 (origins_from_pieces allIndependent allCommon hp)

theorem paid_normalized (hp : LocalPieces IndependentData CommonData)
    {t g : ℕ} (hr : required t g) {N : Places → Places} (hN : Normalizes g N)
    (p : Places) :
    common g (curve t) p ≤ budgetAt t g N (N p) ∧
    budgetAt t g N (N p) ≤ allowance t g (address p) :=
  restored (initial_components hp) hr hN p
end
end OddCoverReplay25
#print axioms OddCoverReplay25.initial_components
#print axioms OddCoverReplay25.paid_normalized
