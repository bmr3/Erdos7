import PartOrigins25
import WindowChecked25

namespace Local25
open OddCoverReplay25 OddCoverReplay24 OddCoverSymmetry25 OddCoverShape OddCoverGroups
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 40000
set_option Elab.async false
attribute [local irreducible] OddCoverBatch21.price entriesSplit24x000

/-- In this orbit, SplitPieces needs just the positive-depth subtotal. -/
theorem only_positive (b : Fin 2) (i : Fin 39) (j : ℕ) (hj : j ∈ orbit) :
    let e := atPos i.val b.val
    let f := freeAt e.g (rate e.g (lane i) (decodeV16 j)) b
    rowSum f + insideSum f ≤ piece e.amounts j 12 →
    SplitPieces e j b := by
  have hi := (window b 0 (by decide) i).2.2.2.1
  intro e f h
  refine ⟨i,hi,?_,h⟩
  intro u hu
  have h0 := (independent_checked b i j hj).2 u hu
  rw [at_plane (i := i) hi, singleEdge_eq _ _ _ _ hu] at h0
  exact h0

end
end Local25
#print axioms Local25.only_positive
