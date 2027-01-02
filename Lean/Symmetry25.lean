import EnvelopeDefs23

/-! Transport by joint row, column and block permutations. -/
namespace OddCoverSymmetry25
open Finset OddCoverShape OddCoverGroups OddCoverAxes OddCoverInteger OddCoverRows18
open scoped Classical
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 1300000

structure Action (g : ℕ) where
  rows : Row ≃ Row
  cols : Col ≃ Col
  blocks : Block ≃ Block
  side : ∀ i, branch (rows i) = branch i
  active : ∀ i c, (rows i,cols c) ∈ (frame16 (g/560)).active ↔ (i,c) ∈ (frame16 (g/560)).active
  block : ∀ i c, (i,c) ∈ (frame16 (g/560)).active →
    (frame16 (g/560)).block (rows i,cols c) = blocks ((frame16 (g/560)).block (i,c))
  mass : ∀ i c, OddCoverRows18.mass g (rows i) (cols c) = OddCoverRows18.mass g i c

def Action.move {g : ℕ} (T : Action g) : Places ≃ Places :=
  T.rows.prodCongr (T.cols.prodCongr T.blocks)

def Action.grid {g : ℕ} (T : Action g) : Grid ≃ Grid :=
  T.rows.prodCongr T.cols

def Action.mark {g : ℕ} (T : Action g) : Quad ≃ Quad :=
  (Equiv.refl _).prodCongr T.move

end
end OddCoverSymmetry25
