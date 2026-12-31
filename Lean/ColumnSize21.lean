import FreeCount21

/-! Materializing the v = 0 tables alone. A positive row or interior
contribution already comes from RowResult21 or Result21. This deliberately
counts even the entries that would be consulted only by a common mark. -/
namespace OddCoverFree21
open Finset OddCoverShape OddCoverLive OddCoverGroups OddCoverSlots OddCoverPacked
  OddCoverInteger OddCoverRows18 OddCoverRows19 OddCoverAxes OddCoverBits20 OddCoverCols20
open scoped Classical
noncomputable section
set_option maxHeartbeats 18000000
set_option maxRecDepth 26000
set_option Elab.async false
attribute [local irreducible] reps18 maps18 groups17 valid chosen picked targets plain19

def zeroOnly : Rule21 := fun g pos y => if pos then ∅ else keepY g false y
def widthZero (g : ℕ) := widthY g (yMask g)
lemma zero_eq (g : ℕ) (h : valid g = true) : vertical zeroOnly g = widthZero g := by
  simp only [vertical,zeroOnly,widthZero,if_neg (by decide : ¬ (false = true)),if_true,card_empty,mul_zero,add_zero,
    number21 g false _ h]
  exact count_y g (yMask g) (ys g) (codes_eq g)

private theorem small_zero : (plain19.map (reduced widthZero)).sum = 11514 := by decide +kernel
private theorem large_zero : (maps18.map (reduced widthZero)).sum = 1598236 := by decide +kernel

theorem zero_count : tally21 zeroOnly = 43290540 := by
  rw [tally_eq zero_eq,small_zero,large_zero]

end
end OddCoverFree21
#print axioms OddCoverFree21.zero_count
