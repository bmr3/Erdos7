import Rules16
/-! The exact central-only rule used before conditioning. The two
distinguished prices are single hinges and need no upper rounding. -/
namespace OddCoverInteger
open Finset OddCoverShape OddCoverSlots OddCoverSummary
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000

lemma first_center17 (b : Bool) (z : Grid) (n : ℕ) :
    firstPrice b mainW z n = firstRate b 1 * (n-2) := by
  rw [firstPrice_eq,sum_eq_single_of_mem (1 : Fin 3) (mem_univ _)]
  · simp only [mainW,if_true,show (1 : Fin 3).val+1 = 2 from rfl,up]
    omega
  · intro k _ hk
    simp [mainW,hk,up]

theorem center_high17 (W : Rule) (T : TableRates) (z : Grid) (n : ℕ) :
    (priceTable W mainW T).high z n = 36032716 * (n-2) := by
  exact first_center17 true z n

theorem center_low17 (W : Rule) (T : TableRates) (z : Grid) (n : ℕ) :
    (priceTable W mainW T).low z n = 216196296 * (n-2) := by
  exact first_center17 false z n

end
end OddCoverInteger
#print axioms OddCoverInteger.center_high17
#print axioms OddCoverInteger.center_low17
