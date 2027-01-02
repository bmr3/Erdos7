import Stage26

namespace Later27
open OddCoverShape OddCoverLater25 OddCoverTotals25 OddCoverPacked OddCoverBridge26
open OddCoverTail26 OddCoverTail26.OddCoverReserve
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 50000
set_option Elab.async false
attribute [local irreducible] site rowsLeaf hiddenCode terminal

def Gaps : Prop :=
  ∀ e ∈ terminal, ∀ r ∈ rowsLeaf, leafGroup r = terminalId e →
    ∀ k < r.columns.length, ∀ p, r.columns[k]? = some p →
      ∀ v < 140, hiddenCode e r.columns.length = false →
        charge r p v < high r v →
        rates 1120 (site e v).highT (secondCode e r.columns.length k) ≤ charge r p v

theorem gap_closed {e : Entry} {r : Certificate} {v : ℕ} {p : ℕ × Option ℕ}
    (h : Spatial 1120 e.xi7 e r v)
    (k : ℕ) (hf : ¬charge r p v < high r v) :
    rates 1120 (site e v).highT (secondCode e r.columns.length k) ≤ charge r p v := by
  refine le_trans ?_ (Nat.le_of_not_lt hf)
  refine le_trans ?_ h.2
  exact Finset.le_sup (f := OddCoverSymmetry25.bestBill 1120 (site e v).highT)
    (Finset.mem_univ (decodeQ16 (secondCode e r.columns.length k)))

def markedCols (r : Certificate) := if suppressed r then 0 else 140*r.columns.length
def gapCount (r : Certificate) := if suppressed r then 0 else
  (r.columns.map fun p =>
    (List.range 140).countP (fun v => decide (charge r p v < high r v))).sum

end
end Later27
#print axioms Later27.gap_closed
