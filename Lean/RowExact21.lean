import RowTests21
import RowMatch21
import RowReach21

namespace OddCoverBatch21
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverGroups OddCoverSlots
  OddCoverCoarse OddCoverInteger OddCoverSummary OddCoverPacked OddCoverBits20
  OddCoverRows18 OddCoverRows19 OddCoverAxes
open scoped Classical
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
open OddCoverFree21 OddCoverClosure20
attribute [local irreducible] price tag rowOffer result rowResult valid maps18 plain19 selected20
variable {r : Profile15} {g w : ℕ}

theorem row_layer_exact (hw : (g,w) ∈ plans19 r) (b : Fin 2) (x : Row)
    (v : ℕ) (hv : v < 8) :
    reachLayer r g w b 0 (v+1) (x,0,0) = slot (rowLevel (rowOpt g b) x.val v) (tag r) := by
  rw [row_reach hw x b v hv, ← (rowLevel_ok (rowOpt_slots g b).1 x.isLt hv (tag_lt r)).1]
  change up ((rowMarks g).toFinset.sup
    (candidate (frame16 (g/560)) (rowCharge r g x v) b 0 (v+1))) _ =
    up (4 * slot _ (lane r x.val v)) _
  rw [(rowOpt_slots g b).2 _ (lane_lt (by omega : x.val < 11) hv), dist_sup]
  exact congrArg (fun f : Places → ℕ => up ((rowMarks g).toFinset.sup f) (denX 0*denY (v+1)))
    (funext fun s => rowScore_actual r g x v hv b s)

lemma row_sum (hw : (g,w) ∈ plans19 r) (b : Fin 2) (x : Row) :
    (cut 1 11 8 (reachLayer r g w b)).rows x =
    slot (rowTotal (rowOpt g b) x.val) (tag r) := by
  rw [rowTotal_ok (rowOpt_slots g b).1 x.isLt (tag_lt r)]
  change 0 + (sumN (fun v => reachLayer r g w b 0 (v+1) (x,0,0)) 8) = _
  rw [zero_add,sumN_eq,sumN_eq]
  exact sum_congr rfl fun v hv => row_layer_exact hw b x v (mem_range.mp hv)

theorem rows_of_check (hw : (g,w) ∈ plans19 r) (ht : rowPair (g,w) = true)
    (b : Fin 2) (x : Row) :
    (cut 1 11 8 (reachLayer r g w b)).rows x = slot (rowResult g b.val x.val) (tag r) := by
  have h : rowTest g b = true := by
    rw [rowPair,Bool.and_eq_true] at ht
    fin_cases b
    · exact ht.1
    · exact ht.2
  have he : rowTotal (rowOpt g b) x.val = rowResult g b.val x.val :=
    eq_of_beq (List.all_eq_true.mp h x.val (List.mem_range.mpr x.isLt))
  rw [row_sum hw,he]

def lastColumn (r : Profile15) (g w : ℕ) (b : Fin 2) (p : Places) :=
  let S := cut 1 11 8 (reachLayer r g w b)
  S.corners p + slot (rowResult g b.val p.1.val) (tag r) +
    (S.cols p.2 + slot (result g b.val) (tag r))

def Columns (A : Budget) : Prop :=
  ∀ r, ∀ z ∈ plans19 r, ∀ x ∈ leaders19 z.1, ∀ y ∈ OddCoverCols20.ys z.1,
    (r,z.1,(x,y)) ∉ selected20 → ∀ b : Fin 2, lastColumn r z.1 z.2 b (x,y) ≤ A r z.1 (x,y)

end
end OddCoverBatch21
#print axioms OddCoverBatch21.row_layer_exact
#print axioms OddCoverBatch21.row_sum
