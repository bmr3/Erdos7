import RowClose21
import FinalSum21

namespace OddCoverBatch21
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverGroups OddCoverSlots
  OddCoverCoarse OddCoverInteger OddCoverSummary OddCoverPacked OddCoverBits20
  OddCoverRows18 OddCoverRows19 OddCoverAxes
open scoped Classical
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
open OddCoverFree21

/-! An obstruction to dropping the selection hypothesis from Separate.
For one fixed branch, lower-bound the v = 0 maxima by explicit placements.
Use the certified sums for all v > 0. -/
namespace Example21
def r := profile20 9
def w : ℕ := 0x36c99212db25b6436c9
def p : Places := (1,3,1)
def F := frame16 (2559/560)
def place (u : ℕ) : Places := if u < 4 then (3,1,4) else (1,2,2)
def extra (u : ℕ) : Grid := if u < 4 then (3,1) else (1,0)
def atDepth (u : ℕ) : Places := if u = 0 then p else (0,p.2)

theorem included : (2559,w) ∈ plans19 r := by
  apply List.mem_of_getElem? (i:=42)
  decide +kernel

theorem selected : (r,2559,p) ∈ selected20 := by
  rw [selected20,List.mem_toFinset,List.mem_flatMap]
  let c := choices20[9]'(by decide +kernel)
  exact ⟨c,List.getElem_mem _,List.mem_of_getElem? (i:=144) (by decide +kernel)⟩

theorem allowance : OddCoverSum21.budget r 2559 p ≤ 1094251379 := by
  apply le_trans (Finset.inf'_le _ (mem_univ p))
  simp only [ite_self]
  decide +kernel

def unitBill (u : ℕ) (z : Grid) (n : ℕ) :=
  factor F (atDepth u) u 0 z * slot (price (mass 2559 z.1 z.2) n) (tag r)

def X (u : ℕ) := base F 1 u 0 (place u)
def D (u : ℕ) := (u+1)*(0+1)
def lower (u : ℕ) :=
  let z := extra u
  up ((grid.map fun j => unitBill u j (X u j)).sum +
    (unitBill u z (X u z + D u) - unitBill u z (X u z))) (denX u * denY 0)

lemma unit_eq (u : ℕ) (z : Grid) (n : ℕ) (hn : n ≤ 140) :
    let P := weighted (leadingSite F (atDepth u)) 0 (vertexCode (atDepth u)) (terms 2559 r) u 0
    unitBill u z n = cell F P z n := by
  rw [unitBill,price_eq r _ (mass_cases _ _ _).1 n hn]
  exact (congrFun (scaled_eq 2559 r (atDepth u) u 0 z.1 z.2) n).symm

theorem lower_ok (u : ℕ) (hu : u < 12) :
    lower u ≤ reachLayer r 2559 w 1 u 0 (atDepth u) := by
  let P := weighted (leadingSite F (atDepth u)) 0 (vertexCode (atDepth u)) (terms 2559 r) u 0
  have h (z : Grid) : X u z ≤ 16 := by unfold X base; split_ifs <;> omega
  have h1 : (grid.map fun j => unitBill u j (X u j)).sum = value F P (X u) := by
    rw [← List.sum_toFinset _ grid_ok.1,grid_ok.2.1,total_grid]
    apply sum_congr rfl
    intro j _
    rw [unit_eq u j _ ((h j).trans (by decide))]
    rfl
  let z := extra u
  have h2 : unitBill u z (X u z+D u) - unitBill u z (X u z) ≤ gain F P (X u) (D u) := by
    have hz := h z
    rw [unit_eq u z _ (by unfold D; omega),unit_eq u z _ (by omega)]
    refine le_trans (le_of_eq ?_) (bonus_le F P (X u) (D u) z)
    unfold cell bonus onGrid jump
    split <;> simp [P]
  rw [← layer_eq included _ _ _ _ hu (by decide)]
  have hh : (grid.map fun j => unitBill u j (X u j)).sum +
      (unitBill u z (X u z+D u) - unitBill u z (X u z)) ≤
      univ.sup (candidate F P 1 u 0) :=
    (Nat.add_le_add h1.le h2).trans (le_sup (f:=candidate F P 1 u 0) (mem_univ (place u)))
  exact Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right hh _) _)

theorem paid : lower 0 + sumN (fun i => lower (1+i)) 11 = 648101362 := by decide +kernel

theorem obstruction :
    OddCoverSum21.budget r 2559 p + 67538716 ≤
      (cut 1 11 8 (reachLayer r 2559 w 1)).eval p := by
  let T := reachLayer r 2559 w 1
  have hc : lower 0 ≤ (cut 1 11 8 T).corners p := by
    change lower 0 ≤ 0 + T 0 0 p
    rw [zero_add]
    exact lower_ok 0 (by decide)
  have hv : sumN (fun i => lower (1+i)) 11 ≤ (cut 1 11 8 T).cols p.2 := by
    simp only [cut,sumN_eq]
    apply sum_le_sum
    intro i hi
    have h := lower_ok (1+i) (by have := mem_range.mp hi; omega)
    rw [atDepth,if_neg (by omega)] at h
    exact h
  have hr : (cut 1 11 8 T).rows p.1 = 294405678 := by
    unfold T
    rw [rows_exact included]
    decide +kernel
  have ht : (cut 1 11 8 T).tail = 219283055 := by
    unfold T
    rw [tail_exact included]
    decide +kernel
  change _ ≤ (cut 1 11 8 T).eval p
  rw [Slices.eval,hr,ht]
  have he := paid
  have hm := allowance
  omega

theorem needs_common :
    (r,2559,p) ∈ selected20 ∧
    OddCoverSum21.budget r 2559 p + 67538716 ≤
      (cut 1 11 8 (keptLayer20 retain20 r 2559 w 1)).eval p := by
  exact ⟨selected,by rw [cut_eq included]; exact obstruction⟩

end Example21
end
end OddCoverBatch21
#print axioms OddCoverBatch21.Example21.needs_common
