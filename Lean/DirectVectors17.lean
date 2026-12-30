import OrdinaryFunds17
import SummaryTests16

/-! All keys, reserve minima and ceilings are compared in list order. -/
namespace OddCoverVectors
open OddCoverSummary
set_option maxHeartbeats 7000000
set_option maxRecDepth 30000

def rowField (x : Nat) : Field := ⟨code x,fund x,OddCoverSummary.ceiling x⟩

theorem matchMiddle : vectorMiddle.map Entry.info = middleRows.map rowField := by
  decide +kernel

theorem matchMain : vectorMain.map Entry.info = ordinaryRows.map rowField := by
  decide +kernel

theorem vector_counts :
    vectorMiddle.length = 209 ∧ vectorMain.length = 1900 ∧ vectorLeaf.length = 1502 := by
  decide +kernel

attribute [local irreducible] vectorMiddle vectorMain middleRows ordinaryRows

theorem direct_attained {vs : List Entry} {xs : List Nat} (ho : vs.all verify = true)
    (he : vs.map Entry.info = xs.map rowField) {x : Nat} (hx : x ∈ xs) :
    ∃ a ∈ vs, a.info = rowField x ∧ Attained a := by
  have h := List.mem_map_of_mem (f := rowField) hx
  rw [← he] at h
  obtain ⟨a,ha,hf⟩ := List.mem_map.mp h
  exact ⟨a,ha,hf,attained (List.all_eq_true.mp ho _ ha)⟩

theorem middle_attained {x : Nat} (hx : x ∈ middleRows) :
    ∃ a ∈ vectorMiddle, a.info = rowField x ∧ Attained a :=
  direct_attained vectorMiddle_ok matchMiddle hx

theorem ordinary_attained {x : Nat} (hx : x ∈ ordinaryRows) :
    ∃ a ∈ vectorMain, a.info = rowField x ∧ Attained a :=
  direct_attained vectorMain_ok matchMain hx

end OddCoverVectors
#print axioms OddCoverVectors.middle_attained
#print axioms OddCoverVectors.ordinary_attained
