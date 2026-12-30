import Read17
import Unique14

/-! Cross-check all 1900 ordinary reserve vectors, including their keys,
against the scalar word tables used to validate the local weights. -/
namespace OddCoverVectors
open OddCoverReserve
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

def stamped (e : Entry) : Nat × Nat := (e.info.key, funds e.packed)

def stampWord (x : OddCoverReserve.Entry × Nat) := (tag x.1, loadFunds 140 x.2)

theorem ordinary_funds :
    vectorMain.map stamped = (ordinary.zip rowsOrd).map stampWord := by
  decide +kernel

theorem ordinary_read {a : Entry} (ha : a ∈ vectorMain) :
    ∃ e z, (e,z) ∈ ordinary.zip rowsOrd ∧ a.info.key = tag e ∧
      ∀ i : Fin 140, OddCoverPacked.slot (funds a.packed) i.val =
        OddCoverWords.funds (OddCoverWords.readAt i.val z) := by
  have h := List.mem_map_of_mem (f := stamped) ha
  rw [ordinary_funds] at h
  obtain ⟨⟨e,z⟩,mem,eq⟩ := List.mem_map.mp h
  simp only [stamped,stampWord,Prod.mk.injEq] at eq
  exact ⟨e,z,mem,eq.1.symm,fun i => by rw [← eq.2,readFunds i.isLt]⟩

end OddCoverVectors
#print axioms OddCoverVectors.ordinary_read
