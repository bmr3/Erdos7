import SourceRates26
import LocalMax25
import TailLedger26
namespace OddCoverTail26
open OddCoverReserve OddCoverShape OddCoverGroups OddCoverSymmetry25
noncomputable section
set_option maxHeartbeats 20000000
set_option maxRecDepth 32000
set_option Elab.async false

def agrees (s : ℕ) (z : Grid) :=
  decide (index s z < size s) &&
    (cell s (index s z) == (z.1.val,z.2.val,((frame16 s).block z).val))

theorem lookups : ∀ s : Fin 6,
    (Local25.cells25 (560*s.val)).all (agrees s.val) = true := by decide +kernel

theorem lookup {s : ℕ} (hs : s < 6) {z : Grid} (hz : z ∈ (frame16 s).active) :
    index s z < size s ∧
    cell s (index s z) = (z.1.val,z.2.val,((frame16 s).block z).val) := by
  have hz' : z ∈ Local25.cells25 (560*s) := by
    apply List.mem_toFinset.mp
    rw [Local25.cells_set,show 560*s/560 = s by omega]
    exact hz
  have h : agrees s z = true := List.all_eq_true.mp (lookups ⟨s,hs⟩) _ hz'
  simpa only [agrees,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] using h

theorem lookup_injective {s : ℕ} (hs : s < 6) {z w : Grid}
    (hz : z ∈ (frame16 s).active) (hw : w ∈ (frame16 s).active)
    (h : index s z = index s w) : z = w := by
  have he := (lookup hs hz).2
  rw [h,(lookup hs hw).2] at he
  simp only [Prod.mk.injEq] at he
  exact Prod.ext (Fin.ext he.1.symm) (Fin.ext he.2.1.symm)

theorem index_hits : ∀ s : Fin 6,
    (List.range (size s.val)).all (fun i =>
      (Local25.cells25 (560*s.val)).any (fun z => index s.val z == i)) = true :=
  by decide +kernel

theorem lookup_surjective {s : ℕ} (hs : s < 6) {i : ℕ} (hi : i < size s) :
    ∃ z ∈ (frame16 s).active, index s z = i := by
  have h := List.all_eq_true.mp (index_hits ⟨s,hs⟩) i (List.mem_range.mpr hi)
  obtain ⟨z,hz,hh⟩ := List.any_eq_true.mp h
  have ht : z ∈ (Local25.cells25 (560*s)).toFinset := List.mem_toFinset.mpr hz
  rw [Local25.cells_set,show 560*s/560 = s by omega] at ht
  exact ⟨z,ht,eq_of_beq hh⟩

theorem entry_limits : (intermediate ++ ordinary ++ terminal).all
    (fun e => decide (e.shape < 6 ∧ e.first < 140)) = true := by decide +kernel

end
end OddCoverTail26
#print axioms OddCoverTail26.lookup
#print axioms OddCoverTail26.lookup_injective
#print axioms OddCoverTail26.lookup_surjective
#print axioms OddCoverTail26.entry_limits
