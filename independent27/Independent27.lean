import IndexCheck27
namespace Exact27
open OddCoverReplay24 OddCoverReplay25 OddCoverShape OddCoverGroups OddCoverInteger
open OddCoverRows18 OddCoverSymmetry25 OddCoverCols20 CommonCorner26
set_option maxRecDepth 60000
set_option maxHeartbeats 7000000
set_option Elab.async false

attribute [local irreducible] IndependentData batches book
theorem paid : Splits IndependentData := by
  intro xs hx e he j hj _ b hb
  by_cases hg : e.g = 0
  · exact LocalBridge26.split_zero hx he hg hj hb
  have hm := List.all_eq_true.mp (List.all_eq_true.mp covered xs hx) e he
  have hmem : e.g ∈ batches.flatten.map Prod.fst := by
    simpa [indices,hg] using hm
  obtain ⟨z,hz,hg'⟩ := List.mem_map.mp hmem
  obtain ⟨ps,hps,hz⟩ := List.mem_flatten.mp hz
  have hc := List.all_eq_true.mp (List.all_eq_true.mp allChecks ps hps) z hz
  have hl := List.all_eq_true.mp (List.all_eq_true.mp allReads ps hps) z hz
  simp only [packedLink,List.all_eq_true] at hl
  specialize hl xs hx e he
  rw [if_pos (beq_iff_eq.mpr hg'.symm)] at hl
  have hl := List.all_eq_true.mp hl b (List.mem_finRange b)
  simp [hb] at hl
  rw [hg'] at hc
  exact link_sound hc hl hj

theorem axes : LocalBridge26.OpenAxes := LocalBridge26.iff_split.mpr paid
end Exact27
#print axioms Exact27.size_distinct
#print axioms Exact27.paid
#print axioms Exact27.axes
