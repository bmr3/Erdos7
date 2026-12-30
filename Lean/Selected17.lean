import Extrema17

/-! The extremizing secondary column really occurs in the cover.
At (207,3,14,235) the unrefined record fails. The admissible one
attains 999999610 after rounding. -/
namespace OddCoverVectors
open OddCoverSecondary
set_option maxHeartbeats 1600000
set_option maxRecDepth 13000

def compatible (r : Record) :=
  decide (r.j = 207 ∧ (r.h = 17 ∨ r.h = 3) ∧ (r.l = 17 ∨ r.l = 14) ∧
    (r.i = 280 ∨ r.i = 235) ∧ r.ok 235 = true)

theorem compatible_test : (projectionRows ++ terminalRows).all
    (fun r => !compatible r || decide (r.ratio 235 = 999999610)) = true := by
  decide +kernel

theorem critical_column {r : Record} {e : OddCoverReserve.Entry} {w : ℕ}
    (h : Chosen 207 3 14 235 r e w) : r.ratio 235 = 999999610 := by
  have hm : r ∈ projectionRows ++ terminalRows := by
    obtain ⟨_,hn⟩ := h.link
    exact List.mem_append.mpr (hn.imp (fun z => List.mem_of_getElem? z.1)
      (fun z => List.mem_of_getElem? z.1))
  have ht := List.all_eq_true.mp compatible_test r hm
  have hc : compatible r = true :=
    decide_eq_true_iff.mpr ⟨h.first,h.hor,h.ver,h.extra,h.checked⟩
  simpa only [hc,Bool.not_true,Bool.false_or,decide_eq_true_eq] using ht

theorem selected_max : IsLeast {u : ℕ | selectedUpper u} 999999610 := by
  refine ⟨selected_pass,?_⟩
  intro u hu
  obtain ⟨r,e,w,H⟩ := terminal_picked 3 14 235
  change Chosen 207 3 14 235 r e w at H
  obtain ⟨a,ha,he,hb,_⟩ := hu H
  have ht := (holds_iff (attained (List.all_eq_true.mp vectorLeaf_ok _ ha))).mp hb
  rw [he] at ht
  simpa only [leafField,ratio_position,critical_column H] using ht

end OddCoverVectors
#print axioms OddCoverVectors.selected_max
