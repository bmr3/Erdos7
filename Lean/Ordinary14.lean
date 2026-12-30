import Scalar14
import Ordinary0Reserve13
import Ordinary1Reserve13
import Ordinary2Reserve13
import Ordinary3Reserve13
import Ordinary4Reserve13

namespace OddCoverReserve
open OddCoverWords
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

def ordinary := Ordinary0Reserve13.entries ++ Ordinary1Reserve13.entries ++
  Ordinary2Reserve13.entries ++ Ordinary3Reserve13.entries ++ Ordinary4Reserve13.entries
def rowsOrd := Ordinary0Rows12.data ++ Ordinary1Rows12.data ++
  Ordinary2Rows12.data ++ Ordinary3Rows12.data ++ Ordinary4Rows12.data

theorem ordinary_ok : batch ordinary rowsOrd = true :=
  batch_append (batch_append (batch_append (batch_append Ordinary0Reserve13.correct
    Ordinary1Reserve13.correct) Ordinary2Reserve13.correct) Ordinary3Reserve13.correct)
    Ordinary4Reserve13.correct
theorem ordinary_size : ordinary.length = 1900 := by decide +kernel
theorem row_ok : rowsOrd.all (check 140) = true := by
  simp only [rowsOrd,List.all_append, Ordinary0Rows12.valid, Ordinary1Rows12.valid,
    Ordinary2Rows12.valid, Ordinary3Rows12.valid, Ordinary4Rows12.valid, Bool.and_self]

attribute [local irreducible] ordinary rowsOrd
theorem ordinary_assignment (i : Fin 1900) :
    ∃ e z, ordinary[i.val]? = some e ∧ rowsOrd[i.val]? = some z ∧ z ∈ rowsOrd ∧
    e.shape < 6 ∧ e.xi7 < 280 ∧ e.first < 140 ∧ e.h=17 ∧ e.l=17 ∧ e.extra=280 ∧
    Valid e z ∧ ∀ v : Fin 140,
      120000 * bill (readAt v.val z) < 1000000000 * funds (readAt v.val z) := by
  have hp : i.val < ordinary.length := by rw [ordinary_size]; exact i.isLt
  let e := ordinary[i.val]'hp
  have ha : ordinary[i.val]? = some e := List.getElem?_eq_getElem hp
  obtain ⟨z,hz,hm,hh,hl,hx,hc,hj,hv,hw,he⟩ := batch_sound ordinary_ok _ _ ha
  exact ⟨e,z,ha,hz,hm,hc,hj,hv,hh,hl,hx, unpack hc hh hl hw he,
    fun v => checked (List.all_eq_true.mp row_ok _ hm) v.isLt⟩

end OddCoverReserve
#print axioms OddCoverReserve.ordinary_assignment
