import Branch13
import TerminalReserve13
import ProjectionReserve13

namespace OddCoverTerminal
open OddCoverWords OddCoverReserve
set_option maxHeartbeats 20000000
set_option maxRecDepth 8192

theorem all868 :
    scan (fun b => consistent TerminalReserve13.entries (decode b)) 868 = true := by
  decide +kernel

/-- Every pair of cell marks, and every position of the four labels of 49,
select a fixed row and fixed admissible weights, simultaneously for all 140
vertices. The integral cost estimate from the spatial charges remains external. -/
theorem assignment (h l : Fin 16) (i : Fin 280) :
    let a := observed h.val l.val i.val
    ∃ e z, TerminalReserve13.entries[a.slot]? = some e ∧
      TerminalRows12.data[a.slot]? = some z ∧ z ∈ TerminalRows12.data ∧
      e.shape = 2 ∧ e.xi7 = 207 ∧ e.first = 47 ∧ e.h = a.h ∧ e.l = a.l ∧
      e.extra = a.extra ∧ Valid e z ∧
      ∀ v : Fin 140, 120000 * bill (readAt v.val z) < 1000000000 * funds (readAt v.val z) := by
  try dsimp only
  obtain ⟨e,ha,hs,hj,hb,hh,hl,hx⟩ := pick all868 h l i
  obtain ⟨z,hz,hm,hv⟩ := verified TerminalReserve13.correct _ _ ha
  exact ⟨e,z,ha,hz,hm,hs,hj,hb,hh,hl,hx,hv,
    fun v => checked (List.all_eq_true.mp TerminalRows12.valid _ hm) v.isLt⟩

def projs (q : Bool) : List Nat :=
  if q then [11,207,209,235,237,263,265] else [207,235,167,263,151,223,251,279,27]

def prSlot (q : Bool) (i : Nat) : Nat :=
  (if q then 10 else 0) + (if (projs q).contains i then 1 + (projs q).idxOf i else 0)

def prTag (q : Bool) (i : Nat) := if (projs q).contains i then i else 280

def accurate (es : List Entry) (q : Bool) (i : Nat) : Bool :=
  match es[prSlot q i]? with
  | none => false
  | some e => e.shape == 2 && e.xi7 == (if q then 151 else 11) && e.first == 47 &&
              e.h == 17 && e.l == 17 && e.extra == prTag q i

theorem all560 (q : Bool) :
    scan (accurate ProjectionReserve13.entries q) 280 = true := by
  cases q <;> decide +kernel

theorem projection (q : Bool) (i : Fin 280) :
    ∃ e z, ProjectionReserve13.entries[prSlot q i.val]? = some e ∧
      ProjectionRows12.data[prSlot q i.val]? = some z ∧ z ∈ ProjectionRows12.data ∧
      e.shape = 2 ∧ e.xi7 = (if q then 151 else 11) ∧ e.first = 47 ∧ e.h = 17 ∧ e.l = 17 ∧
      e.extra = prTag q i.val ∧ Valid e z ∧
      ∀ v : Fin 140, 120000 * bill (readAt v.val z) < 1000000000 * funds (readAt v.val z) := by
  have h := scanned (all560 q) _ i.isLt
  unfold accurate at h
  split at h
  · contradiction
  · next e he =>
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨z,hz,hm,hv⟩ := verified ProjectionReserve13.correct _ _ he
    exact ⟨e,z,he,hz,hm,h.1.1.1.1.1,h.1.1.1.1.2,h.1.1.1.2,h.1.1.2,h.1.2,h.2,hv,
      fun v => checked (List.all_eq_true.mp ProjectionRows12.valid _ hm) v.isLt⟩

end OddCoverTerminal
#print axioms OddCoverTerminal.assignment
#print axioms OddCoverTerminal.projection
