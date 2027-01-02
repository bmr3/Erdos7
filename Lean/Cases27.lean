import InvoicesDefs27
import LeafMarks26

/-! Align the direct and secondary jobs, including hidden marks,
row arities and the exact indices of the two optional deletions. -/
namespace OddCoverIntegration27
open OddCoverShape OddCoverGroups OddCoverVectors OddCoverSecondary
open OddCoverBridge26 OddCoverTotals25
noncomputable section
set_option maxHeartbeats 90000000
set_option maxRecDepth 72000
set_option Elab.async false

def straight (a : OddCoverVectors.Entry) (e : OddCoverReserve.Entry) : Bool :=
  decide (a.info.key / 39200 < 6 ∧ e.shape = a.info.key / 39200 ∧
    e.xi7 = a.info.key / 140 % 280 ∧ e.first = a.info.key % 140 ∧
    e.h = 17 ∧ e.l = 17 ∧ e.extra = 280)

theorem allMid : vectorMiddle.all (fun a => straight a (midEntry a.info.key)) = true :=
  by decide +kernel

theorem allMain : (vectorMain.zip OddCoverReserve.ordinary).all
    (fun z => straight z.1 z.2) = true := by decide +kernel

theorem shape_id : ∀ k : Fin 6, (frame16 k.val).shape = k.val := by decide +kernel

def recordReady (r : Record) (e : OddCoverReserve.Entry) : Bool :=
  decide (e.shape = 2 ∧ e.first = 47 ∧ e.xi7 = r.j ∧ e.extra = r.i ∧ r.i ≤ 280 ∧
    e.h = (if 0 < r.stage then F16.idx (cut18 r.h).val else 17) ∧
    e.l = (if 1 < r.stage then F16.idx (cut18 r.l).val else 17) ∧
    e.h = r.h ∧ e.l = r.l)

theorem allLeaf : linked18.all (fun z => recordReady z.1 z.2.1) = true := by decide +kernel

theorem leafOrder : linked18.map (fun z => (terminalId z.2.1,z.1.arity)) =
    rowsLeaf.map (fun r => (leafGroup r,r.columns.length)) := by decide +kernel

theorem leafInput {r : Record} {e : OddCoverReserve.Entry} {w : ℕ}
    (h : (r,e,w) ∈ linked18) : e ∈ OddCoverTail26.terminal := by
  have obtainEntry {rs : List Record} {es : List OddCoverReserve.Entry} {ws : List ℕ}
      (hh : (r,e,w) ∈ rs.zip (es.zip ws)) : e ∈ es := by
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hh
    exact List.mem_of_getElem? (List.getElem?_zip_eq_some.mp (List.getElem?_zip_eq_some.mp hi).2).1
  rcases List.mem_append.mp h with a|b
  · exact List.mem_append.mpr (.inl (obtainEntry a))
  · exact List.mem_append.mpr (.inr (obtainEntry b))

end
end OddCoverIntegration27
#print axioms OddCoverIntegration27.leafOrder
#print axioms OddCoverIntegration27.allMain
