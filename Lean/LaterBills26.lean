import LaterWeights26
import AllSources26

namespace OddCoverBridge26
open OddCoverShape OddCoverGroups OddCoverLater25 OddCoverTotals25 OddCoverPacked
open OddCoverTail26.OddCoverReserve
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 40000
set_option Elab.async false
attribute [local irreducible] rowsMain rowsMiddle rowsLeaf form lowMark
  OddCoverTail26.site OddCoverTail26.Spatial OddCoverTail26.Good

def DirectBills (es : List Entry) (rs : List Certificate) (ys : List OddCoverVectors.Entry) :=
  ∀ a ∈ ys, ∃ r ∈ rs, ∃ e ∈ es, OddCoverTail26.Good false e r ∧ r.key = a.info.key ∧
    ∀ v < 140, OddCoverTail26.Spatial (form false a) (lowMark false a) e r v →
      weightedCost (form false a) (expanded e v) (decodeQ16 (lowMark false a)) none ≤
        slot (OddCoverVectors.cost a.packed) v

theorem direct_bills {es : List Entry} {rs : List Certificate} {ys : List OddCoverVectors.Entry}
    (h : OddCoverTail26.Direct es rs ys) : DirectBills es rs ys := by
  intro a ha
  obtain ⟨r,hr,e,he,hg,hk,hh⟩ := h a ha
  refine ⟨r,hr,e,he,hg,hk,?_⟩
  intro v hv hs
  rw [invoice_none (expanded_fits e v _)]
  exact hh v hv hs

theorem middle_bills :
    DirectBills OddCoverTail26.intermediate rowsMiddle OddCoverVectors.vectorMiddle :=
  direct_bills OddCoverTail26.middle26

theorem main_bills :
    DirectBills OddCoverTail26.ordinary rowsMain OddCoverVectors.vectorMain :=
  direct_bills OddCoverTail26.main26

theorem secondary_bills :
    ∀ a ∈ OddCoverVectors.vectorLeaf, ∃ r ∈ rowsLeaf, ∃ e ∈ OddCoverTail26.terminal,
      ∃ p ∈ r.columns, OddCoverTail26.Good true e r ∧
      r.key / 280 = a.info.key / 280 ∧ r.columns[a.info.key % 280]? = some p ∧
      p.1 = a.packed ∧ ∀ v < 140,
      OddCoverTail26.Spatial (form true a) (lowMark true a) e r v →
      (suppressed r = false →
        rates (form true a) (OddCoverTail26.site e v).highT
          (markId r (a.info.key % 280)) ≤ charge r p v) →
      weightedCost (form true a) (expanded e v) (decodeQ16 (lowMark true a))
        ((selectedMark r (a.info.key % 280)).map (fun k => decodeQ16 k.val)) ≤
        slot (OddCoverVectors.cost a.packed) v := by
  intro a ha
  obtain ⟨r,hr,e,he,p,hp,hg,hk,hi,hw,hh⟩ := OddCoverTail26.secondary26 a ha
  refine ⟨r,hr,e,he,p,hp,hg,hk,hi,hw,?_⟩
  intro v hv hs hq
  rw [invoice_eq (expanded_fits e v _)]
  exact hh v hv hs hq

end
end OddCoverBridge26
#print axioms OddCoverBridge26.middle_bills
#print axioms OddCoverBridge26.main_bills
#print axioms OddCoverBridge26.secondary_bills
