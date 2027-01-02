import SourceRates26
import TailLedger26
import LaterChecked25

/-! Remove the tail proof from all three later families. Each remaining
inequality uses prices computed at the original key and vertex. -/
namespace OddCoverTail26
open OddCoverTotals25 OddCoverLater25 OddCoverPacked
open OddCoverReserve
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 40000
set_option Elab.async false
attribute [local irreducible] rowsMain rowsMiddle rowsLeaf site form lowMark
  Spatial Good

def Direct (es : List Entry) (rs : List Certificate) (ys : List OddCoverVectors.Entry) :=
  ∀ a ∈ ys, ∃ r ∈ rs, ∃ e ∈ es, Good false e r ∧ r.key = a.info.key ∧
    ∀ v < 140, Spatial (form false a) (lowMark false a) e r v →
    commonPart (form false a) (lowMark false a) (site e v) +
      peak (form false a) (site e v).highT ≤ slot (OddCoverVectors.cost a.packed) v

theorem reduce_direct {es : List Entry} {rs : List Certificate} {ys : List OddCoverVectors.Entry}
    (ht : Supplied false es rs) (hr : ∀ r ∈ rs, Paid r) (hd : directResult rs ys) :
    Direct es rs ys := by
  intro a ha
  obtain ⟨r,hh,hk,hu⟩ := hd a ha
  obtain ⟨e,he,hc⟩ := ht r hh
  refine ⟨r,hh,e,he,hc,hk,?_⟩
  intro v hv h
  exact hu v hv _ (insert_tail hc (hr r hh).1 _ _ v hv h)

theorem middle26 : Direct intermediate rowsMiddle OddCoverVectors.vectorMiddle :=
  reduce_direct tailMid paidMiddle OddCoverLater25.middle

theorem main26 : Direct OddCoverTail26.ordinary rowsMain OddCoverVectors.vectorMain :=
  reduce_direct tailMain paidMain OddCoverLater25.ordinary

theorem secondary26 :
    ∀ a ∈ OddCoverVectors.vectorLeaf, ∃ r ∈ rowsLeaf, ∃ e ∈ terminal,
      ∃ p ∈ r.columns, Good true e r ∧
      r.key / 280 = a.info.key / 280 ∧ r.columns[a.info.key % 280]? = some p ∧
      p.1 = a.packed ∧ ∀ v < 140,
      Spatial (form true a) (lowMark true a) e r v →
      (suppressed r = false →
        rates (form true a) (site e v).highT (markId r (a.info.key % 280)) ≤ charge r p v) →
      withMark (form true a) (lowMark true a) (site e v) (selectedMark r (a.info.key % 280)) ≤
        slot (OddCoverVectors.cost a.packed) v := by
  intro a ha
  obtain ⟨r,hr,p,hp,hk,hi,hw,hu⟩ := OddCoverLater25.secondary a ha
  obtain ⟨e,he,hc⟩ := tailSecondary r hr
  refine ⟨r,hr,e,he,p,hp,hc,hk,hi,hw,?_⟩
  intro v hv h hq
  exact hu v hv _ (insert_tail hc (paidLeaf r hr).1 _ _ v hv h) hq

end
end OddCoverTail26
#print axioms OddCoverTail26.middle26
#print axioms OddCoverTail26.main26
#print axioms OddCoverTail26.secondary26
