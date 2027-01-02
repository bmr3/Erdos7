import Pairing26
namespace Pairing26
open OddCoverShape OddCoverLater25 OddCoverTotals25 OddCoverPacked
open OddCoverTail26 OddCoverTail26.OddCoverReserve OddCoverBridge26
noncomputable section
set_option maxHeartbeats 480000
set_option maxRecDepth 50000
set_option Elab.async false
attribute [local irreducible] rowsMain rowsMiddle site form lowMark expanded Spatial
  OddCoverVectors.vectorMain OddCoverTail26.ordinary

def bound (a : OddCoverVectors.Entry) (e : Entry) (v : ℕ) :=
  weightedCost (form false a) (expanded e v) (decodeQ16 (lowMark false a)) none ≤
    slot (OddCoverVectors.cost a.packed) v

def need (a : OddCoverVectors.Entry) (r : Certificate) (v : ℕ) :=
  if a.info.key ∈ ten then
    Remaining (form false a) (lowMark false a) (site (midEntry a.info.key) v) r v
  else Spatial (form false a) (lowMark false a) (midEntry a.info.key) r v

theorem middle {a : OddCoverVectors.Entry} (ha : a ∈ OddCoverVectors.vectorMiddle) :
    ∃ r ∈ rowsMiddle, r.key = a.info.key ∧
      ∀ v < 140, need a r v → bound a (midEntry a.info.key) v := by
  obtain ⟨r,hr,hk,hh⟩ := OddCoverLater25.middle a ha
  have hg := linked_good (List.all_eq_true.mp allMiddle r hr)
  rw [hk] at hg
  refine ⟨r,hr,hk,?_⟩
  intro v hv hn
  unfold bound
  rw [invoice_none (expanded_fits _ _ _)]
  apply hh v hv (site (midEntry a.info.key) v)
  unfold need at hn
  split at hn
  · next h =>
    have ht := ten_tariff134 hr (hk.symm ▸ h) v hv
    rw [hk] at ht
    have eq : 560 * (a.info.key / 39200) = form false a := by unfold form; rfl
    rw [eq] at ht
    exact OddCoverTail26.restore hg (paidMiddle _ hr).1 hv ht hn
  · exact insert_tail hg (paidMiddle _ hr).1 _ _ v hv hn

theorem main {a : OddCoverVectors.Entry} {e : Entry}
    (hp : (a,e) ∈ OddCoverVectors.vectorMain.zip OddCoverTail26.ordinary) :
    ∃ r ∈ rowsMain, r.key = a.info.key ∧ Good false e r ∧
      ∀ v < 140, Spatial (form false a) (lowMark false a) e r v → bound a e v := by
  obtain ⟨ha,he,heq⟩ := ordered keysMain hp
  obtain ⟨r,hr,f,hf,hgood,hk,hh⟩ := main_bills a ha
  have eqa := unique orderMain he hf (heq.symm.trans (hk.symm.trans hgood.1))
  subst f
  exact ⟨r,hr,hk,hgood,hh⟩

theorem paired {a : OddCoverVectors.Entry} {e : Entry} {w : ℕ} {ws : List ℕ}
    (h : (a,e,w) ∈ OddCoverVectors.vectorMain.zip (OddCoverTail26.ordinary.zip ws)) :
    ∃ r ∈ rowsMain, r.key = a.info.key ∧ Good false e r ∧
      ∀ v < 140, Spatial (form false a) (lowMark false a) e r v → bound a e v := by
  obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp h
  obtain ⟨ha,hew⟩ := List.getElem?_zip_eq_some.mp hk
  exact main (List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr
    ⟨ha,(List.getElem?_zip_eq_some.mp hew).1⟩))

end
end Pairing26
#print axioms Pairing26.middle
#print axioms Pairing26.paired
