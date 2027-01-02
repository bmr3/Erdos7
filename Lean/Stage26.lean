import First26
import ChargesAt26
import LeafBills26

/-! Endpoints of the isolated calculation. The obligations below refer to
individual components on the original vertex domains. -/
namespace Stage26
open OddCoverShape OddCoverLater25 OddCoverTotals25 OddCoverPacked OddCoverBridge26
open OddCoverTail26 OddCoverTail26.OddCoverReserve
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 50000
set_option Elab.async false
attribute [local irreducible] rowsMain rowsMiddle rowsLeaf terminal OddCoverVectors.vectorLeaf
  OddCoverVectors.vectorMain OddCoverVectors.vectorMiddle OddCoverTail26.ordinary
  OddCoverVectors.entryAt18 Spatial site expanded weightedCost Pairing26.need

structure LaterTests : Prop where
  mid : ∀ a ∈ OddCoverVectors.vectorMiddle, ∀ r ∈ rowsMiddle, r.key = a.info.key →
    ∀ v < 140, Pairing26.need a r v
  main : ∀ z ∈ OddCoverVectors.vectorMain.zip OddCoverTail26.ordinary,
    ∀ r ∈ rowsMain, r.key = z.1.info.key → Good false z.2 r →
      ∀ v < 140, Spatial (form false z.1) (lowMark false z.1) z.2 r v
  leaf : ∀ e ∈ terminal, ∀ r ∈ rowsLeaf, leafGroup r = terminalId e →
    ∀ v < 140, Spatial 1120 e.xi7 e r v
  selected : ∀ e ∈ terminal, ∀ r ∈ rowsLeaf, leafGroup r = terminalId e →
    ∀ k < r.columns.length, ∀ p, r.columns[k]? = some p →
      ∀ v < 140, hiddenCode e r.columns.length = false →
        rates 1120 (site e v).highT (secondCode e r.columns.length k) ≤ charge r p v

structure Bills : Prop where
  mid : ∀ a ∈ OddCoverVectors.vectorMiddle, ∀ v < 140,
    Pairing26.bound a (midEntry a.info.key) v
  main : ∀ z ∈ OddCoverVectors.vectorMain.zip OddCoverTail26.ordinary,
    ∀ v < 140, Pairing26.bound z.1 z.2 v
  leaf : ∀ e ∈ terminal, ∀ r ∈ rowsLeaf, leafGroup r = terminalId e →
    ∀ k < r.columns.length, ∀ v < 140,
      let a := OddCoverVectors.entryAt18 (terminalId e * 280 + k)
      weightedCost 1120 (expanded e v) (decodeQ16 e.xi7) (secondOption e r.columns.length k) ≤
        slot (OddCoverVectors.cost a.packed) v

theorem later (h : LaterTests) : Bills := by
  constructor
  · intro a ha v hv
    obtain ⟨r,hr,hk,hb⟩ := Pairing26.middle ha
    exact hb v hv (h.mid a ha r hr hk v hv)
  · rintro ⟨a,e⟩ hz v hv
    obtain ⟨r,hr,hk,hg,hb⟩ := Pairing26.main hz
    exact hb v hv (h.main (a,e) hz r hr hk hg v hv)
  · intro e he r hr hid k hk v hv
    obtain ⟨_,_,p,_,hkp,_,hh⟩ := secondary_by_key hr he hid hk
    exact hh v hv (h.leaf e he r hr hid v hv) (h.selected e he r hr hid k hk p hkp v hv)

/-- The combined comparison theorem does not assert the remaining tests. -/
theorem comparisons (hi : LocalBridge26.OpenAxes) (hc : CommonCorner26.Fewer)
    (hl : LaterTests) :
    OddCoverReplay25.InitialBills ∧ SplitOrigins ∧
    CommonJobs initialTable ∧ SeparateJobs initialTable ∧ Bills := by
  obtain ⟨hi',hs,hc',hd⟩ := LocalBridge26.initial26 hi hc
  exact ⟨hi',hs,hc',hd,later hl⟩
end
end Stage26
#print axioms Stage26.later
#print axioms Stage26.comparisons
