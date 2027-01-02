import Ordinary13427
import Repair27

/-! Only the remaining spatial tests and the repaired secondary budget are used. -/
namespace Later27
open OddCoverShape OddCoverLater25 OddCoverTotals25 OddCoverPacked OddCoverBridge26
open OddCoverTail26 OddCoverTail26.OddCoverReserve
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 50000
set_option Elab.async false
attribute [local irreducible] rowsMain rowsMiddle rowsLeaf terminal OddCoverVectors.vectorLeaf
  OddCoverVectors.vectorMain OddCoverVectors.vectorMiddle OddCoverTail26.ordinary
  OddCoverVectors.entryAt18 site expanded weightedCost Pairing26.need

structure OpenSpatial : Prop where
  mid : ∀ r ∈ rowsMiddle, ∀ v < 140, Keep (midEntry r.key) r v → markedNeed r v
  main : ∀ z ∈ OddCoverVectors.vectorMain.zip OddCoverTail26.ordinary,
    ∀ r ∈ rowsMain, r.key = z.1.info.key → Good false z.2 r →
      ∀ v < 140, Keep z.2 r v → mainNeed r z.2 v
  leaf : ∀ e ∈ terminal, ∀ r ∈ rowsLeaf, leafGroup r = terminalId e →
    ∀ v < 140, Keep e r v → Spatial (560*e.shape) e.xi7 e r v

theorem mid_spatial (h : OpenSpatial) {a : OddCoverVectors.Entry}
    {r : Certificate} (hr : r ∈ rowsMiddle) (hk : r.key = a.info.key)
    {v : ℕ} (hv : v < 140) : Pairing26.need a r v :=
  middle_need hk (spatial_all (fun w hw hw' =>
    middle_actual hr hw (marked_direct all134 hr hw (h.mid r hr w hw hw'))) v hv)

theorem main_spatial (h : OpenSpatial) {a : OddCoverVectors.Entry} {e : Entry}
    (hz : (a,e) ∈ OddCoverVectors.vectorMain.zip OddCoverTail26.ordinary)
    {r : Certificate} (hr : r ∈ rowsMain) (hk : r.key = a.info.key) (hg : Good false e r)
    {v : ℕ} (hv : v < 140) : Spatial (form false a) (lowMark false a) e r v := by
  obtain ⟨_,he,ha⟩ := Pairing26.ordered Pairing26.keysMain hz
  have hl := of_decide_eq_true (List.all_eq_true.mp direct_bounds e he)
  have hx : form false a = 560 * e.shape := by
    change 560*(a.info.key/39200) = 560*e.shape
    rw [ha,driver];simp only [Bool.false_eq_true,if_false];omega
  have hy : lowMark false a = e.xi7 := by
    change a.info.key/140%280 = e.xi7
    rw [ha,driver];simp only [Bool.false_eq_true,if_false];omega
  rw [hx,hy]
  refine spatial_all ?_ v hv
  intro w hw hh
  have ht : mainNeed r e w := h.main (a,e) hz r hr hk hg w hw hh
  unfold mainNeed at ht
  split at ht
  · next hu =>
    have p := main134 e he hu r hr hg w hw
    exact ⟨put_back _ _ w _ r (paidMain _ hr).1 p ht,ht.2⟩
  · exact ht

theorem leaf_spatial (h : OpenSpatial) {e : Entry} (he : e ∈ terminal)
    {r : Certificate} (hr : r ∈ rowsLeaf) (hid : leafGroup r = terminalId e)
    {v : ℕ} (hv : v < 140) : Spatial 1120 e.xi7 e r v := by
  have ht := spatial_all (h.leaf e he r hr hid) v hv
  have hs := (of_decide_eq_true (List.all_eq_true.mp limits e he)).1
  rw [hs] at ht
  exact ht

theorem zipped (h : Repair27.Budget) (r : OpenSpatial) : Stage26.Bills := by
  constructor
  · intro a ha v hv
    obtain ⟨c,hc,hk,hb⟩ := Pairing26.middle ha
    exact hb v hv (mid_spatial r hc hk hv)
  · rintro ⟨a,e⟩ hz v hv
    obtain ⟨c,hc,hk,hg,hb⟩ := Pairing26.main hz
    exact hb v hv (main_spatial r hz hc hk hg hv)
  · intro e he c hc hi k hk v hv
    exact Repair27.leaf h he hc hi hk hv (leaf_spatial r he hc hi hv)

end
end Later27
#print axioms Later27.zipped
