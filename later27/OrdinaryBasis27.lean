import All134Basis27
namespace Later27
open OddCoverShape OddCoverGroups OddCoverSymmetry25 OddCoverLater25
open OddCoverTotals25 OddCoverPacked OddCoverTail26 OddCoverTail26.OddCoverReserve
open OddCoverBridge26
noncomputable section
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000
set_option Elab.async false

def uniform (e : Entry) :=
  let w := (midEntry 0).bits
  e.bits == w || e.bits == (w >>> 30)

def chosen := OddCoverTail26.ordinary.filter uniform
def ids := chosen.map (driver false)
def targets := rowsMain.filter fun r => ids.contains r.key
def batch := (targets.map tile).dedup
def pureEntry (e : Entry) := homogeneous e.shape e.first e

attribute [local irreducible] rowsMain OddCoverTail26.ordinary chosen homogeneous
  site peak tile covered Good Spatial targets batch uniform

def Main134 : Prop :=
  ∀ e ∈ OddCoverTail26.ordinary, uniform e = true →
    ∀ r ∈ rowsMain, Good false e r → ∀ v < 140,
      peak (560*e.shape) ((site e v).mid 33) ≤ slot (clean ((r.parts[34]?).getD 0)) v

theorem main_certify (hp : chosen.all pureEntry = true) (ht : batch.all covered = true) :
    Main134 := by
  intro e he hu r hr hg v hv
  have hc : e ∈ chosen := by unfold chosen; exact List.mem_filter.mpr ⟨he,hu⟩
  have hf := List.all_eq_true.mp hp _ hc
  unfold pureEntry at hf
  unfold Good at hg
  have hx : r ∈ targets := by
    unfold targets
    exact List.mem_filter.mpr ⟨hr,List.contains_iff_mem.mpr
      (List.mem_map.mpr ⟨e,hc,hg.1.symm⟩)⟩
  have ha : tile r ∈ batch := by
    unfold batch
    exact List.mem_dedup.mpr (List.mem_map_of_mem hx)
  have hb := List.all_eq_true.mp ht _ ha
  unfold covered at hb
  have h := List.all_eq_true.mp hb v (List.mem_range.mpr hv)
  have hl := of_decide_eq_true (List.all_eq_true.mp direct_bounds e he)
  have hk := hg.1
  simp only [driver,Bool.false_eq_true,if_false] at hk
  have hs : r.key / 39200 = e.shape := by omega
  have hj : r.key % 140 = e.first := by omega
  simp only [tile,hs,hj] at h
  exact spatial134 hf h

def mainNeed (r : Certificate) (e : Entry) (v : ℕ) :=
  if uniform e then Remaining (560*e.shape) e.xi7 (site e v) r v
  else Spatial (560*e.shape) e.xi7 e r v

structure Fewer : Prop where
  mid : ∀ r ∈ rowsMiddle, ∀ v < 140, Keep (midEntry r.key) r v → markedNeed r v
  main : ∀ z ∈ OddCoverVectors.vectorMain.zip OddCoverTail26.ordinary,
    ∀ r ∈ rowsMain, r.key = z.1.info.key → Good false z.2 r →
      ∀ v < 140, Keep z.2 r v → mainNeed r z.2 v
  leaf : ∀ e ∈ terminal, ∀ r ∈ rowsLeaf, leafGroup r = terminalId e →
    ∀ v < 140, Keep e r v → Spatial (560*e.shape) e.xi7 e r v
  selected : Gaps

theorem restore_fewer (hm : Proven134) (ho : Main134) (h : Fewer) : Stage26.LaterTests := by
  apply final_restore hm
  refine ⟨h.mid,?_,h.leaf,h.selected⟩
  rintro ⟨a,e⟩ hz r hr hk hg v hv hh
  have ht := h.main (a,e) hz r hr hk hg v hv hh
  obtain ⟨_,he,_⟩ := Pairing26.ordered Pairing26.keysMain hz
  change mainNeed r e v at ht
  unfold mainNeed at ht
  split at ht
  · next hu =>
    have p := ho e he hu r hr hg v hv
    unfold Spatial
    exact ⟨put_back _ _ v _ r (paidMain _ hr).1 p ht,ht.2⟩
  · exact ht

end
end Later27
#print axioms Later27.main_certify
#print axioms Later27.restore_fewer
