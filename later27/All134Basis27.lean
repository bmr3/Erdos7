import Frontier27
namespace Later27
open OddCoverShape OddCoverGroups OddCoverSymmetry25 OddCoverLater25
open OddCoverTotals25 OddCoverPacked OddCoverTail26 OddCoverTail26.OddCoverReserve
open OddCoverBridge26
noncomputable section
set_option maxHeartbeats 13000000
set_option maxRecDepth 40000
set_option Elab.async false

abbrev Tile := ℕ × ℕ × ℕ

def tile (r : Certificate) : Tile :=
  (r.key/39200,r.key%140,clean ((r.parts[34]?).getD 0))
def tiles := (rowsMiddle.map tile).dedup
def covered (x : Tile) :=
  (List.range 140).all fun v => localCheck x.1 x.2.1 v (slot x.2.2 v)
def entryOK (r : Certificate) :=
  homogeneous (r.key/39200) (r.key%140) (midEntry r.key)

attribute [local irreducible] rowsMiddle site peak homogeneous localCheck covered
def Proven134 : Prop :=
  ∀ r ∈ rowsMiddle, ∀ v < 140,
    peak (560*(r.key/39200)) ((site (midEntry r.key) v).mid 33) ≤
      slot (clean ((r.parts[34]?).getD 0)) v

theorem certify (hs : rowsMiddle.all entryOK = true) (ht : tiles.all covered = true) :
    Proven134 := by
  intro r hr v hv
  have hm : tile r ∈ tiles := List.mem_dedup.mpr (List.mem_map_of_mem hr)
  have hc := List.all_eq_true.mp ht (tile r) hm
  unfold covered at hc
  have hv' := List.all_eq_true.mp hc v (List.mem_range.mpr hv)
  have he := List.all_eq_true.mp hs r hr
  unfold entryOK at he
  exact spatial134 he hv'

def markedNeed (r : Certificate) (v : ℕ) :=
  let e := midEntry r.key
  Remaining (560*e.shape) e.xi7 (site e v) r v

theorem marked_direct (ht : Proven134) {r : Certificate} (hr : r ∈ rowsMiddle)
    {v : ℕ} (hv : v < 140) (h : markedNeed r v) : DirectMiddle r v := by
  unfold markedNeed at h
  unfold DirectMiddle
  dsimp only
  split
  · exact h
  · exact ⟨put_back _ _ v _ r (paidMiddle _ hr).1 (ht r hr v hv) h,h.2⟩

structure FinalTests : Prop where
  mid : ∀ r ∈ rowsMiddle, ∀ v < 140, Keep (midEntry r.key) r v → markedNeed r v
  main : ∀ z ∈ OddCoverVectors.vectorMain.zip OddCoverTail26.ordinary,
    ∀ r ∈ rowsMain, r.key = z.1.info.key → Good false z.2 r →
      ∀ v < 140, Keep z.2 r v → Spatial (560*z.2.shape) z.2.xi7 z.2 r v
  leaf : ∀ e ∈ terminal, ∀ r ∈ rowsLeaf, leafGroup r = terminalId e →
    ∀ v < 140, Keep e r v → Spatial (560*e.shape) e.xi7 e r v
  selected : Gaps

theorem final_restore (ht : Proven134) (h : FinalTests) : Stage26.LaterTests :=
  restore_tests ⟨fun _ hr _ hv hx => marked_direct ht hr hv (h.mid _ hr _ hv hx),
    h.main,h.leaf,h.selected⟩
end
end Later27
#print axioms Later27.certify
#print axioms Later27.final_restore
