import LowPaid27
import Stage27

namespace Spatial27
open OddCoverShape OddCoverGroups OddCoverLater25 OddCoverTotals25 OddCoverPacked
open OddCoverTail26 OddCoverTail26.OddCoverReserve OddCoverBridge26
open Later27 OddCoverIntegration27 Finset
set_option maxHeartbeats 3800000
set_option maxRecDepth 60000
set_option Elab.async false
noncomputable section
attribute [local irreducible] rowsMain rowsMiddle terminal rowsLeaf uniform checkAt site

def Mid := checkMid (onKept (checkAt true))
def Main := checkMain (onKept (checkAt false))
def Leaf := checkLeaf (onKept (checkAt true))

theorem restore (hm : Mid = true) (ho : Main = true) (hl : Leaf = true) : OpenSpatial := by
  unfold Mid checkMid at hm
  unfold Main checkMain at ho
  unfold Leaf checkLeaf at hl
  constructor
  · intro r hr v hv hk
    have ht := List.all_eq_true.mp (List.all_eq_true.mp hm r hr) v (List.mem_range.mpr hv)
    have hs := sound true (midEntry r.key) r v (fun _ => middleLow hr hv) (kept_test hv hk ht)
    unfold mainNeed at hs
    split at hs
    · exact hs
    · exact erase_34 hs
  · rintro ⟨a,e⟩ hz r hr _ hg v hv hk
    obtain ⟨_,he,_⟩ := Pairing26.ordered Pairing26.keysMain hz
    have hp := main_aligned he hr hg
    have ht := List.all_eq_true.mp (List.all_eq_true.mp ho (e,r) hp) v (List.mem_range.mpr hv)
    exact sound false e r v (by simp) (kept_test hv hk ht)
  · intro e he r hr hid v hv hk
    have hp := leaf_aligned he hr hid
    have ht := List.all_eq_true.mp (List.all_eq_true.mp hl (e,r) hp) v (List.mem_range.mpr hv)
    have hs := sound true e r v (fun _ => terminalLow he hr hid hv) (kept_test hv hk ht)
    have hx := List.all_eq_true.mp leaf_mixed e he
    have hn : uniform e ≠ true := by intro hu; simp [hu] at hx
    rw [mainNeed,if_neg hn] at hs
    exact hs

theorem later21 (hm : Mid = true) (ho : Main = true) (hl : Leaf = true) (hg : MiddleMargin) :
    OddCoverClosure21.Later21 := Stage27.later21 (restore hm ho hl) hg

theorem rank (hm : Mid = true) (ho : Main = true) (hl : Leaf = true)
    (hg : MiddleMargin) (rank_ten23 : Rank23)
    {L : ℕ} {a : Fin L → ℤ} {m : Fin L → ℕ} (c : OddCoverBridge.Cover a m) :
    10 ≤ (univ.lcm m).primeFactors.card :=
  Stage27.rank23 (restore hm ho hl) hg rank_ten23 c
end
end Spatial27
#print axioms Spatial27.restore
#print axioms Spatial27.later21
#print axioms Spatial27.rank
#check Spatial27.rank
