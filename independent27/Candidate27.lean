import Geometry27
import Links27

namespace Exact27
open OddCoverShape OddCoverGroups OddCoverRows18 OddCoverInteger OddCoverReplay24
open OddCoverReplay25 OddCoverSymmetry25 OddCoverBatch21 Finset
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 3000000
set_option Elab.async false
attribute [local irreducible] book price frame16

theorem point {g q j l : ℕ} {D : Caps} (hc : check book g D = true) (hq : q < 15)
    (hj : j < count q) (hl : l < size q) (b : Fin 2) (i : Fin 39) (s : Places) :
    candidate (frame16 (g/560)) (rate g (lane i) (target q j) (ux q l) (vy q l))
      b (ux q l) (vy q l) s ≤ slot (cap D b q j) (39*l+i.val) := by
  have hi : 39*l+i.val < EdgeWide26.width := by
    unfold size at hl
    unfold EdgeWide26.width
    split_ifs at hl <;> omega
  obtain ⟨hs,a,ha,hb⟩ := EdgeWide26.sound (bill hc hq hj b s) hi
  let P := rate g (lane i) (target q j) (ux q l) (vy q l)
  let F := frame16 (g/560)
  let x := base F b (ux q l) (vy q l) s
  let f := item g q j b s
  have hm (z : Grid) (hz : z ∈ Local25.cells25 g) : f z ∈ (Local25.cells25 g).map f :=
    List.mem_map.mpr ⟨z,hz,rfl⟩
  have hz0 (z : Grid) (hz : z ∈ Local25.cells25 g) :
      slot (EdgeWide26.before (f z)) (39*l+i.val) = P z (x z) ∧
      slot (EdgeWide26.after (f z)) (39*l+i.val) = P z (x z + (ux q l+1)*(vy q l+1)) := by
    have he := eq_item hc hq hl j b s z hz i
    have hr := EdgeWide26.small_slots (hs (f z) (hm z hz)) hi
    exact ⟨hr.1.1.trans he.1,hr.2.1.trans he.2⟩
  have hv : value F P x ≤
      ((Local25.cells25 g).map (fun z => slot (EdgeWide26.before (f z)) (39*l+i.val))).sum := by
    unfold value
    change ∑ z ∈ (frame16 (g/560)).active, P z (x z) ≤ _
    rw [← Local25.cells_set]
    apply le_trans (Local25.listUpper _ _)
    exact (congrArg List.sum (List.map_congr_left fun z hz => (hz0 z hz).1.symm)).le
  have hg : gain F P x ((ux q l+1)*(vy q l+1)) ≤ a := by
    apply Finset.sup_le
    intro z hz
    have hz' : z ∈ Local25.cells25 g := List.mem_toFinset.mp (by rw [Local25.cells_set];exact hz)
    have hi' := hb (f z) (hm z hz')
    rw [(hz0 z hz').1,(hz0 z hz').2] at hi'
    exact hi'
  rw [List.map_map] at ha
  exact le_trans (Nat.add_le_add hv hg) ha.le

theorem cost {g q j l : ℕ} {D : Caps} (hc : check book g D = true) (hq : q < 15)
    (hj : j < count q) (hl : l < size q) (b : Fin 2) (i : Fin 39) :
    freeAt g (rate g (lane i) (target q j)) b (ux q l) (vy q l) ≤
      ceiling D b i.val q j l := by
  unfold freeAt ceiling up
  apply Nat.div_le_div_right
  exact Nat.sub_le_sub_right (Nat.add_le_add_right (Finset.sup_le fun s _ =>
     point hc hq hj hl b i s) _) _
end
end Exact27
#print axioms Exact27.cost
