import Prices27
namespace Exact27
open OddCoverShape OddCoverGroups OddCoverRows18 OddCoverInteger OddCoverReplay24
open OddCoverReplay25 OddCoverSymmetry25 OddCoverBatch21 Finset
noncomputable section
set_option maxRecDepth 45000
set_option maxHeartbeats 3500000
set_option Elab.async false
attribute [local irreducible] book price frame16

def item (g q i : ℕ) (b : Fin 2) (s : Places) (z : Grid) :=
  (offsets g q i z,layer book q g b s z)

theorem zip_pair (l : List Grid) (f : Grid → ℕ) (h : Grid → Pair) :
    (l.map f).zip (l.map h) = l.map (fun z => (f z,h z)) := by
  induction l <;> simp_all

theorem bill {g q i : ℕ} {D : Caps} (hc : check book g D = true) (hq : q < 15)
    (hi : i < count q) (b : Fin 2) (s : Places) :
    EdgeWide26.checkBill ((Local25.cells25 g).map (item g q i b s)) (cap D b q i) = true := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hc
  have ha := hc.2 q (List.mem_range.mpr hq) b (List.mem_finRange b)
  simp only [audit,List.all_eq_true,List.mem_map,forall_exists_index,and_imp,
    forall_apply_eq_imp_iff₂,Bool.and_eq_true] at ha
  have hk := ha.2 i (List.mem_range.mpr hi)
  have hv := hk.2
  unfold verify at hv
  have hm : (Local25.cells25 g).map (layer book q g b s) ∈
      Local25.marks.map (fun t => (Local25.cells25 g).map (layer book q g b t)) :=
    List.mem_map.mpr ⟨s,Local25.marks_full s,rfl⟩
  have hw := List.all_eq_true.mp hv _ hm
  rw [zip_pair] at hw
  have hx : ((Local25.cells25 g).map (item g q i b s)).all EdgeWide26.small = true := by
    apply List.all_eq_true.mpr
    intro a ha'
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ha'
    have hn := ha.1 s (Local25.marks_full s) z hz
    have h₀ := hk.1 z hz
    simp only [packetOK,Bool.and_eq_true] at hn
    simp only [EdgeWide26.small,Bool.and_eq_true]
    exact ⟨⟨h₀,hn.1⟩,hn.2⟩
  unfold EdgeWide26.checkBill
  have hl := hc.1.1
  rw [hx,List.length_map,decide_eq_true hl]
  exact hw

theorem code_base (g : ℕ) (b : Fin 2) (s : Places) (z : Grid) (u v : ℕ) :
    Masked26.code g b s z < 12 ∧
    Panel26.arg u (Masked26.code g b s z) v = base (frame16 (g/560)) b u v s z := by
  simp only [Masked26.code,Panel26.arg,base]
  split_ifs <;> simp <;> omega

lemma fixed (g q j l : ℕ) (z : Grid) :
    offsets g q j z = factor (frame16 (g/560)) (target q j) (ux q l) (vy q l) z := by
  unfold offsets factor ux vy
  split_ifs <;> rfl

theorem eq_item {g q l : ℕ} {D : Caps} (hc : check book g D = true)
    (hq : q < 15) (hl : l < size q) (j : ℕ) (b : Fin 2) (s : Places)
    (z : Grid) (hz : z ∈ Local25.cells25 g) (i : Fin 39) :
    let t := item g q j b s z
    let P := rate g (lane i) (target q j) (ux q l) (vy q l) z
    let n := base (frame16 (g/560)) b (ux q l) (vy q l) s z
    t.1 * slot t.2.1 (39*l+i.val) = P n ∧
    t.1 * slot t.2.2 (39*l+i.val) = P (n+(ux q l+1)*(vy q l+1)) := by
  simp only [check,Bool.and_eq_true] at hc
  have hm : mass g z.1 z.2 ∈ Masked26.weights := by
    simpa using List.all_eq_true.mp hc.1.2 z hz
  obtain ⟨ht,hb⟩ := code_base g b s z (ux q l) (vy q l)
  have he := aligned_at hm ht hq hl
  dsimp only [item,layer,rate,lane]
  rw [← Panel26.cut_lane _ _ _ i.isLt,← Panel26.cut_lane _ _ _ i.isLt,
    he.1,he.2,fixed g q j l]
  simp only [priceAt,hb,Bool.false_eq_true,if_false,if_true,and_self,eq_self]
end
end Exact27
#print axioms Exact27.eq_item
