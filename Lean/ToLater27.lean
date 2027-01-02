import Cases27
import BillN27
import Stage26

/-! Convert Stage26.Bills into the literal conditioned invoices of Later18.
All three families retain their historical indices, including each allowed
position in a secondary record. -/
namespace OddCoverIntegration27
open Finset OddCoverShape OddCoverGroups OddCoverSlots OddCoverCoarse OddCoverInteger
open OddCoverSummary OddCoverBridge26 OddCoverSymmetry25 OddCoverLater25
open OddCoverSecondary OddCoverVectors
open scoped Classical
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 60000
set_option Elab.async false
theorem sameOrdinary : OddCoverReserve.ordinary = OddCoverTail26.ordinary := rfl

attribute [local irreducible] vectorMiddle vectorMain vectorLeaf linked18 columns18 pairedMain18
  OddCoverReserve.ordinary OddCoverReserve.rowsOrd OddCoverTail26.ordinary
  OddCoverTail26.terminal OddCoverTotals25.rowsLeaf weightedCost expanded entryAt18

theorem direct_cap {a : OddCoverVectors.Entry} {e : OddCoverReserve.Entry}
    (ha : straight a e = true)
    (hb : ∀ v < 140, Pairing26.bound a e v) : DirectCap18 a e := by
  unfold straight at ha
  obtain ⟨h,hf,hj,hp,hh,hl,he⟩ := of_decide_eq_true ha
  have hs : (leadingSite (shapeOf a) (leadOf a)).Matches 0 e := by
    refine ⟨hf.trans (shape_id ⟨_,h⟩).symm,?_,hh,hl⟩
    change e.first = (vertexCode (decodeV16 (a.info.key%140))).val
    rw [hp,vertexCode_val,decodeV16]
    dsimp
    omega
  have hg : frame16 (form false a/560) = shapeOf a := by
    simp [form,shapeOf]
  have hm : frame16 e.shape = shapeOf a := by rw [hf]
  have hw (z : Grid) (hz : z ∈ (shapeOf a).active) (k : Fin 3) :
      weights (shapeOf a) e z k = e.w ((shapeOf a).idx z) k.val :=
    if_pos hz
  have hx (z : Grid) (_ : z ∈ (shapeOf a).active) :
      ((directRule18 (shapeOf a) (markOf a)).x z).val = xval e z := by
    rw [xval,hj,hm]
    rfl
  have hy (z : Grid) (_ : z ∈ (shapeOf a).active) :
      ((directRule18 (shapeOf a) (markOf a)).y z).val = yval e z := by
    rw [yval,he,if_neg (by decide)]
    rfl
  intro t
  have H := bill_match (form false a) hg hs hm _ _ hw hx hy t (markOf a) none
  exact H.le.trans (hb _ (vertexCode t).isLt)


theorem leaf_target {α β γ : Type} {L : List α} {M : List β}
    {f : α → γ} {g : β → γ} {a : α}
    (h : L.map f = M.map g) (ha : a ∈ L) : ∃ c ∈ M, g c = f a :=
  List.mem_map.mp (show f a ∈ M.map g by rw [← h]; exact List.mem_map_of_mem ha)

theorem secondary_cap (h : Stage26.Bills)
    {r : Record} {e : OddCoverReserve.Entry} {w k : ℕ}
    (hr : (r,e,w) ∈ linked18) (hk : k ∈ positions18 r) (t : Places) :
    columnCap18 r e k t := by
  have hu : recordReady r e = true := List.all_eq_true.mp allLeaf _ hr
  unfold recordReady at hu
  obtain ⟨hf,hp,hj,hi,h280,hh,hl,hh',hl'⟩ := of_decide_eq_true hu
  obtain ⟨c,hc,he⟩ := leaf_target leafOrder hr
  have hy : (leafGroup c,c.columns.length) = (terminalId e,r.arity) := he
  obtain ⟨hgroup,hcol⟩ := Prod.mk.inj hy
  have hm : e ∈ OddCoverTail26.terminal := leafInput hr
  have hpos : k < c.columns.length := by
    rw [hcol]
    exact List.mem_range.mp (List.mem_filter.mp hk).1
  have H := h.leaf e hm c hc hgroup k hpos _ (vertexCode t).isLt
  have hs : (leafSite18 r).Matches r.stage e := by
    refine ⟨?_,?_,hh,hl⟩
    · exact hf
    · rw [hp]
      exact (show 47 = (vertexCode (decodeV16 47)).val by decide +kernel)
  have hshape : frame16 e.shape = F16 := by rw [hf]
  have hw (z : Grid) (_ : z ∈ F16.active) (i : Fin 3) : leafW e z i = e.w (F16.idx z) i.val := rfl
  have hx (z : Grid) (_ : z ∈ F16.active) : ((columnRule18 r).x z).val = xval e z := by
    rw [xval,hj,hshape]
    rfl
  have hy (z : Grid) (_ : z ∈ F16.active) : ((columnRule18 r).y z).val = yval e z := by
    rw [yval,hi,hshape]
    by_cases hz : r.i = 280
    · simp only [columnRule18,scores18,hz,if_true,lt_self_iff_false,if_false]
      rfl
    rw [if_pos (show r.i < 280 by omega)]
    simp only [columnRule18,scores18,if_neg hz]
    rfl
  have HB := bill_match 1120 (show frame16 (1120/560) = F16 from rfl) hs hshape _ _ hw hx hy
    t (decodeQ16 r.j) (leafOption18 r k)
  have hkey : terminalId e*280+k = (leafField r k).key := by
    rw [terminalId,hj,hi,hh',hl']
    rfl
  have ho : secondOption e c.columns.length k = leafOption18 r k := by
    simp only [secondOption,hiddenCode,secondCode,leafOption18,leafMark18,hidden18,hcol,hi]
  dsimp only at H
  rw [hj,hkey,ho] at H
  exact HB.le.trans H

theorem to_later18 (h : Stage26.Bills) : Later18 := by
  constructor
  · intro a ha
    exact direct_cap (List.all_eq_true.mp allMid _ ha) (h.mid a ha)
  · intro a e w hw
    unfold pairedMain18 at hw
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hw
    obtain ⟨ha,hew⟩ := List.getElem?_zip_eq_some.mp hi
    have hz : (a,e) ∈ vectorMain.zip OddCoverReserve.ordinary :=
      List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr
        ⟨ha,(List.getElem?_zip_eq_some.mp hew).1⟩)
    exact direct_cap (List.all_eq_true.mp allMain _ hz) (h.main (a,e) (by rw [← sameOrdinary]; exact hz))
  · apply grouped_iff_columns18.mpr
    intro r e w k hk t
    unfold columns18 at hk
    obtain ⟨⟨r',e',w'⟩,hr,hp⟩ := List.mem_flatMap.mp hk
    obtain ⟨k',hk',he⟩ := List.mem_map.mp hp
    change ((r',e',w'),k') = ((r,e,w),k) at he
    simp only [Prod.mk.injEq] at he
    obtain ⟨⟨rfl,rfl,rfl⟩,rfl⟩ := he
    exact secondary_cap h hr hk' t

end
end OddCoverIntegration27
#print axioms OddCoverIntegration27.direct_cap
#print axioms OddCoverIntegration27.secondary_cap
#print axioms OddCoverIntegration27.to_later18
