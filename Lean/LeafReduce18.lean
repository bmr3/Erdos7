import LeafKeys18
import Inner17

/-! Reduce all choices in LeafCaps to the admitted columns. For a one-entry
row whose second mark is hidden, the undiscounted high term suffices. -/
namespace OddCoverVectors
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverGroups OddCoverSlots
  OddCoverCoarse OddCoverInteger OddCoverSummary OddCoverSecondary
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000
attribute [local irreducible] vectorLeaf linked18 columns18

variable {F : Frame} {D E : Site F} {s : ℕ}

lemma same_bill18 (h : SameSite s D E) (U V : ℕ) (k : Fin 140)
    (A : PriceArrays) (M : ℕ) (q : Quad) (o : Option Quad) :
    billN D s U V k A M q o = billN E s U V k A M q o := by
  have hx : x6 D s = x6 E s := by
    funext z i
    by_cases hs : 0 < s
    · simp only [x6,h.row,h.cutX hs]
    · simp only [x6,h.row,hs,false_and]
  have hy : y20 D s = y20 E s := by
    funext z j
    by_cases hs : 1 < s
    · simp only [y20,h.col,h.bl,h.cutY hs]
    · simp only [y20,h.col,h.bl,hs,false_and]
  have hc' (P : Price) : OddCoverInteger.cap D s U V k P = OddCoverInteger.cap E s U V k P := by
    funext p
    simp only [OddCoverInteger.cap,firstSum,secondSum,OddCoverInteger.first,
      OddCoverInteger.second,weighted,hx,hy]
  have hp (P : Price) : peakN D s U V k P = peakN E s U V k P := by
    unfold peakN
    rw [hc']
  simp only [billN,higher,hp,hc']

lemma billN_some_le_none18 (D : Site F) (s U V : ℕ) (k : Fin 140)
    (A : PriceArrays) (M : ℕ) (q p : Quad) :
    billN D s U V k A M q (some p) ≤ billN D s U V k A M q none := by
  unfold billN
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  apply Nat.add_le_add_left
  exact Nat.sub_le _ _

/-- Use the reserve coordinates to invert active indices. The fallback
cell is harmless because the missing coordinates occur at inactive stages. -/
def coordinates18 (n : ℕ) : Grid :=
  let c := OddCoverReserve.cell F16.shape n
  (⟨c.1 % 5, by omega⟩,⟨c.2.1 % 4, by omega⟩)

def cut18 (n : ℕ) : { z : Grid // z ∈ F16.active } :=
  if h : coordinates18 n ∈ F16.active then ⟨_,h⟩ else ⟨(0,1),by decide +kernel⟩

lemma cut18_idx {z : Grid} (hz : z ∈ F16.active) : (cut18 (F16.idx z)).val = z := by
  have he : coordinates18 (F16.idx z) = z := by
    apply Prod.ext
    · apply Fin.ext
      change (OddCoverReserve.cell F16.shape (F16.idx z)).1 % 5 = z.1.val
      rw [(F16.idx_spec z hz).2]
      exact Nat.mod_eq_of_lt z.1.isLt
    · apply Fin.ext
      change (OddCoverReserve.cell F16.shape (F16.idx z)).2.1 % 4 = z.2.val
      rw [(F16.idx_spec z hz).2]
      exact Nat.mod_eq_of_lt z.2.isLt
  have hm : coordinates18 (F16.idx z) ∈ F16.active := he.symm ▸ hz
  rw [cut18,dif_pos hm]
  exact he

def leafSite18 (r : Record) : Site F16 :=
  ⟨(decodeV16 47).1,(decodeV16 47).2.1,(decodeV16 47).2.2,
    (cut18 r.h).val,(cut18 r.l).val,(cut18 r.h).property,(cut18 r.l).property⟩

lemma same_leaf18 {D : Site F16} (hd : (D.row,D.col,D.bl) = decodeV16 47)
    {j i w : ℕ} {r : Record} {e : OddCoverReserve.Entry}
    (H : Chosen j (F16.idx D.cutX) (F16.idx D.cutY) i r e w) :
    SameSite r.stage D (leafSite18 r) := by
  change (D.row,D.col,D.bl) =
    ((leafSite18 r).row,(leafSite18 r).col,(leafSite18 r).bl) at hd
  simp only [Prod.mk.injEq] at hd
  refine ⟨hd.1,hd.2.1,hd.2.2,?_,?_⟩
  · intro hs
    change D.cutX = (cut18 r.h).val
    rcases H.hor with hx | hx
    · simp [Record.stage,hx] at hs
    · rw [hx,cut18_idx D.inX]
  · intro hs
    change D.cutY = (cut18 r.l).val
    rcases H.ver with hy | hy
    · unfold Record.stage at hs
      rw [if_pos hy] at hs
      split at hs <;> omega
    · rw [hy,cut18_idx D.inY]

def leafMark18 (r : Record) (k : ℕ) := decodeQ16 (if r.arity = 1 then r.i else k)

def leafOption18 (r : Record) (k : ℕ) :=
  if hidden18 r then none else some (leafMark18 r k)

lemma mark18_eq {r : Record} {p : Quad} (he : r.i = 280 ∨ r.i = (quadCode p).val)
    (h : hidden18 r ≠ true) :
    leafMark18 r (position r (quadCode p).val) = p := by
  by_cases ha : r.arity = 1
  · have hi := he.resolve_left (fun hi => h (by simp [hidden18,ha,hi]))
    simp only [leafMark18,ha,if_true,hi,quad_decode16]
  · simp only [leafMark18,position,if_neg ha,quad_decode16]

lemma ok_position18 {r : Record} {i : ℕ} (h : r.ok i = true) :
    r.ok (position r i) = true := by
  by_cases ha : r.arity = 1
  · simp only [Record.ok,ha,true_or,ratio_position] at h ⊢
    exact h
  · simpa only [position,if_neg ha] using h

/-- The price computation reads only the two scores from its rule.
Weights are supplied separately as the integer argument of priceTable. -/
def scores18 (x y : Grid → Fin 5) : Rule where
  w _ _ := 0
  nn _ _ := le_rfl
  le _ := by simp
  x := x
  y := y

lemma table_scores18 (W : Rule) (w : Weights16) :
    priceTable W w rates16 = priceTable (scores18 W.x W.y) w rates16 := by rfl

def columnRule18 (r : Record) :=
  scores18 (observed16 (decodeQ16 r.j))
    (if r.i = 280 then (fun _ => 0) else observed16 (decodeQ16 r.i))

def columnCap18 (r : Record) (e : OddCoverReserve.Entry) (k : ℕ) (t : Places) : Prop :=
  let a := entryAt18 (leafField r k).key
  let A := priceTable (columnRule18 r) (leafW e) rates16
  let M := massTable rates16 (used F16 (leafW e))
  billN (leafSite18 r) r.stage 12 9 (vertexCode t) A M (decodeQ16 r.j)
    (leafOption18 r k) ≤ cap a t

def ColumnCaps18 : Prop :=
  ∀ (r : Record) (e : OddCoverReserve.Entry) (w k : ℕ), ((r,e,w),k) ∈ columns18 →
    ∀ t : Places, columnCap18 r e k t

theorem leafCaps_of_columns18 (hc : ColumnCaps18) : LeafCaps := by
  intro D hd j _ p r e w H
  dsimp only
  intro a ha he t
  have hs := same_leaf18 hd H
  have hm := match_of_choice hd H
  let k := position r (quadCode p).val
  have hk := H.link.column18_mem (position_lt H.checked) (ok_position18 H.checked)
  have hb := hc r e w k hk t
  unfold columnCap18 at hb
  change a.info = leafField r k at he
  rw [← he,entryAt18_eq ha] at hb
  let W := selector16 r hm H.valid (decodeQ16 j) p
  have hw : scores18 W.x W.y = columnRule18 r := by
    change scores18 (observed16 (decodeQ16 j))
      (if r.i = 280 then (fun _ => 0) else observed16 p) = _
    unfold columnRule18
    rw [H.first]
    rcases H.extra with hi | hi
    · simp only [hi,if_true]
    · rw [hi,quad_decode16]
  rw [table_scores18 W,hw,same_bill18 hs]
  apply le_trans _ hb
  rw [H.first]
  unfold leafOption18
  split
  · exact billN_some_le_none18 ..
  · next hh => rw [show leafMark18 r k = p from mark18_eq H.extra hh]

end
end OddCoverVectors
#print axioms OddCoverVectors.leafCaps_of_columns18
