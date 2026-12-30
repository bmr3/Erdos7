import Masks16
/-! The Cartesian product of the retained pairs gives explicit shape
lists. The count uses their lengths, without evaluating 235,200 keys. -/
namespace OddCoverShape
open Finset OddCoverLive OddCoverMixed
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 16000

def rowPairs16 (r : Row) : List (Row × Row) :=
  (List.finRange 5 ×ˢ List.finRange 5).filter fun z => rowOK16 r z.1 z.2

def ys16 : List VertY := List.finRange 4 ×ˢ List.finRange 7

def colPairs16 (b : Fin 2) (c : Col) : List (VertY × VertY) :=
  (ys16 ×ˢ ys16).filter fun z => colOK16 b c z.1 z.2

abbrev Packed16 := Fin 2 × (Row × Row) × (VertY × VertY)
abbrev Key16 := (Row × VertY) × Quad

def unpack16 : Packed16 ≃ Key16 where
  toFun x := ((x.2.1.2,x.2.2.2),x.1,x.2.1.1,x.2.2.1)
  invFun x := (x.2.1,(x.2.2.1,x.1.1),x.2.2.2,x.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

def keys16 (b : Fin 2) (r : Row) (c : Col) : List Key16 :=
  (List.finRange 2 ×ˢ rowPairs16 r ×ˢ colPairs16 b c).map unpack16

theorem keys16_nodup (b : Fin 2) (r : Row) (c : Col) :
    (keys16 b r c).Nodup := by
  have h : ys16.Nodup := (List.nodup_finRange _).product (List.nodup_finRange _)
  exact List.Nodup.map unpack16.injective ((List.nodup_finRange _).product
    ((((List.nodup_finRange _).product (List.nodup_finRange _)).filter _).product
      ((h.product h).filter _)))

theorem keys16_mem (F : Frame) (v : Row × VertY) (j : Quad) :
    (v,j) ∈ keys16 F.b F.r F.c ↔ Canon16 F v j := by
  rw [keys16,List.mem_map]
  constructor
  · rintro ⟨x,hx,he⟩
    have he' := unpack16.injective (he.trans (unpack16.apply_symm_apply _).symm)
    subst x
    change (_,(_,_),(_,_)) ∈ _ at hx
    simp only [List.mem_product,List.mem_finRange,true_and,rowPairs16,colPairs16,
      List.mem_filter] at hx
    exact ⟨hx.1,hx.2.2⟩
  · rintro ⟨hr,hc⟩
    have hy (y : VertY) : y ∈ ys16 :=
      List.mem_product.mpr ⟨List.mem_finRange _,List.mem_finRange _⟩
    refine ⟨(j.1,(j.2.1,v.1),j.2.2,v.2),?_,rfl⟩
    simp [List.mem_product,List.mem_finRange,rowPairs16,colPairs16,hr,hc,hy]

theorem in_keys16 (F : Frame) (v : Row × VertY) (j : Quad) :
    ∃ T : Reorder F, (T.v16 v,T.q16 j) ∈ keys16 F.b F.r F.c := by
  obtain ⟨T,ht⟩ := representative16 F v j
  exact ⟨T,(keys16_mem ..).mpr ht⟩

theorem row_count16 : ∀ r, (r = 0 ∨ r = 2) →
    (rowPairs16 r).length = if r = 0 then 10 else 11 := by decide +kernel

theorem col_count16 : ∀ b c, (c = 0 ∨ c = 1) →
    (colPairs16 b c).length = if c = 0 then 149 else 410 := by decide +kernel

def shapeCount16 (r : Row) (c : Col) :=
  2 * ((if r = 0 then 10 else 11) * (if c = 0 then 149 else 410))

theorem key_count16 (b : Fin 2) (r : Row) (c : Col) (ha : (b,r,c) ∈ forms) :
    (keys16 b r c).length = shapeCount16 r c := by
  obtain ⟨hr,hc⟩ := form16 _ _ _ ha
  simp only [keys16,List.length_map,List.length_product,List.length_finRange,
    row_count16 r hr,col_count16 b c hc,shapeCount16]

theorem all_count16 :
    (∑ t ∈ forms, (keys16 t.1 t.2.1 t.2.2).length) = 40698 := by
  let f (t : Fin 2 × Row × Col) := (keys16 t.1 t.2.1 t.2.2).length
  let g (t : Fin 2 × Row × Col) := shapeCount16 t.2.1 t.2.2
  have h : ∀ t ∈ forms, f t = g t :=
    fun t ht => key_count16 t.1 t.2.1 t.2.2 ht
  have hsum : (∑ t ∈ forms, f t) = (∑ t ∈ forms, g t) :=
    sum_congr (s₁:=forms) (s₂:=forms) (f:=f) (g:=g) rfl h
  have num : (∑ t ∈ forms, shapeCount16 t.2.1 t.2.2) = 40698 := by decide +kernel
  exact hsum.trans num

end
end OddCoverShape
#print axioms OddCoverShape.in_keys16
#print axioms OddCoverShape.keys16_nodup
#print axioms OddCoverShape.all_count16
