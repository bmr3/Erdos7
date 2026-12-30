import Canonical16
import Hard14

/-! Express the primary key lists in the shape, 7 and site numbering
used by the existing conditioned tables. -/
namespace OddCoverShape
open Finset OddCoverLive OddCoverMixed
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 9000

abbrev Form16 := Fin 2 × Row × Col
abbrev Id16 := ℕ × ℕ × ℕ
abbrev Located16 := (_t : Form16) × Key16

def formOf16 (s : ℕ) : Form16 :=
  if s = 0 then (0,2,0) else if s = 1 then (0,2,1) else if s = 2 then (1,0,0)
  else if s = 3 then (1,0,1) else if s = 4 then (1,2,1) else (0,0,1)

def formCode16 (t : Form16) := shapeNo t.1 t.2.1 t.2.2

theorem decode16 : ∀ t ∈ forms, formOf16 (formCode16 t) = t := by decide +kernel

theorem encode16 : ∀ i : Fin 6, formOf16 i.val ∈ forms ∧ formCode16 (formOf16 i.val) = i.val :=
  by decide +kernel

def id16 (t : Form16) (x : Key16) : Id16 :=
  (formCode16 t,(quadCode x.2).val,(vertexCode x.1).val)

def label16 (u : Located16) : Id16 := id16 u.1 u.2
def table16 (t : Form16) : Finset Key16 := (keys16 t.1 t.2.1 t.2.2).toFinset
def labels16 := (forms.sigma (α:=fun _ => Key16) table16).image label16

theorem labels16_mem {t : Form16} {x : Key16}
    (ht : t ∈ forms) (hx : x ∈ keys16 t.1 t.2.1 t.2.2) : id16 t x ∈ labels16 :=
  mem_image.mpr ⟨⟨t,x⟩,mem_sigma.mpr ⟨ht,List.mem_toFinset.mpr hx⟩,rfl⟩

theorem labels16_card : labels16.card = 40698 := by
  unfold labels16
  have hi : Set.InjOn label16 ↑(forms.sigma (α:=fun _ => Key16) table16) := by
    rintro ⟨t,v,j⟩ ht ⟨s,w,i⟩ hs he
    simp only [Finset.mem_coe,mem_sigma] at ht hs
    have et : t ∈ forms := ht.1
    have es : s ∈ forms := hs.1
    simp only [label16,id16,Prod.mk.injEq] at he
    have e : t = s := (decode16 t et).symm.trans
      ((congrArg formOf16 he.1).trans (decode16 s es))
    have ej : j = i := quadCode.injective (Fin.ext he.2.1)
    have ev : v = w := vertexCode.injective (Fin.ext he.2.2)
    subst s i w
    rfl
  rw [card_image_iff.mpr hi,card_sigma]
  simp only [table16,List.toFinset_card_of_nodup (keys16_nodup ..)]
  exact all_count16

def decodeV16 (n : ℕ) : Row × VertY :=
  (⟨n / 28 % 5,by omega⟩, ⟨n / 7 % 4,by omega⟩, ⟨n % 7,by omega⟩)

def decodeQ16 (n : ℕ) : Quad := (⟨n / 140 % 2,by omega⟩,decodeV16 n)

lemma vcode16 (n : ℕ) (h : n < 140) : (vertexCode (decodeV16 n)).val = n := by
  rw [decodeV16,vertexCode_val]
  dsimp only
  omega

lemma qcode16 (n : ℕ) (h : n < 280) : (quadCode (decodeQ16 n)).val = n := by
  rw [decodeQ16,decodeV16,quadCode_val]
  dsimp only
  omega

def eligible16 (k : Id16) : Bool :=
  let t := formOf16 k.1
  let j := decodeQ16 k.2.1
  let v := decodeV16 k.2.2
  decide (k.1 < 6 ∧ k.2.1 < 280 ∧ k.2.2 < 140) &&
    (rowOK16 t.2.1 j.2.1 v.1 && colOK16 t.1 t.2.2 j.2.2 v.2)

theorem eligible16_mem (k : Id16) (h : eligible16 k = true) : k ∈ labels16 := by
  simp only [eligible16,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hs,hj,hv⟩,hr,hc⟩ := h
  let s := formOf16 k.1
  obtain ⟨ha,hb⟩ := encode16 ⟨k.1,hs⟩
  let F := canonicalFrame s.1 s.2.1 s.2.2 ha
  have hh : id16 s (decodeV16 k.2.2,decodeQ16 k.2.1) = k :=
    Prod.ext hb (Prod.ext (qcode16 _ hj) (vcode16 _ hv))
  exact hh ▸ labels16_mem ha ((keys16_mem F _ _).mpr ⟨hr,hc⟩)

end
end OddCoverShape
#print axioms OddCoverShape.labels16_card
#print axioms OddCoverShape.eligible16_mem
