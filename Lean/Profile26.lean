import ProfileDefs26

/-! Align the actual Profile15 labels and 140-word FinalSum21 ledger
with the 39 slots of the packed price checker. -/
namespace OddCoverBridge26
open OddCoverShape OddCoverSlots OddCoverRows18 OddCoverPacked OddCoverInteger
open OddCoverReplay24 OddCoverReplay25 OddCoverSymmetry25 Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 14000000
set_option maxRecDepth 40000
set_option Elab.async false
attribute [local irreducible] OddCoverSum21.select OddCoverBatch21.price

def code (r : Profile15) := OddCoverSum21.tag r

theorem on_plan {g w : ℕ} {r : Profile15} (h : (g,w) ∈ plans19 r) : required (code r) g :=
  ⟨fixed18 r,List.mem_of_getElem? (OddCoverBatch21.ledger_lane r),
    List.mem_map.mpr ⟨(g,w),h,rfl⟩⟩

lemma lookup : ∀ i : Fin 39, (OddCoverSum21.tags.map Prod.fst).idxOf
    ((OddCoverSum21.tags[i.val]?).getD (0,false)).1 = i.val := by decide +kernel

theorem plane_eq (r : Profile15) : plane (code r) = OddCoverBatch21.tag r := by
  have h := lookup ⟨_,OddCoverBatch21.tag_lt r⟩
  simp only [OddCoverBatch21.ledger_lane, Option.getD_some] at h
  exact h

def slotIndex (r : Profile15) : Fin 39 := ⟨_,OddCoverBatch21.tag_lt r⟩
theorem source (r : Profile15) : OddCoverReplay25.curve (code r) = lane (slotIndex r) := by
  funext a n
  simp only [OddCoverReplay25.curve,plane_eq,lane,slotIndex]

lemma short (v : ↥lightTags) : tagMask v.val < 128 := by
  obtain ⟨p,_,h⟩ := mem_image.mp v.property
  rw [← h, tagMask_eq]
  exact (show ∀ p, pairMask p < 128 by decide +kernel) p

lemma code_inj : Function.Injective code := by
  rintro (v|t) (v'|t') h
  · obtain ⟨p,hp,he⟩ := mem_image.mp v.property
    obtain ⟨q,hq,hf⟩ := mem_image.mp v'.property
    change tagMask v.val = tagMask v'.val at h
    rw [← he,← hf,tagMask_eq,tagMask_eq] at h
    have eq : ∀ p q, p ∈ lightPairs → q ∈ lightPairs → pairMask p = pairMask q → p = q :=
      by decide +kernel
    rw [eq p q hp hq h] at he
    exact congrArg Sum.inl (Subtype.ext (he.symm.trans hf))
  · change tagMask v.val = 128 + 6*t'.1.toNat + t'.2.val at h
    have := short v
    omega
  · change 128 + 6*t.1.toNat + t.2.val = tagMask v'.val at h
    have := short v'
    omega
  · change 128 + 6*t.1.toNat + t.2.val = 128 + 6*t'.1.toNat + t'.2.val at h
    obtain ⟨b,i⟩ := t
    obtain ⟨b',i'⟩ := t'
    cases b <;> cases b' <;> simp [Bool.toNat] at h ⊢ <;> omega

def ledger (r : Profile15) (g : ℕ) (p : Places) :=
  slot (OddCoverSum21.protect (OddCoverSum21.word (code r) g)) (address p)

theorem ledger_eq (r : Profile15) (g : ℕ) (p : Places) :
    ledger r g p = allowance (code r) g (address p) := by
  let a := address p
  have ha := address_lt p
  have eq : ∀ i : Fin 140, digit (fill (2^32-1)) i.val &&& digit (fill (2^37-1)) i.val =
      digit (ones 280 * W) i.val := by decide +kernel
  change digit (OddCoverSum21.protect (OddCoverSum21.word (code r) g)) a = _
  unfold OddCoverSum21.protect OddCoverSum21.word allowance clean
  rw [da,da,da,Nat.and_assoc,eq ⟨_,ha⟩]

end
end OddCoverBridge26
#print axioms OddCoverBridge26.ledger_eq
#print axioms OddCoverBridge26.source
#print axioms OddCoverBridge26.code_inj
