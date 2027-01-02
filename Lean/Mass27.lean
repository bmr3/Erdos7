import InvoicesDefs27

/-! Identify all active cell indices, used knobs and the source of the
historical tail mass before applying any spatial bill comparison. -/
namespace OddCoverIntegration27
open Finset OddCoverShape OddCoverGroups OddCoverSlots OddCoverCoarse OddCoverInteger
open OddCoverSummary OddCoverBridge26
open scoped Classical
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 40000
set_option Elab.async false

lemma index_eq (F : Frame) {z : Grid} (hz : z ∈ F.active) :
    OddCoverTail26.index F.shape z = F.idx z := by
  have chk : ∀ b r c, (b,r,c) ∈ forms → ∀ z ∈ cells b r c,
      OddCoverTail26.index (shapeNo b r c) z = indexNo b r c z :=
    by decide +kernel
  exact chk F.b F.r F.c F.form z hz

lemma active_image (F : Frame) :
    F.active.image F.idx = range (OddCoverReserve.size F.shape) := by
  apply eq_of_subset_of_card_le
  · exact image_subset_iff.mpr fun z hz => mem_range.mpr (F.idx_spec z hz).1
  · rw [card_range,card_image_of_injOn (fun _ hz _ hw => F.idx_inj hz hw)]
    exact (size_match _ _ _ F.form).ge

lemma knobs_eq (F : Frame) (e : OddCoverReserve.Entry) (w : Weights16)
    (he : e.shape = F.shape) (hw : ∀ z ∈ F.active, ∀ k, w z k = e.w (F.idx z) k.val)
    (k : Fin 3) : k ∈ OddCoverVectors.used F w ↔ OddCoverTail26.used e k = true := by
  simp only [OddCoverVectors.used,mem_filter,mem_univ,true_and,OddCoverTail26.used,
    List.any_eq_true,List.mem_range,bne_iff_ne,he]
  constructor
  · rintro ⟨z,hz,h⟩
    rw [hw z hz k] at h
    exact ⟨_,(F.idx_spec z hz).1,h⟩
  · rintro ⟨i,hi,h⟩
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ((active_image F).symm ▸
      (mem_range.mpr hi : i ∈ range (OddCoverReserve.size F.shape)))
    exact ⟨z,hz,by rw [hw z hz k]; exact h⟩

lemma slope_eq (k : Fin 3) :
    OddCoverTail26.slope k = firstRate false k + firstRate true k +
      ∑ r : Profile15, ∑ i : Fin 16, (rates16 r k false i + rates16 r k true i) := by
  have tags : OddCoverSum21.tags.map Prod.fst =
      (List.finRange 39).map OddCoverTail26.tag := by decide +kernel
  have tagged := congrArg (List.map (OddCoverTail26.laneMass k)) tags
  simp only [List.map_map,Function.comp_def] at tagged
  unfold OddCoverTail26.slope
  rw [tagged,← all_profiles]
  simp only [OddCoverTail26.laneMass,sum_range26,later_rate]
  rfl

lemma mass_eq (F : Frame) (e : OddCoverReserve.Entry) (w : Weights16)
    (he : e.shape = F.shape) (hw : ∀ z ∈ F.active, ∀ k, w z k = e.w (F.idx z) k.val) :
    massTable rates16 (OddCoverVectors.used F w) =
    OddCoverTail26.totalMass e OddCoverTail26.slope := by
  have hu : OddCoverVectors.used F w =
      univ.filter fun k => OddCoverTail26.used e k := by
    ext k
    simp only [mem_filter,mem_univ,true_and]
    exact knobs_eq F e w he hw k
  rw [OddCoverTail26.totalMass,sum_range26,← sum_filter,← hu]
  unfold massTable firstMass Rates.bound
  rw [sum_comm (s := univ),← sum_add_distrib,← sum_add_distrib]
  exact sum_congr rfl fun k _ => (slope_eq k).symm

theorem tail_eq (F : Frame) (e : OddCoverReserve.Entry) (w : Weights16)
    (he : e.shape = F.shape) (hw : ∀ z ∈ F.active, ∀ k, w z k = e.w (F.idx z) k.val) :
    tailBill F.active.card 12 9 (massTable rates16 (OddCoverVectors.used F w)) =
      OddCoverTail26.tail e := by
  have hn : F.active.card = OddCoverTail26.OddCoverReserve.size e.shape := by
    rw [he]
    exact size_match _ _ _ F.form
  rw [hn,mass_eq F e w he hw]
  rfl

end
end OddCoverIntegration27
#print axioms OddCoverIntegration27.tail_eq
