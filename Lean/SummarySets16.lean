import SummarySound16

/-! Identify each stream with the corresponding regime, using checked
membership, strict order and the independently proved regime sizes. -/
namespace OddCoverSummary
open Finset OddCoverShape OddCoverReserve
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000
attribute [local irreducible] hardKeys ordinary middleList16 labels16 hard16
  middle16 OddCoverShape.coarse16 ordinary16 pendingBit separator16 eligible16

variable {ws : List ℕ} {n tag lo hi : ℕ}

def addresses (xs : List ℕ) : Finset Id16 := (xs.map idx).toFinset

lemma address_mem {x : Id16} :
    x ∈ addresses ws ↔ ∃ w ∈ ws, idx w = x := by
  rw [addresses,List.mem_toFinset,List.mem_map]

lemma Valid.card (h : Valid tag n lo hi ws) : (addresses ws).card = n := by
  rw [addresses,List.toFinset_card_of_nodup h.nodup,List.length_map,h.length]

lemma Valid.info (h : Valid tag n lo hi ws) {w : ℕ} (hw : w ∈ ws) :
    ceiling w ≤ 999999980 ∧ (tag = 0 ∨ 800000 ≤ fund w) ∧
      idx w ∈ labels16 ∧ marked tag (idx w) = true := by
  have he := (h.check _ hw).2.2
  simp only [accepted,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at he
  exact ⟨he.1.1.1,he.1.1.2,eligible16_mem _ he.1.2,he.2⟩

lemma Valid.member (h : Valid tag n lo hi ws) {x : Id16} (hx : x ∈ addresses ws) :
    x ∈ labels16 ∧ marked tag x = true := by
  obtain ⟨w,hw,rfl⟩ := address_mem.mp hx
  exact (h.info hw).2.2

lemma coarse_identity (h : Valid 0 38586 lo hi ws)
    (hh : hardKeys.all pendingBit = true) (hm : middleList16.all pendingBit = true) :
    addresses ws = OddCoverShape.coarse16 := by
  refine eq_of_subset_of_card_le ?_ (by rw [coarse_card16,h.card])
  intro x hx
  obtain ⟨hl,hx'⟩ := h.member hx
  have hp : pendingBit x = false := by simpa [marked] using hx'
  rw [OddCoverShape.coarse16]
  refine mem_sdiff.mpr ⟨hl,fun hs => ?_⟩
  have hyes : pendingBit x = true := by
    rcases mem_union.mp hs with ha|ha
    · rw [hard16] at ha
      exact List.all_eq_true.mp hh x (List.mem_toFinset.mp ha)
    · rw [middle16] at ha
      exact List.all_eq_true.mp hm x (List.mem_toFinset.mp ha)
  exact Bool.false_ne_true (hp.symm.trans hyes)

lemma pending_identity {xs : List ℕ} {a b : ℕ} (hc : Valid 0 38586 a b xs)
    (hs : addresses xs = OddCoverShape.coarse16) {x : Id16}
    (hx : x ∈ labels16) (hp : pendingBit x = true) :
    x ∈ hard16 ∪ middle16 := by
  rw [partition16] at hx
  rcases mem_union.mp hx with ha|ha
  · rw [← hs] at ha
    have h := (hc.member ha).2
    simp [marked,hp] at h
  · exact ha

lemma middle_identity {xs : List ℕ} {a b : ℕ} (hc : Valid 0 38586 a b xs)
    (hs : addresses xs = OddCoverShape.coarse16) (h : Valid 1 209 lo hi ws) :
    addresses ws = middle16 := by
  refine eq_of_subset_of_card_le ?_ (by rw [middle_card16,h.card])
  intro x hx
  obtain ⟨hl,hk⟩ := h.member hx
  have hm : pendingBit x = true ∧ separator16 x = true := by simpa [marked] using hk
  rcases mem_union.mp (pending_identity hc hs hl hm.1) with ha|ha
  · exact False.elim (Bool.false_ne_true ((hard_member16 x ha).2.symm.trans hm.2))
  · exact ha

lemma ordinary_identity {xs : List ℕ} {a b : ℕ} (hc : Valid 0 38586 a b xs)
    (hs : addresses xs = OddCoverShape.coarse16) (h : Valid 2 1900 lo hi ws) :
    addresses ws = ordinary16 := by
  refine eq_of_subset_of_card_le ?_ (by rw [ordinary_card16,h.card])
  intro x hx
  obtain ⟨hl,hk⟩ := h.member hx
  simp only [marked,show ¬2=0 by decide,show ¬2=1 by decide,if_false,
    Bool.and_eq_true,Bool.not_eq_true'] at hk
  rcases mem_union.mp (pending_identity hc hs hl hk.1.1) with ha|ha
  · rw [hard_split16] at ha
    rcases mem_union.mp ha with hb|hb
    · simp only [special16,mem_insert,mem_singleton] at hb
      rcases hb with rfl|rfl|rfl <;> simp at hk
    · exact hb
  · exact False.elim (Bool.false_ne_true (hk.1.2.symm.trans (middle_member16 x ha).2))

end OddCoverSummary
#print axioms OddCoverSummary.coarse_identity
#print axioms OddCoverSummary.middle_identity
#print axioms OddCoverSummary.ordinary_identity
