import Read17
import Scalar14

/-! The intermediate treatment uses weight 1000 at the central knob.
Recompute the reserve directly from the shape and the first vertex. -/
namespace OddCoverVectors
open OddCoverReserve
set_option maxHeartbeats 5600000
set_option maxRecDepth 25000
set_option Elab.async false

def midEntry (k : Nat) : OddCoverReserve.Entry :=
  ⟨k/39200,k/140%280,k%140,17,17,280,0xfa000003e800000fa000003e800000fa000003e800000fa000003e800000fa000003e800000fa000003e800000fa000003e800000fa000003e800000fa000⟩

def spreadFunds : Nat → Nat → Nat
  | 0,_ => 0
  | n+1,p => (p%OddCoverPacked.B)*281474976710656 +
      1208925819614629174706176 * spreadFunds n (p/OddCoverPacked.B)

def midWord (a : Entry) := spreadFunds 140 (funds a.packed)

def midCheck (a : Entry) :=
  compact (midEntry a.info.key) (midWord a) &&
    loadFunds 140 (midWord a) == funds a.packed

theorem midWeights (k : Nat) {s : Nat} (hs : s < 17) : (midEntry k).weight s = 1000 := by
  have h : ((List.range 17).all fun i => (midEntry 0).weight i == 1000) = true := by
    decide +kernel
  exact eq_of_beq (List.all_eq_true.mp h s (List.mem_range.mpr hs))

theorem mid_funds : vectorMiddle.all midCheck = true := by decide +kernel

attribute [local irreducible] vectorMiddle

theorem middle_read {a : Entry} (ha : a ∈ vectorMiddle) :
    (midEntry a.info.key).shape < 6 ∧ Valid (midEntry a.info.key) (midWord a) ∧
      ∀ i : Fin 140, OddCoverPacked.slot (funds a.packed) i.val =
        OddCoverWords.funds (OddCoverWords.readAt i.val (midWord a)) := by
  have h := List.all_eq_true.mp mid_funds _ ha
  simp only [midCheck,compact,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hh,hl⟩,_⟩,hc⟩,_⟩,_⟩,hw⟩,he⟩,hr⟩ := h
  exact ⟨hc,unpack hc hh hl (weights_sound hw) he,fun i => by rw [← hr,readFunds i.isLt]⟩

end OddCoverVectors
#print axioms OddCoverVectors.middle_read
