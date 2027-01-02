import DiscountGap27
namespace Later27
open OddCoverShape OddCoverGroups OddCoverSymmetry25 OddCoverLater25
open OddCoverTotals25 OddCoverPacked OddCoverTail26 OddCoverTail26.OddCoverReserve
noncomputable section
set_option maxHeartbeats 16000000
set_option maxRecDepth 45000
set_option Elab.async false

def segment (w : ℕ) (a : Row) := (w >>> (64*(28*a.val))) % (2^(64*28))

theorem segment_bits (w : ℕ) (a : Row) (k : ℕ) (hk : k < 28) :
    slot (segment w a) k = slot w (28*a.val+k) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [bit,bit,segment,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  by_cases h : i < 64
  · have hx : 64*k+i < 64*28 := by omega
    simp only [h,hx,decide_true,Bool.true_and]
    rw [show 64*(28*a.val)+(64*k+i) = 64*(28*a.val+k)+i by omega]
  · simp [h]

def rowSlice (r : Certificate) (a b : Row) :=
  (r.peak :: r.parts).all fun w => segment w a == segment w b

theorem row_slot {w : ℕ} {a b : Row} (h : segment w a = segment w b)
    (k : ℕ) (hk : k < 28) :
    slot (clean w) (28*a.val+k) = slot (clean w) (28*b.val+k) := by
  have ha := mask_slots ⟨28*a.val+k, by omega⟩
  have hb := mask_slots ⟨28*b.val+k, by omega⟩
  change slot (ones 140 * W) (28*a.val+k) = W at ha
  change slot (ones 140 * W) (28*b.val+k) = W at hb
  rw [clean,da,da,ha,hb,← segment_bits w a k hk,← segment_bits w b k hk,h]

def fixes (a b r : Row) := (a != r) && (b != r)

theorem swap_fixes {a b r : Row} (h : fixes a b r = true) : Equiv.swap a b r = r := by
  simp only [fixes,Bool.and_eq_true,bne_iff_ne] at h
  exact Equiv.swap_apply_of_ne_of_ne (Ne.symm h.1) (Ne.symm h.2)

def baseOK (s : ℕ) (a b : Row) :=
  branch a == branch b && fixes a b (frame16 s).r

theorem swap_side {s : ℕ} {a b : Row} (h : baseOK s a b = true) (i : Row) :
    branch (Equiv.swap a b i) = branch i := by
  have he := h
  simp only [baseOK,Bool.and_eq_true,beq_iff_eq] at he
  replace he := he.1
  by_cases ha : i = a
  · rw [ha,Equiv.swap_apply_left,he]
  by_cases hb : i = b
  · rw [hb,Equiv.swap_apply_right,he]
  rw [Equiv.swap_apply_of_ne_of_ne ha hb]

theorem swap_present {s : ℕ} {a b : Row} (h : baseOK s a b = true) (i : Row) (c : Col) :
    present (frame16 s) (Equiv.swap a b i) c ↔ present (frame16 s) i c := by
  have hh := h
  simp only [baseOK,Bool.and_eq_true] at hh
  have hf := swap_fixes hh.2
  have he : Equiv.swap a b i = (frame16 s).r ↔ i = (frame16 s).r :=
    Iff.trans (by rw [hf] : Equiv.swap a b i = (frame16 s).r ↔
         Equiv.swap a b i = Equiv.swap a b (frame16 s).r) (Equiv.apply_eq_iff_eq ..)
  simp only [present,swap_side h,ne_eq,Prod.mk.injEq,he]

def swapAction {s : ℕ} {a b : Row} (h : baseOK s a b = true) : Action (560*s) where
  rows := Equiv.swap a b
  cols := .refl _
  blocks := .refl _
  side := swap_side h
  active := by
    intro i c
    rw [show 560*s/560 = s by omega,← present_iff,← present_iff]
    exact swap_present h i c
  block := by
    intro i c _
    simp only [Frame.block,swap_side h,Equiv.refl_apply]
  mass := by
    intro i c
    simp only [OddCoverRows18.mass,show 560*s/560 = s by omega,Equiv.refl_apply]
    have hp := swap_present h i c
    unfold present at hp
    simp only [hp,cut18,show 560*s%2 = 0 by omega,if_true]

end
end Later27
#print axioms Later27.swapAction
