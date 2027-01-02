import Prune26

namespace CommonCorner26
open OddCoverReplay24 OddCoverReplay25 OddCoverShape OddCoverGroups OddCoverInteger
open OddCoverRows18 OddCoverSymmetry25 Local25 Finset
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option Elab.async false

theorem halves : ∀ j : Fin 280,
      digit lowWord j.val = (if j.val < 140 then 1 else 0) ∧
      digit highWord j.val = (if j.val < 140 then 0 else 1) := by decide +kernel

lemma off_removed (bad : List ℕ) {j : ℕ} (hj : j ∉ bad) :
    digit (removed bad) j = 0 := by
  by_contra h
  obtain ⟨r,hr,he⟩ := hasRoute _ _ h
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hr
  change k = j at he
  exact hj (he ▸ hk)

theorem over_sound {e : Entry} {a b : ℕ} {bad : List ℕ}
    (he0 : e.aux < 140) (h : over e a b bad = true) (q : Quad) (hbad : quadIndex q ∉ bad) :
    piece e.amounts (quadIndex q) 0 + (if q.1.val = 0 then a else b) ≤ room e := by
  simp only [over, Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨ha,hb⟩,hl⟩ := h
  have hd : Fits lowWord 1 := by
    intro j hj
    have h₀ : digit lowWord j = if j < 140 then 1 else 0 := (halves ⟨j,hj⟩).1
    rw [h₀]; split <;> decide
  have hd' : Fits highWord 1 := by
    intro j hj
    have h₀ : digit highWord j = if j < 140 then 0 else 1 := (halves ⟨j,hj⟩).2
    rw [h₀]; split <;> decide
  obtain ⟨h₁,h₂⟩ := fits_mul hd ha (by decide)
  obtain ⟨h₃,h₄⟩ := fits_mul hd' hb (by decide)
  obtain ⟨h₅,h₆⟩ := fits_add h₁ h₃ (by decide)
  have hc : Fits (corner e) W := fun j hj => clean_ok _ j hj
  obtain ⟨h₇,h₈⟩ := fits_add hc h₅ (by decide)
  have hh : Fits (corner e + (a*lowWord + b*highWord)) (20*K) :=
    fun j hj => (h₇ j hj).trans (by decide)
  have hi := quadIndex_lt q
  have he := (lim_sound hh hl).2 _ hi
  have hroom : room e ≤ W := by
    unfold room allowance
    exact clean_ok _ _ (by omega)
  have hL : digit lowWord (quadIndex q) = if quadIndex q < 140 then 1 else 0 :=
    (halves ⟨_,hi⟩).1
  have hR : digit highWord (quadIndex q) = if quadIndex q < 140 then 0 else 1 :=
    (halves ⟨_,hi⟩).2
  have hb0 : quadIndex q < 140 ↔ q.1.val = 0 := by unfold quadIndex; omega
  rw [dor,off_removed bad hbad,Nat.or_zero,broadcast _ _ hroom hi,
      h₈ _ hi,h₆ _ hi,h₂ _ hi,h₄ _ hi,hL,hR] at he
  simp only [hb0] at he
  change digit (corner e) (quadIndex q) + _ ≤ _
  by_cases hq : q.1.val = 0
  · simp only [if_pos hq,Nat.mul_one,Nat.mul_zero,Nat.add_zero] at he ⊢
    omega
  · simp only [if_neg hq,Nat.mul_one,Nat.mul_zero,Nat.zero_add] at he ⊢
    omega
end
end CommonCorner26
#print axioms CommonCorner26.over_sound
