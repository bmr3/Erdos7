import Column19

/-! Equal discounted masses do not justify a merge onto an already
charged cell. These are exact failures of the ordinary two-cell
inequality on three actual continuation curves. -/
namespace OddCoverRows19
open OddCoverRows18 OddCoverSlots
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option Elab.async false

def loss (X : Curve) (L V : ℕ) :=
  X L + X (L+V+V) + 1 = X (L+V) + X (L+V)

theorem loss35 : loss (curve (.inr (false,0)) 35) 2 5 := by
  unfold loss
  decide +kernel

theorem loss77 : loss (curve (.inr (false,2)) 77) 3 1 := by
  unfold loss
  decide +kernel

theorem loss119 : loss (curve (.inr (false,0)) 119) 1 1 := by
  unfold loss
  decide +kernel

theorem unsafe_merge {X : Curve} {L V : ℕ} (h : loss X L V) (D : ℕ) :
    ¬ Pays X X L (L+V) V D := by
  intro hh
  have ht := hh.1
  unfold loss at h
  omega

theorem equal_mass_obstruction {a : ℕ} (ha : a = 35 ∨ a = 77 ∨ a = 119) :
    ∃ (r : Profile15) (L V : ℕ), L ≤ 3 ∧ 0 < V ∧ V ≤ 9 ∧
      ∀ D, ¬ Pays (curve r a) (curve r a) L (L+V) V D := by
  rcases ha with rfl|rfl|rfl
  · exact ⟨_,2,5,by decide,by decide,by decide,unsafe_merge loss35⟩
  · exact ⟨_,3,1,by decide,by decide,by decide,unsafe_merge loss77⟩
  · exact ⟨_,1,1,by decide,by decide,by decide,unsafe_merge loss119⟩

end
end OddCoverRows19
#print axioms OddCoverRows19.equal_mass_obstruction
