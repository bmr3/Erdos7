import Six18
/-! Compare two ordinary costs and the same sum with the larger
of the two possible extra charges. -/
namespace OddCoverRows19
open OddCoverRows18
noncomputable section
set_option maxHeartbeats 2000000

def Pays (X Y : Curve) (L M T D : ℕ) :=
  X (L+T)+Y M ≤ X L+Y (M+T) ∧
  X (L+T)+Y M+max (inc X (L+T) D) (inc Y M D) ≤
    X L+Y (M+T)+max (inc X L D) (inc Y (M+T) D)

theorem pays_of_inc {X Y : Curve} {L M : ℕ} (T D : ℕ)
    (hx : Monotone X) (hy : Monotone Y)
    (h : ∀ m, M ≤ m → ∀ t, inc X L t ≤ inc Y m t) : Pays X Y L M T D := by
  have h1 := h M le_rfl T
  have h2 := h M le_rfl (T+D)
  have h3 := h (M+D) (Nat.le_add_right ..) T
  have a := hx (Nat.le_add_right L T)
  have b := hy (Nat.le_add_right M T)
  have c := hx (Nat.le_add_right (L+T) D)
  have d := hy (Nat.le_add_right (M+T) D)
  have e := hy (Nat.le_add_right M D)
  have f := hy (Nat.le_add_right (M+D) T)
  simp only [Pays,inc,← Nat.add_assoc,show M+D+T = M+T+D by omega] at *
  omega

theorem scaled_pays {X Y : Curve} {L M T D : ℕ} (s : ℕ) (h : Pays X Y L M T D) :
    Pays (fun n => s * X n) (fun n => s * Y n) L M T D := by
  have he (i j : ℕ) : max (s*i) (s*j) = s * max i j := by
    rcases le_total i j with h|h
    · rw [max_eq_right h,max_eq_right (Nat.mul_le_mul_left _ h)]
    · rw [max_eq_left h,max_eq_left (Nat.mul_le_mul_left _ h)]
  simp only [Pays,inc,← Nat.mul_sub,he,← Nat.mul_add]
  exact ⟨Nat.mul_le_mul_left _ h.1,Nat.mul_le_mul_left _ h.2⟩

end
end OddCoverRows19
#print axioms OddCoverRows19.pays_of_inc
