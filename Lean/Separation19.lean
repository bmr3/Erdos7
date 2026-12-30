import Init

/-! Compare two increments of rounded hinge sums. The starting sums
may be unrelated. With a zero increment in the discounted component
there is no rounding error. Otherwise a gap between the multipliers
or the relative factor four absorbs the two endpoint errors. -/
namespace OddCoverRows19

def value (a A B : Nat) :=
  ((A*a + B*154)*1000 + 154*1000 - 1)/(154*1000)

def delta (a A B X Y : Nat) :=
  value a (A+X) (B+Y) - value a A B

theorem delta_zero (a A B Y : Nat) : delta a A B 0 Y = Y := by
  unfold delta value
  simp only [Nat.add_zero]
  omega

theorem delta_bounds (a A B X Y : Nat) :
    delta a A B X Y * 154 < X*a + Y*154 + 154 ∧
    X*a + Y*154 < delta a A B X Y * 154 + 154 := by
  unfold delta value
  rw [Nat.add_mul A X a]
  omega

theorem sep (a b d A B C D X Y Z W : Nat) (ha : 35 ≤ a) (_hb : b ≤ 154)
    (hab : a ≤ b) (hd : d = 1 ∨ d = 4) (hs : a+35 ≤ b ∨ d = 4)
    (hx : X ≤ Z) (hy : Y ≤ W) (hz : Z = 0 ∨ 9 ≤ Z) :
    delta a A B X Y ≤ d * delta b C D Z W := by
  rcases hz with hz|hz
  · have h : X = 0 := by omega
    rw [h,hz,delta_zero,delta_zero]
    rcases hd with rfl|rfl <;> omega
  have hx' := Nat.mul_le_mul_right a hx
  have hu := (delta_bounds a A B X Y).1
  have hl := (delta_bounds b C D Z W).2
  rcases hd with rfl|rfl
  · have h := Nat.mul_le_mul_left Z (show a+35 ≤ b by omega)
    rw [Nat.mul_add] at h
    omega
  · have h := Nat.mul_le_mul_left Z hab
    have hm := Nat.mul_le_mul_left Z ha
    omega

end OddCoverRows19
#print axioms OddCoverRows19.sep
