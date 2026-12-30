import PartPos15

/-! The residual mass only sees hinges 1 through 6. At its endpoint
there must have been at least three available slots. -/
namespace OddCoverSlots
open Finset OddCoverLive OddCoverAnalytic OddCoverGroups OddCoverShape OddCoverMixed
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500

def heavy (qs : List Digit) (s : ℕ) :=
  dormant qs ∨ 3 ≤ s + ((normDigits qs).map Digit.e).sum

lemma still_heavy (q : Digit) (qs : List Digit) (s : ℕ)
    (h : heavy (q::qs) s) : heavy qs (s+q.e) := by
  by_cases hd : dormant qs
  · exact Or.inl hd
  rcases h with h|h
  · exact (hd ((dormant_cons ..).mp h).2).elim
  simp only [normDigits,hd,false_and,if_false,List.map_cons,List.sum_cons] at h
  exact Or.inr (by omega)

lemma zeros_sum {qs : List Digit} (h : dormant qs) : (qs.map Digit.e).sum = 0 := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    obtain ⟨he,hr⟩ := (dormant_cons ..).mp h
    simp [he,ih hr]

lemma heavy_end {q : Digit} {qs : List Digit} {s : ℕ}
    (h : heavy (q::qs) s) (hd : dormant qs) (hp : 0 < q.e) : 2 ≤ s := by
  rcases h with h|h
  · have := ((dormant_cons ..).mp h).1
    omega
  simp only [normDigits,if_pos (And.intro hd hp),List.map_cons,List.sum_cons,zeros_sum hd] at h
  omega

variable {f g : ℕ → ℝ}
lemma blend_six (p m j : ℕ) (hm : 3 ≤ m)
    (h : ∀ r : ℕ, 1 ≤ r → r ≤ 6 → f r = g r) :
    blend (threshold p) m j f = blend (threshold p) m j g := by
  by_cases hl : m < threshold p
  · have he : 1 ≤ threshold p / m :=
      (Nat.le_div_iff_mul_le (by omega : 0 < m)).mpr (by simpa using hl.le)
    have hu : threshold p / m < 6 := by
      rw [Nat.div_lt_iff_lt_mul (by omega : 0 < m)]
      have := small_threshold p
      omega
    simp only [blend,if_pos hl,h _ he hu.le,h _ (Nat.succ_pos _) hu]
  · simp only [blend,if_neg hl,h 1 le_rfl (by decide)]

lemma heavy_congr (qs : List Digit) (m s : ℕ) (hh : heavy qs s)
    (hm : s+1 ≤ m ∨ 3 ≤ m)
    (hf : ∀ r : ℕ, 1 ≤ r → r ≤ 6 → f r = g r) :
    charge qs m s f = charge qs m s g := by
  induction qs generalizing m s with
  | nil => rfl
  | cons q qs ih =>
    rw [charge,charge]
    refine congrArg₂ (· + ·) ?_ ?_
    · unfold paid
      split
      next h =>
        have := heavy_end hh h.2 h.1
        rw [blend_six _ _ _ (by omega) hf]
      · rfl
    · simp only [collapse]
      have ht := still_heavy q qs s hh
      rw [ih 16 _ ht (Or.inr (by decide))]
      refine congrArg₂ (· + ·) (sum_congr rfl fun j hj => ?_) rfl
      have he := (mem_Ico.mp hj).1
      have hw : j ≤ m*j := Nat.le_mul_of_pos_left j (by omega)
      rw [ih _ _ ht (by rw [Nat.mul_succ];omega)]

lemma part_six (v : Tail7) (a : Bool) (hh : heavy (tailDigits v) (v 0))
    (hf : ∀ r : ℕ, 1 ≤ r → r ≤ 6 → f r = g r) :
    part v a f = part v a g := by
  cases a
  · simp only [part,Bool.false_eq_true,if_false]
    split
    next h => exact heavy_congr _ _ _ hh (by omega) hf
    · rfl
  · simp only [part,if_true,collapse,one_mul]
    rw [heavy_congr _ 16 _ hh (Or.inr (by decide)) hf]
    refine congrArg₂ (· + ·) (sum_congr rfl fun j hj => ?_) rfl
    have := (mem_Ico.mp hj).1
    rw [heavy_congr _ (j+1) _ hh (by omega) hf]

end
end OddCoverSlots
#print axioms OddCoverSlots.part_six
