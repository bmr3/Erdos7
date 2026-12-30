import Grouped15

/-! A finite test for pointwise comparison of shifted hinges.
It suffices to compare the integer knots up to 16 and one final slope. -/
namespace OddCoverGroups
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverAnalytic OddCoverSlots OddCoverSplit
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 6500
variable {n : ℕ} {d : Table n} {F : Frame} {P : LowPositions n} {K : Finset (Fin n)}
   {ρ : Type} [Fintype ρ] {f g : ℕ → ℝ}

def Agrees16 (f g : ℕ → ℝ) : Prop := ∀ j : ℕ, 1 ≤ j → j ≤ 16 → f j = g j

lemma blend_agrees (p m s : ℕ) (hm : 0 < m) (h : Agrees16 f g) :
    blend (threshold p) m s f = blend (threshold p) m s g := by
  have hk := small_threshold p
  by_cases ha : m < threshold p
  · have hl : 1 ≤ threshold p / m :=
      (Nat.le_div_iff_mul_le hm).mpr (by simpa using ha.le)
    have hn : threshold p / m ≤ 16 := (Nat.div_le_self _ m).trans hk
    simp only [blend,if_pos ha,h _ hl hn]
    by_cases h1 : m = 1
    · simp [frac12,h1]
    · have ht := Nat.div_lt_self (hm.trans ha) (show 1 < m by omega)
      rw [h _ (Nat.succ_pos _) (by omega)]
  · simp only [blend,if_neg ha,h 1 le_rfl (by decide)]

lemma future_agrees (i : Fin n) (qs : List (Axis (Fin n))) (m : ℕ)
    (b : Fin n → ℕ) (M : Finset (Fin n)) (hm : 0 < m) (h : Agrees16 f g) :
    future i qs m b M f = future i qs m b M g := by
  induction qs generalizing m b M with
  | nil => rfl
  | cons q qs ih =>
    simp only [future,instant,blend_agrees q.p m (b i) hm h]
    refine congrArg₂ (· + ·) rfl (sum_congr rfl fun j _ => congrArg₂ (· * ·) rfl ?_)
    exact ih _ _ _ (Nat.mul_pos hm (Nat.succ_pos _))

theorem compact_agrees (d : Table n) (W : Rule) (i : Fin n) (z : Grid) (h : Agrees16 f g) :
    compactAfter d W i z f = compactAfter d W i z g := by
  unfold compactAfter
  refine sum_congr rfl fun k _ => congrArg₂ (· * ·) rfl ?_
  rw [compactLater_eq 15 le_rfl,compactLater_eq 15 le_rfl]
  exact sum_congr rfl fun j _ => congrArg₂ (· * ·) rfl
    (future_agrees i _ _ _ _ (Nat.succ_pos j) h)

def finalSlope (j : ℕ) : ℝ := if 1 ≤ j ∧ j ≤ 16 then 1 else 0

structure Knots16 (L R : Tariff) : Prop where
  knots : ∀ j : ℕ, j ≤ 16 → L (ramp j) ≤ R (ramp j)
  slope : L finalSlope ≤ R finalSlope

lemma ramp_interpolate (x : ℝ) (n : ℕ) (hl : n ≤ x) (hu : x ≤ n+1) :
    ramp x = fun j =>
      (1-(x-n))*ramp n j + (x-n)*ramp ((n:ℝ)+1) j := by
  funext j
  rcases le_or_gt j n with h|h
  · have hj : (j:ℝ) ≤ n := by exact_mod_cast h
    simp only [ramp,max_eq_left (sub_nonneg.mpr (hj.trans hl)),max_eq_left (sub_nonneg.mpr hj),
      max_eq_left (sub_nonneg.mpr (show (j:ℝ) ≤ n+1 by linarith))]
    ring
  · have hj : (n:ℝ)+1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt h
    simp only [ramp,max_eq_right (sub_nonpos.mpr (hu.trans hj)),max_eq_right (sub_nonpos.mpr hj),
      max_eq_right (sub_nonpos.mpr (show (n:ℝ) ≤ j by linarith)),mul_zero,add_zero]

lemma Knots16.apply {L R : Tariff} (h : Knots16 L R) (hL : Positive L) (hR : Positive R)
    (hc : ∀ {f g}, Agrees16 f g → L f = L g) (x : ℝ) :
    L (ramp x) ≤ R (ramp x) := by
  rcases le_or_gt 0 x with hx|hx
  · rcases le_or_gt 16 x with h16|h16
    · let g := fun j => (1:ℝ)*ramp 16 j + (x-16)*finalSlope j
      have h1 : Agrees16 (ramp x) g := by
        intro j hj hju
        have ht : (j:ℝ) ≤ 16 := by exact_mod_cast hju
        simp only [g,finalSlope,hj,hju,and_self,if_true,ramp,max_eq_left (sub_nonneg.mpr ht),
          max_eq_left (sub_nonneg.mpr (ht.trans h16))]
        ring
      have h2 (j : ℕ) : g j ≤ ramp x j := by
        by_cases ha : 1 ≤ j ∧ j ≤ 16
        · exact (h1 _ ha.1 ha.2).ge
        simp only [g,finalSlope,if_neg ha,mul_zero,add_zero,one_mul,ramp]
        exact max_le_max (sub_le_sub h16 le_rfl) le_rfl
      have hb : L (ramp 16) ≤ R (ramp 16) := by simpa using h.knots 16 le_rfl
      rw [hc h1]
      refine le_trans ?_ (hR.order h2)
      unfold g
      rw [hL.linear,hR.linear,one_mul,one_mul]
      exact add_le_add hb (mul_le_mul_of_nonneg_left h.slope (sub_nonneg.mpr h16))
    · let n := ⌊x⌋₊
      have hl : (n : ℝ) ≤ x := Nat.floor_le hx
      have hu : x < (n : ℝ)+1 := Nat.lt_floor_add_one x
      have hn : n < 16 := by exact_mod_cast hl.trans_lt h16
      have hb : L (ramp ((n:ℝ)+1)) ≤ R (ramp ((n:ℝ)+1)) := by
        simpa only [Nat.cast_add,Nat.cast_one] using h.knots (n+1) hn
      rw [ramp_interpolate x n hl hu.le,hL.linear,hR.linear]
      exact add_le_add (mul_le_mul_of_nonneg_left (h.knots n hn.le) (by linarith))
        (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hl))
  · have h0 : ramp x = fun _ => 0 := by
      funext j
      exact max_eq_right (sub_nonpos.mpr (hx.le.trans (Nat.cast_nonneg j)))
    simp only [h0,hL.const_apply 0,hR.const_apply 0,mul_zero,le_refl]

theorem compact_knots (d : Table n) (W : Rule) (i : Fin n) (z : Grid)
    (G : ρ → Grid → Tariff) (hG : ∀ r z, Positive (G r z))
    (α : ρ → ℝ) (hα : ∀ r, 0 ≤ α r)
    (h : Knots16 (compactAfter d W i z) (fun f => ∑ r, α r * G r z f)) (x : ℝ) :
    compactAfter d W i z (ramp x) ≤ ∑ r, α r * G r z (ramp x) :=
  h.apply (compactAfter_pos d W i z)
    (positive_sum univ fun r _ => Positive.smul (hα r) (hG r z))
    (compact_agrees d W i z) x

end
end OddCoverGroups
#print axioms OddCoverGroups.compact_knots
