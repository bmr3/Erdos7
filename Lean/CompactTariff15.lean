import Collapse15
import Tariff15

/-! A cofactor's remaining price depends only on its own exponents,
the product capped at 16, and whether the preceding digits all vanish. -/
namespace OddCoverSlots
open Finset OddCoverLive OddCoverAnalytic OddCoverGroups
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
variable {n : ℕ}

def instantScalar (q : Axis (Fin n)) (qs : List (Axis (Fin n))) (m s : ℕ)
    (i : Fin n) (f : ℕ → ℝ) :=
  if i ∈ endpoints q qs univ then
    geom q.p (q.d i-1) * blend (threshold q.p) m s f / denom q.p (threshold q.p)
  else 0

def compactFuture (i : Fin n) : List (Axis (Fin n)) → ℕ → ℕ → Tariff
  | [], _, _, _ => 0
  | q::qs, m, s, f => instantScalar q qs m s i f +
      collapse q.p q.c (q.d i) m (fun a => compactFuture i qs a (s+q.d i) f)

lemma blend_min {p m t s : ℕ} (hs : t = 0 ↔ s = 0) (f : ℕ → ℝ) :
    blend (threshold p) m t f = blend (threshold p) (min 16 m) s f := by
  by_cases h : m ≤ 16
  · simp only [min_eq_right h,blend,hs]
  · have hk := small_threshold p
    simp only [min_eq_left (by omega : 16 ≤ m),blend,if_neg (by omega : ¬ m < threshold p),
      if_neg (not_lt.mpr hk)]

lemma instant_agree (N : ℕ) (q : Axis (Fin n)) (qs : List (Axis (Fin n)))
    (m s : ℕ) (b : Fin n → ℕ) (M : Finset (Fin n)) (i : Fin n) (f : ℕ → ℝ)
    (hb : b i = 0 ↔ s = 0) :
    instant (grow N q) (qs.map (grow N)) m b M i f =
      if i ∈ M then instantScalar q qs (min 16 m) s i f else 0 := by
  by_cases hi : i ∈ M
  · by_cases he : i ∈ endpoints q qs univ
    · have hp : 0 < q.d i := (mem_filter.mp he).2.1
      have hh := q.hd i
      have hN : q.d i - 1 < (grow N q).H :=
        lt_of_lt_of_le (by omega : q.d i - 1 < q.H) (le_max_right _ _)
      simp only [instant,OddCoverGroups.live,grow_endpoints,show (grow N q).d i = q.d i by rfl,
        hi,he,true_and,instantScalar,ite_true,show (grow N q).p = q.p by rfl]
      rw [sum_eq_single_of_mem (q.d i-1) (mem_range.mpr hN)]
      · rw [if_pos (by omega : q.d i = q.d i - 1 + 1),blend_min hb]
      · intro r _ hr
        rw [if_neg (by omega : q.d i ≠ r+1),mul_zero]
    · simp [instant,OddCoverGroups.live,grow_endpoints,hi,he,instantScalar]
  · simp [instant,OddCoverGroups.live,hi]

theorem future_compact (N : ℕ) (hN : 15 ≤ N) (i : Fin n) (qs : List (Axis (Fin n)))
    {m : ℕ} (hm : 0 < m) (b : Fin n → ℕ) (M : Finset (Fin n)) (s : ℕ)
    (hs : b i = 0 ↔ s = 0) (f : ℕ → ℝ) :
    future i (qs.map (grow N)) m b M f =
      if i ∈ M then compactFuture i qs (min 16 m) s f else 0 := by
  induction qs generalizing m b M s with
  | nil => simp [future,compactFuture]
  | cons q qs ih =>
    have step (j : ℕ) :
        future i (qs.map (grow N)) (m*(j+1)) (extend (grow N q) j b) (keep (grow N q) M j) f =
        if i ∈ M ∧ q.d i ≤ j then compactFuture i qs (min 16 (m*(j+1))) (s+q.d i) f else 0 := by
      have he : extend (grow N q) j b i = 0 ↔ s+q.d i = 0 := by simp [extend,grow,hs]
      rw [ih (Nat.mul_pos hm (Nat.succ_pos _)) _ _ _ he]
      simp only [keep, mem_filter,show (grow N q).d i = q.d i by rfl]
    rw [List.map_cons,future,instant_agree N q qs m s b M i f hs]
    by_cases hi : i ∈ M
    · simp only [step,hi,true_and,ite_true,compactFuture]
      exact congrArg (_+·) (grow_collapse N hN q hm (q.hd i)
        (fun a => compactFuture i qs a (s+q.d i) f))
    · simp [step,hi]

end
end OddCoverSlots
#print axioms OddCoverSlots.future_compact
