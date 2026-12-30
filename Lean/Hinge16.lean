import Finite16

/-! The tariff bounds can also be certified at just sixteen atoms.
The integer evaluator rounds independently for each knob after summing
all the active hinges. -/
namespace OddCoverInteger
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverGroups OddCoverSlots OddCoverCoarse
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500

structure Hinges where
  num : Fin 3 → Fin 16 → ℕ
  den : Fin 3 → ℕ
  pos : ∀ k, 0 < den k

def Hinges.cost (C : Hinges) (n : ℕ) :=
  ∑ k, up (∑ i, C.num k i * (n - (i.val+1))) (C.den k)

def Hinges.mass (C : Hinges) :=
  ∑ k, up (∑ i, C.num k i) (C.den k)

def Hinges.coeff (C : Hinges) (i : Fin 16) :=
  ∑ k, (C.num k i:ℝ) / (C.den k:ℝ)

lemma up_bound (a d b : ℕ) (hd : 0 < d) (h : a ≤ d*b) : up a d ≤ b := by
  unfold up
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul hd, Nat.succ_mul,mul_comm b d]
  omega

theorem Hinges.cap (C : Hinges) (n : ℕ) : C.cost n ≤ C.mass*n := by
  rw [Hinges.cost,Hinges.mass,sum_mul]
  refine sum_le_sum fun k _ => up_bound _ _ _ (C.pos k) ?_
  rw [← mul_assoc]
  refine le_trans ?_ (Nat.mul_le_mul_right n (up_le _ _ (C.pos k)))
  rw [sum_mul]
  exact sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.sub_le _ _)

lemma Hinges.eval (C : Hinges) (n : ℕ) :
    (∑ i : Fin 16, C.coeff i * ramp n (i.val+1)) ≤ (C.cost n:ℝ) := by
  simp only [Hinges.coeff,sum_mul,Hinges.cost,Nat.cast_sum]
  rw [sum_comm]
  refine sum_le_sum fun k _ => ?_
  have hh (i : Fin 16) :
      (C.num k i:ℝ) / C.den k * ramp n (i.val+1) =
        (↑(C.num k i * (n-(i.val+1))) : ℝ) / C.den k := by
    rw [Nat.cast_mul,div_mul_eq_mul_div]
    congr 2
    unfold ramp
    by_cases h : i.val + 1 ≤ n
    · rw [Nat.cast_sub h,max_eq_left (sub_nonneg.mpr (Nat.cast_le.mpr h))]
    · rw [Nat.sub_eq_zero_of_le (by omega),Nat.cast_zero,
        max_eq_right (sub_nonpos.mpr (Nat.cast_le.mpr (by omega)))]
  simp_rw [hh]
  rw [← sum_div,← Nat.cast_sum,div_le_iff₀ (Nat.cast_pos.mpr (C.pos k)),mul_comm,
    ← Nat.cast_mul]
  exact Nat.cast_le.mpr (up_le _ _ (C.pos k))

variable {F : Frame} {L : Grid → Tariff} {a : ℝ} {D B : ℕ} {P : Grid → Hinges}

lemma atoms (hL : ∀ z, Positive (L z)) (hs : ShortSupport L)
    (z : Grid) (f : ℕ → ℝ) :
    L z f = ∑ i : Fin 16, L z (atom (i.val+1)) * f (i.val+1) := by
  have he : Agrees16 f (fun j => ∑ i : Fin 16, f (i.val+1)*atom (i.val+1) j) := by
    intro r hr hu
    let u : Fin 16 := ⟨r-1,by omega⟩
    have he : u.val+1 = r := by dsimp [u];omega
    dsimp only
    rw [sum_eq_single_of_mem u (mem_univ _)]
    · simp [he,atom]
    · intro t _ ht
      have hn : t.val + 1 ≠ r := fun h => ht (Fin.ext (by omega))
      simp [atom,hn]
  rw [hs z he,pos_expand (hL z) univ (fun t : Fin 16 => f (t.val+1))
    (fun t => atom (t.val+1))]
  exact sum_congr rfl fun _ _ => mul_comm _ _

structure AtomBound (F : Frame) (L : Grid → Tariff) (a : ℝ) (D B : ℕ)
    (P : Grid → Hinges) : Prop where
  coeff : ∀ z ∈ F.active, ∀ i : Fin 16,
    (D:ℝ) * (a * L z (atom (i.val+1))) ≤ (P z).coeff i
  mass : ∀ z ∈ F.active, (P z).mass ≤ B

lemma AtomBound.sound (h : AtomBound F L a D B P)
    (hL : ∀ z, Positive (L z)) (hs : ShortSupport L) (ha : 0 ≤ a) :
    Major F (scaledTariff a L) (fun z => (P z).cost) D ∧
    PriceCap F (fun z => (P z).cost) B := by
  refine ⟨to_major L hL a ha ?_, fun z hz n =>
    ((P z).cap n).trans (Nat.mul_le_mul_right n (h.mass z hz))⟩
  intro z hz n
  refine le_trans ?_ ((P z).eval n)
  rw [atoms hL hs z (ramp n),mul_sum,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_assoc a,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h.coeff z hz i) (le_max_right _ _)

end
end OddCoverInteger
#print axioms OddCoverInteger.Hinges.cap
#print axioms OddCoverInteger.Hinges.eval
#print axioms OddCoverInteger.AtomBound.sound
