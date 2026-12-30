import Hinge16
import Offset16

/-! Separate the 39 continuation profiles from the data that vary by cell.
Only the component without a positive power of seven gets the discount.
All fractions for one knob are combined before taking the ceiling. -/
namespace OddCoverInteger
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverGroups OddCoverSlots OddCoverCoarse
  OddCoverAnalytic
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 6500

abbrev Rates := Fin 3 → Bool → Fin 16 → ℕ

def baseAt (r : Profile15) (a : Bool) (i : Fin 16) : ℝ :=
  completedMass r * match r with
    | .inl u => part u.val a (atom (i.val+1))
    | .inr t => if t.1 = a then atom (i.val+1) (t.2.val+1) else 0

lemma decomposeAt (W : Rule) (z : Grid) (r : Profile15) (i : Fin 16) :
    fullPrice W r z (atom (i.val+1)) =
      ∑ a, share W z a * baseAt r a i := by
  cases r with
  | inl u =>
    simp only [fullPrice,unitPrice,tailAfter_parts,mul_sum,baseAt]
    exact sum_congr rfl fun a _ => mul_left_comm _ _ _
  | inr t =>
    rw [sum_eq_single_of_mem t.1 (mem_univ _)]
    · simp only [fullPrice,unitPrice,remPrice,baseAt,if_true]
      ring
    · intro a _ ha
      simp [baseAt,Ne.symm ha]

def fraction7 (k : Fin 3) (a : Bool) : ℝ :=
  if a then cap7 (knob k)/7 else 1-cap7 (knob k)/7

def Accuracy (r : Profile15) (C : Rates) : Prop :=
  ∀ k a i, 1000000000 * (fraction7 k a * baseAt r a i) / (1-universal (knob k)) ≤
    (C k a i:ℝ)

def denom7 (k : Fin 3) : ℕ := 203 - 49*k.val
def multiplier7 (k : Fin 3) (x y : Fin 5) :=
  denom7 k - (42*x.val+6*y.val-49*k.val)

lemma dpos (k : Fin 3) : 0 < denom7 k := by unfold denom7;omega

lemma gamma_eq (k : Fin 3) (x y : Fin 5) :
    gamma7 (knob k) x.val y.val = (multiplier7 k x y:ℝ) / denom7 k := by
  have hd : (denom7 k:ℝ) = 49*(6-knob k)-42 := by
    unfold denom7 knob
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hm : ((42*x.val+6*y.val-49*k.val:ℕ):ℝ) =
      max 0 (42*x.val+6*y.val+49*(1-knob k)) := by
    unfold knob
    by_cases h : 49*k.val ≤ 42*x.val+6*y.val
    · rw [Nat.cast_sub h]
      have hh : ((49*k.val:ℕ):ℝ) ≤ ((42*x.val+6*y.val:ℕ):ℝ) := Nat.cast_le.mpr h
      push_cast at hh ⊢
      rw [max_eq_right (by linarith only [hh])]
      ring
    · rw [Nat.sub_eq_zero_of_le (by omega),Nat.cast_zero]
      have hh : ((42*x.val+6*y.val:ℕ):ℝ) ≤ ((49*k.val:ℕ):ℝ) :=
        Nat.cast_le.mpr (by omega)
      push_cast at hh
      rw [max_eq_left (by linarith only [hh])]
  have hu : 42*x.val+6*y.val-49*k.val ≤ denom7 k := by unfold denom7;omega
  rw [multiplier7,Nat.cast_sub hu,hm,hd,gamma7]

def Rates.prices (C : Rates) (W : Rule) (w : Grid → Fin 3 → ℕ) (z : Grid) : Hinges :=
  ⟨fun k i => (C k false i * multiplier7 k (W.x z) (W.y z) +
      C k true i * denom7 k) * w z k,
    fun k => denom7 k * 1000, fun k => Nat.mul_pos (dpos k) (by decide)⟩

def Rates.bound (C : Rates) (I : Finset (Fin 3)) :=
  ∑ k ∈ I, ∑ i, (C k false i + C k true i)

lemma Rates.bound_mass (C : Rates) (W : Rule) (w : Grid → Fin 3 → ℕ)
    (z : Grid) (I : Finset (Fin 3))
    (hw : ∀ k, w z k ≤ 1000) (he : ∀ k ∉ I, w z k = 0) :
    (C.prices W w z).mass ≤ C.bound I := by
  unfold Hinges.mass Rates.bound
  rw [← sum_subset (subset_univ I) (fun k _ hk => by
    simp only [Rates.prices,he k hk,mul_zero,sum_const_zero]
    exact Nat.eq_zero_of_le_zero (up_bound _ _ _ (Nat.mul_pos (dpos k) (by decide)) (Nat.zero_le _)))]
  refine sum_le_sum fun k _ => up_bound _ _ _ ((C.prices W w z).pos k) ?_
  simp only [Rates.prices]
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hm : multiplier7 k (W.x z) (W.y z) ≤ denom7 k := Nat.sub_le _ _
  refine le_trans (Nat.mul_le_mul
    (Nat.add_le_add_right (Nat.mul_le_mul_left (C k false i) hm) (C k true i * denom7 k))
    (hw k)) ?_
  exact le_of_eq (by ring)

end
end OddCoverInteger
#print axioms OddCoverInteger.gamma_eq
#print axioms OddCoverInteger.Rates.bound_mass
