import Hinge16
import Offset16

/-! The first two rows of the price array. The six integer coefficients are
the least upper roundings in units of 10^(-9), before multiplying by the
rule weight. Rounding of each weighted row occurs separately at each knob. -/
namespace OddCoverInteger
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverGroups OddCoverSlots
open OddCoverCoarse OddCoverAnalytic
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6500

def firstPortion (high : Bool) : ℝ := if high then 1/7 else 6/7

def firstRate (high : Bool) : Fin 3 → ℕ :=
  if high then ![28778868,36032716,48175602]
  else ![172673207,216196296,289053608]

def exactRate (high : Bool) (k : Fin 3) : ℝ :=
  1000000000 * (firstPortion high * ((1 / (1 - universal (knob k))) * (1 / (6-knob k))))

theorem firstRate_exact (high : Bool) (k : Fin 3) :
    exactRate high k ≤ (firstRate high k : ℝ) ∧
    (firstRate high k : ℝ) < exactRate high k + 1 := by
  unfold exactRate
  rw [Offsets.universal_eq]
  cases high <;> fin_cases k <;>
    norm_num [firstPortion,firstRate,Offsets.numerator,Offsets.denominator,knob]

abbrev Weights16 := Grid → Fin 3 → ℕ

def WeightMatch (F : Frame) (W : Rule) (w : Weights16) : Prop :=
  ∀ z ∈ F.active, ∀ k, W.w z k = (w z k : ℝ) / 1000

def UsesKnobs (F : Frame) (w : Weights16) (I : Finset (Fin 3)) : Prop :=
  ∀ z ∈ F.active, ∀ k ∉ I, w z k = 0

def firstHinges (high : Bool) (w : Weights16) (z : Grid) : Hinges where
  num k i := if i.val = k.val then firstRate high k * w z k else 0
  den _ := 1000
  pos _ := by decide

def firstPrice (high : Bool) (w : Weights16) : Price :=
  fun z n => (firstHinges high w z).cost n

def firstMass (high : Bool) (I : Finset (Fin 3)) := ∑ k ∈ I, firstRate high k

variable {F : Frame} {W : Rule} {w : Weights16} {I : Finset (Fin 3)} {z : Grid}

lemma WeightMatch.total (hw : WeightMatch F W w) (hz : z ∈ F.active) :
    ∑ k, w z k ≤ 1000 := by
  have ht := W.le z
  simp_rw [hw z hz] at ht
  rw [← sum_div,div_le_iff₀ (by norm_num : (0:ℝ) < 1000),one_mul,← Nat.cast_sum] at ht
  exact_mod_cast ht

lemma WeightMatch.cap (hw : WeightMatch F W w) (hz : z ∈ F.active) (k : Fin 3) :
    w z k ≤ 1000 :=
  (single_le_sum (f:=w z) (fun _ _ => Nat.zero_le _) (mem_univ k)).trans (hw.total hz)

theorem WeightMatch.first_coeff (hw : WeightMatch F W w) (high : Bool) (hz : z ∈ F.active)
    (i : Fin 16) :
    1000000000 * (firstPortion high * firstTariff W z (OddCoverSlots.atom (i.val+1))) ≤
      (firstHinges high w z).coeff i := by
  simp only [firstTariff,mul_sum,Hinges.coeff]
  refine sum_le_sum fun k _ => ?_
  by_cases he : i.val = k.val
  · simp only [OddCoverSlots.atom,he,if_true,mix,hw z hz,firstHinges,Nat.cast_ofNat,Nat.cast_mul]
    calc
      _ = exactRate high k * ((w z k:ℝ)/1000) := by unfold exactRate; ring
      _ ≤ (firstRate high k:ℝ) * ((w z k:ℝ)/1000) :=
        mul_le_mul_of_nonneg_right (firstRate_exact high k).1 (by positivity)
      _ = _ := by ring
  · simp [OddCoverSlots.atom,he,firstHinges]

lemma sum_only_knob (k : Fin 3) (f : Fin 16 → ℕ) :
    (∑ i : Fin 16, if i.val = k.val then f i else 0) = f ⟨k.val,by omega⟩ := by
  let j : Fin 16 := ⟨k.val,by omega⟩
  rw [sum_eq_single_of_mem j (mem_univ _)]
  · simp [j]
  · intro i _ hi
    exact if_neg fun he => hi (Fin.ext he)

lemma first_mass_eq (high : Bool) (w : Weights16) (z : Grid) :
    (firstHinges high w z).mass = ∑ k, up (firstRate high k * w z k) 1000 := by
  unfold Hinges.mass
  exact sum_congr rfl fun k _ => congrArg (fun n => up n 1000)
    (sum_only_knob k (fun _ => firstRate high k * w z k))

theorem firstPrice_eq (high : Bool) (w : Weights16) (z : Grid) (n : ℕ) :
    firstPrice high w z n =
      ∑ k, up (firstRate high k * (n - (k.val+1)) * w z k) 1000 := by
  unfold firstPrice Hinges.cost
  refine sum_congr rfl fun k _ => congrArg (fun a => up a 1000) ?_
  simp only [firstHinges,ite_mul,zero_mul]
  rw [sum_only_knob]
  exact mul_right_comm _ _ _

theorem WeightMatch.first_mass (hw : WeightMatch F W w) (hi : UsesKnobs F w I)
    (high : Bool) (hz : z ∈ F.active) :
    (firstHinges high w z).mass ≤ firstMass high I := by
  rw [first_mass_eq,firstMass,← sum_subset (subset_univ I) (f:=fun k =>
      up (firstRate high k * w z k) 1000) (by
        intro k _ hk
        dsimp only
        rw [hi z hz k hk,mul_zero]
        decide)]
  refine sum_le_sum fun k _ => up_bound _ _ _ (by decide) ?_
  rw [mul_comm 1000]
  exact Nat.mul_le_mul_left _ (hw.cap hz k)

theorem WeightMatch.first_bound (hw : WeightMatch F W w) (hi : UsesKnobs F w I)
    (high : Bool) : AtomBound F (firstTariff W) (firstPortion high)
      1000000000 (firstMass high I) (firstHinges high w) :=
  ⟨fun _ hz => hw.first_coeff high hz,fun _ hz => hw.first_mass hi high hz⟩

theorem WeightMatch.first_sound (hw : WeightMatch F W w) (hi : UsesKnobs F w I)
    (high : Bool) :
    Major F (scaledTariff (firstPortion high) (firstTariff W)) (firstPrice high w) 1000000000 ∧
    PriceCap F (firstPrice high w) (firstMass high I) :=
  (hw.first_bound hi high).sound (first_pos W) (support_first W)
    (by cases high <;> norm_num [firstPortion])

lemma firstMass_all : firstMass false univ = 677923111 ∧ firstMass true univ = 112987186 := by
  norm_num [firstMass,Fin.sum_univ_succ,firstRate]

lemma firstMass_single (high : Bool) (k : Fin 3) :
    firstMass high {k} = firstRate high k := by simp [firstMass]

theorem WeightMatch.first_both (hw : WeightMatch F W w) :
    AtomBound F (firstTariff W) (6/7) 1000000000 677923111 (firstHinges false w) ∧
    AtomBound F (firstTariff W) (1/7) 1000000000 112987186 (firstHinges true w) := by
  have hi : UsesKnobs F w univ := fun _ _ k hk => False.elim (hk (mem_univ k))
  rw [← firstMass_all.1,← firstMass_all.2]
  exact ⟨hw.first_bound hi false,hw.first_bound hi true⟩

theorem WeightMatch.first_single (hw : WeightMatch F W w) (k : Fin 3)
    (hi : UsesKnobs F w {k}) :
    AtomBound F (firstTariff W) (6/7) 1000000000 (firstRate false k) (firstHinges false w) ∧
    AtomBound F (firstTariff W) (1/7) 1000000000 (firstRate true k) (firstHinges true w) := by
  rw [← firstMass_single false k,← firstMass_single true k]
  exact ⟨hw.first_bound hi false,hw.first_bound hi true⟩

theorem WeightMatch.first_pair_mass (hw : WeightMatch F W w) (hi : UsesKnobs F w I)
    (hz : z ∈ F.active) :
    (firstHinges false w z).mass + (firstHinges true w z).mass ≤
      ∑ k ∈ I, (firstRate false k + firstRate true k) := by
  rw [sum_add_distrib]
  exact Nat.add_le_add (hw.first_mass hi false hz) (hw.first_mass hi true hz)

theorem WeightMatch.first_slope (hw : WeightMatch F W w) (hi : UsesKnobs F w I) :
    1000000000 * slope F (firstTariff W) ≤
      ((firstMass false I + firstMass true I : ℕ) : ℝ) := by
  have low := hw.first_sound hi false
  have high := hw.first_sound hi true
  have hl := slope_cap (by norm_num [firstPortion]) (first_pos W) (support_first W)
    low.1 low.2
  have hh := slope_cap (by norm_num [firstPortion]) (first_pos W) (support_first W)
    high.1 high.2
  simp only [firstPortion,if_true,Bool.false_eq_true,if_false,Nat.cast_ofNat] at hl hh
  rw [Nat.cast_add]
  linarith only [hl,hh]

end
end OddCoverInteger
#print axioms OddCoverInteger.firstRate_exact
#print axioms OddCoverInteger.firstPrice_eq
#print axioms OddCoverInteger.WeightMatch.first_bound
#print axioms OddCoverInteger.WeightMatch.first_sound
#print axioms OddCoverInteger.WeightMatch.first_both
#print axioms OddCoverInteger.WeightMatch.first_single
#print axioms OddCoverInteger.WeightMatch.first_pair_mass
#print axioms OddCoverInteger.WeightMatch.first_slope
