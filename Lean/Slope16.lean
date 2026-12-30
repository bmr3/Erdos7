import Edge16
import Knots15

/-! A linear bound for the integer arrays controls the asymptotic
slopes of the real tariffs. This argument requires no rounding rule
for differences between the array entries. -/
namespace OddCoverCoarse
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverGroups OddCoverSlots OddCoverInteger
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 6500
variable {F : Frame} {W : Rule} {A : PriceArrays} {D M : ℕ}

def ShortSupport (L : Grid → Tariff) :=
  ∀ z : Grid, ∀ {f g : ℕ → ℝ}, Agrees16 f g → L z f = L z g

theorem support_first (W : Rule) : ShortSupport (firstTariff W) := by
  intro z f g h
  unfold firstTariff
  exact sum_congr rfl fun k _ => by rw [h (k.val+1) (by omega) (by omega)]

theorem support_full (W : Rule) (r : Profile15) : ShortSupport (fullPrice W r) := by
  intro z f g h
  unfold fullPrice
  apply congrArg
  cases r with
  | inl u =>
    have he := compact_agrees (singletonTable u.val) W 0 z h
    rw [compactAfter_eq_tail,compactAfter_eq_tail,singleton_tail] at he
    exact he
  | inr t =>
    simp only [unitPrice,remPrice,h (t.2.val+1) (by omega) (by omega)]

def PriceCap (F : Frame) (P : Price) (B : ℕ) :=
  ∀ z ∈ F.active, ∀ n : ℕ, P z n ≤ B*n

def ArrayCaps (F : Frame) (A : PriceArrays) (M : ℕ) : Prop :=
  ∃ m n : ℕ, ∃ b : Profile15 → ℕ, m+n+(∑ r, b r) ≤ M ∧
    PriceCap F A.low m ∧ PriceCap F A.high n ∧ ∀ r, PriceCap F (A.rest r) (b r)

lemma tariff_limit {L : Grid → Tariff} (hL : ∀ z, Positive (L z))
    (hs : ShortSupport L) (z : Grid) (n : ℕ) :
    L z (fun _ => 1) * n ≤ L z (ramp ((n:ℝ)+16)) := by
  rw [← (hL z).const_apply]
  have he : Agrees16 (ramp ((n:ℝ)+16)) (fun j => ramp ((n:ℝ)+16) (min j 16)) :=
    fun _ _ hj => by simp only [min_eq_left hj]
  rw [hs z he]
  refine (hL z).order fun j => le_max_of_le_left ?_
  have hj : ((min j 16:ℕ):ℝ) ≤ 16 := by exact_mod_cast min_le_right j 16
  linarith

theorem slope_cap {L : Grid → Tariff} {P : Price} {a : ℝ} {B : ℕ}
    (ha : 0 ≤ a) (hL : ∀ z, Positive (L z)) (hs : ShortSupport L)
    (h : Major F (scaledTariff a L) P D) (hc : PriceCap F P B) :
    (D:ℝ) * (a * slope F L) ≤ B := by
  obtain ⟨z,hz,he⟩ := exists_mem_eq_sup' F.inhabited_active (fun y => L y (fun _ => 1))
  unfold slope
  rw [he]
  let x := (D:ℝ) * (a * L z (fun _ => 1))
  change x ≤ B
  by_contra! hx
  obtain ⟨n,hn⟩ := exists_nat_gt (16*(B:ℝ)/(x-B))
  have hn' := (div_lt_iff₀ (sub_pos.mpr hx)).mp hn
  have hb : x * n ≤ (B:ℝ) * (n+16:ℕ) := by
    have hr := h.level z hz (n+16)
    unfold scaledTariff at hr
    rw [Nat.cast_add,Nat.cast_ofNat] at hr
    calc
      _ = (D:ℝ) * (a * (L z (fun _ => 1)*n)) := by simp only [x,mul_assoc]
      _ ≤ (D:ℝ) * (a * L z (ramp ((n:ℝ)+16))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (tariff_limit hL hs z n) ha)
          (Nat.cast_nonneg _)
      _ ≤ (P z (n+16):ℝ) := hr
      _ ≤ _ := by exact_mod_cast hc z hz (n+16)
  rw [Nat.cast_add,Nat.cast_ofNat] at hb
  linarith only [hb,hn']

theorem GoodArrays.slope_le (h : GoodArrays F W A D) (hc : ArrayCaps F A M) :
    (D:ℝ) * slopeAll F W ≤ M := by
  obtain ⟨m,n,b,hm,hl,hh,hr⟩ := hc
  have h1 := slope_cap (by norm_num) (first_pos W) (support_first W) h.low hl
  have h2 := slope_cap (by norm_num) (first_pos W) (support_first W) h.high hh
  have h3 (r : Profile15) : (D:ℝ) * slope F (fullPrice W r) ≤ (b r:ℝ) := by
    simpa only [one_mul] using slope_cap zero_le_one (full_pos W r) (support_full W r)
      (h.rest r) (hr r)
  have ht := (add_le_add (add_le_add h1 h2) (sum_le_sum (s:=univ) fun r _ => h3 r))
  rw [← mul_sum,← Nat.cast_sum,← Nat.cast_add,← Nat.cast_add] at ht
  refine le_trans (le_of_eq ?_) (ht.trans (Nat.cast_le.mpr hm))
  unfold slopeAll
  ring

end
end OddCoverCoarse
#print axioms OddCoverCoarse.GoodArrays.slope_le
