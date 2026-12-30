import UsePlan18
import PeakBound17

/-! Reduce every proposed same-branch exchange for an initial continuation
price to a fixed set of one-variable inequalities. The zero curve accounts
for missing cells. Only the two relative weights 1 and 4 occur. -/
namespace OddCoverRows18
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverGroups OddCoverPacked
  OddCoverInteger OddCoverCoarse OddCoverSummary OddCoverSlots OddCoverAxes
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 11000

def choices : Finset ℕ := {0,35,77,119,154}

lemma mass_cases (g : ℕ) (i : Row) (c : Col) :
    mass g i c ∈ choices ∧ (mass g i c ≠ 0 ↔ (i,c) ∈ (frame16 (g/560)).active) := by
  let F := frame16 (g/560)
  let q := decodeQ16 (g/2%280)
  have h := q.score_le F (i,c)
  have num (k : ℕ) (hk : k ≤ 4) :
      154-(42*k-49) ∈ choices ∧ 154-(42*k-49) ≠ 0 := by
    interval_cases k <;> decide
  by_cases ha : (i,c) ∈ F.active
  · have he : mass g i c = 154-(42*(if g%2 = 0 then 0 else q.score F (i,c))-49) := by
      simp only [Frame.active,cells,mem_filter] at ha
      exact if_pos ha.2
    rw [he]
    change _ ∧ (_ ↔ (i,c) ∈ F.active)
    rw [iff_true_intro ha,iff_true]
    apply num
    split <;> omega
  · have he : mass g i c = 0 := by
      simp only [Frame.active,cells,mem_filter,mem_univ,true_and] at ha
      exact if_neg ha
    rw [he]
    exact ⟨by decide,iff_of_false (by simp) ha⟩

def curve (r : Profile15) (a : ℕ) : Curve :=
  if a = 0 then fun _ => 0 else fun n =>
    up (∑ i : Fin 16, (rates16 r 1 false i * a + rates16 r 1 true i * 154) *
      1000 * (n - (i.val+1))) (154*1000)

lemma bare_eq (g : ℕ) (r : Profile15) (i : Row) (c : Col) :
    let F := frame16 (g/560)
    cell F (tariff18 g F r) (i,c) = curve r (mass g i c) := by
  dsimp only
  funext n
  by_cases ha : (i,c) ∈ (frame16 (g/560)).active
  · have hm := (mass_cases g i c).2.mpr ha
    have h : mass g i c = 154 - cut18 g (frame16 (g/560)) (i,c) := by
      simp only [Frame.active,cells,mem_filter] at ha
      exact if_pos ha.2
    simp only [cell,if_pos ha,curve,if_neg hm,tariff18,priceTable,Hinges.cost]
    rw [sum_eq_single_of_mem (1 : Fin 3) (mem_univ _)]
    · simp only [Rates.prices,mainW,if_true,multiplier18,h]
      rfl
    intro k _ hk
    simp only [Rates.prices,mainW,if_neg hk,mul_zero,zero_mul,sum_const_zero]
    fin_cases k <;> decide
  · have hm := not_ne_iff.mp (mt (mass_cases g i c).2.mp ha)
    simp only [cell,if_neg ha,curve,hm,if_true]

def factor (F : Frame) (p : Places) (u v : ℕ) (z : Grid) :=
  topX (rowUnit p z) u * topY (colUnit F.b p z) v

lemma scaled_eq (g : ℕ) (r : Profile15) (p : Places) (u v : ℕ) (i : Row) (c : Col) :
    let F := frame16 (g/560)
    cell F (weighted (leadingSite F p) 0 (vertexCode p) (tariff18 g F r) u v) (i,c) =
      fun n => factor F p u v (i,c) * curve r (mass g i c) n := by
  dsimp only
  rw [← bare_eq]
  funext n
  simp only [cell,weighted,Equiv.symm_apply_apply,OddCoverInteger.scale,
    factor,row_eq,col_eq,topX_eq,topY_eq,mul_ite,mul_zero]

lemma factors (F : Frame) (p : Places) (u v : ℕ) (i j : Row) (c : Col)
    (hb : branch i = branch j) (hj : j ≠ p.1) :
    ∃ d : ℕ, (d = 1 ∨ d = 4) ∧ factor F p u v (j,c) = factor F p u v (i,c) * d := by
  have hy : colUnit F.b p (i,c) = colUnit F.b p (j,c) := by simp only [colUnit,hb]
  unfold factor
  simp only [hy,rowUnit,if_neg hj.symm]
  rcases u with _|_|u
  · by_cases h : p.1 = i
    · exact ⟨4,Or.inr rfl,by simp only [if_pos h,topX]; omega⟩
    · exact ⟨1,Or.inl rfl,by simp only [if_neg h,mul_one]⟩
  · exact ⟨1,Or.inl rfl,by simp only [topX,mul_one]⟩
  · exact ⟨1,Or.inl rfl,by simp only [topX,mul_one]⟩

def CurveTests (r : Profile15) :=
  ∀ a ∈ choices, ∀ b ∈ choices, a ≤ b → ∀ d : ℕ, (d = 1 ∨ d = 4) →
    ∀ u < 12, ∀ v < 9, ∀ e : Fin 2, ∀ k : Fin 3,
      LocalTest (curve r a) (fun n => d * curve r b n)
        (1+e.val+(v+1)*k.val) (u+1) ((u+1)*(v+1))

theorem curve_prices {r : Profile15} (h : CurveTests r) (g : ℕ) (p : Places) :
    PriceTests g (tariff18 g (frame16 (g/560)) r) p := by
  intro i j _ hd u hu v hv
  dsimp only
  intro c e k
  obtain ⟨d,hd',hf⟩ := factors (frame16 (g/560)) p u v i j c hd.2.1 hd.1
  have H := h _ (mass_cases g i c).1 _ (mass_cases g j c).1 (hd.2.2 c) d hd' u hu v hv e k
  rw [scaled_eq,scaled_eq,hf]
  simp only [Nat.mul_assoc]
  exact H.scale _


lemma curve_mono (r : Profile15) (a : ℕ) : Monotone (curve r a) := by
  intro i j hij
  unfold curve
  split
  · exact le_rfl
  · apply Nat.div_le_div_right
    exact Nat.sub_le_sub_right (Nat.add_le_add_right
      (sum_le_sum fun _ _ => Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hij _)) _) _

def PositiveTests (r : Profile15) :=
  ∀ a ∈ choices, 0 < a → ∀ b ∈ choices, a ≤ b → ∀ d : ℕ, (d = 1 ∨ d = 4) →
    ∀ u < 12, ∀ v < 9, ∀ e : Fin 2, ∀ k : Fin 3,
      LocalTest (curve r a) (fun n => d * curve r b n)
        (1+e.val+(v+1)*k.val) (u+1) ((u+1)*(v+1))

theorem fill_zero {r : Profile15} (h : PositiveTests r) : CurveTests r := by
  intro a ha b hb hab d hd u hu v hv e k
  by_cases hh : 0 < a
  · exact h _ ha hh _ hb hab d hd u hu v hv e k
  have hm (n m : ℕ) : d * curve r b n ≤ d * curve r b (n+m) :=
    Nat.mul_le_mul_left _ (curve_mono r b (Nat.le_add_right ..))
  rw [Nat.eq_zero_of_not_pos hh, show curve r 0 = (fun _ => 0) by simp [curve]]
  exact ⟨le_rfl,hm _ _,Nat.zero_le _,Nat.zero_le _,Or.inr ⟨hm _ _,hm _ _,Nat.zero_le _⟩⟩

theorem reduce_continuation {g w : ℕ} (hw : (g,w) ∈ maps18) (r : Profile15)
    (hp : PositiveTests r) (p : Places) :
    continuation18 g r p =
      (univ.filter fun q : Quad => q.2.1 ∈ (kept w p.1).toFinset).sup
        (fun q => rawShort (frame16 (g/560)) 12 9 (tariff18 g (frame16 (g/560)) r) q p) :=
  restricted hw _ p (curve_prices (fill_zero hp) g p)

end
end OddCoverRows18
#print axioms OddCoverRows18.bare_eq
#print axioms OddCoverRows18.curve_prices
#print axioms OddCoverRows18.reduce_continuation
