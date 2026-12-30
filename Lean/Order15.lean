import Rate15

/-! An upper bound from a distribution on orders of labels. The hypothesis
is the increasing differences property of a set function. -/
namespace OddCoverShape
open Finset OddCoverLive OddCoverMixed
open scoped Classical
noncomputable section
variable {n : ℕ}

def IncreasingDifferences (f : Finset (Fin n) → ℝ) :=
  ∀ (A B : Finset (Fin n)) (i : Fin n), A ⊆ B → i ∉ B →
    f (insert i A) - f A ≤ f (insert i B) - f B

def orderFee (f : Finset (Fin n) → ℝ) (r : Fin n → ℕ) (i : Fin n) :=
  let P := univ.filter (fun j => j ≠ i ∧ r j ≤ r i)
  f (insert i P) - f P

lemma IncreasingDifferences.bound {f : Finset (Fin n) → ℝ} (hf : IncreasingDifferences f)
    (r : Fin n → ℕ) (T : Finset (Fin n)) :
    f T - f ∅ ≤ ∑ i ∈ T, orderFee f r i := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with rfl|hne
    · simp
    obtain ⟨i,hi,hmax⟩ := exists_max_image T r hne
    have h := ih _ (erase_ssubset hi)
    let P := univ.filter (fun j => j ≠ i ∧ r j ≤ r i)
    have hu : T.erase i ⊆ P := fun j hj => by
      obtain ⟨hji,hj⟩ := mem_erase.mp hj
      exact mem_filter.mpr ⟨mem_univ _,hji,hmax j hj⟩
    have hstep : f T - f (T.erase i) ≤ orderFee f r i := by
      simpa only [insert_erase hi] using hf _ P i hu (by simp [P])
    rw [← sum_erase_add _ _ hi]
    linarith only [h,hstep]

structure OrderMix (n : ℕ) where
  size : ℕ
  p : Fin size → ℝ
  nn : ∀ j, 0 ≤ p j
  total : ∑ j, p j = 1
  rank : Fin size → Fin n → ℕ

def OrderMix.fee (M : OrderMix n) (f : Finset (Fin n) → ℝ) (i : Fin n) :=
  ∑ j, M.p j * orderFee f (M.rank j) i

lemma IncreasingDifferences.mixed {f : Finset (Fin n) → ℝ} (hf : IncreasingDifferences f)
    (M : OrderMix n) (T : Finset (Fin n)) :
    f T - f ∅ ≤ ∑ i ∈ T, M.fee f i := by
  have h := sum_le_sum (s:=univ) fun j _ =>
    mul_le_mul_of_nonneg_left (hf.bound (M.rank j) T) (M.nn j)
  rw [← sum_mul,M.total,one_mul] at h
  simp only [mul_sum] at h
  rw [sum_comm] at h
  exact h

variable {F : Frame}

def activeInput (d : Table n) (u v : ℕ) (T : Finset (Fin n)) (i : Fin n) : ℝ :=
  if i ∈ T ∧ d i 0 ≤ u+2 ∧ d i 1 ≤ v+1 then 1 else 0

lemma Inc.lift {f : (Fin n → ℝ) → ℝ} (hf : Inc f) (d : Table n) (u v : ℕ) :
    IncreasingDifferences (fun T => f (activeInput d u v T)) := by
  intro A B i h hi
  let g := activeInput d u v
  have hb (T : Finset (Fin n)) (j : Fin n) : g T j = 0 ∨ g T j = 1 := by
    unfold g activeInput
    split <;> simp
  have he (T : Finset (Fin n)) (hT : i ∉ T) :
      activeInput d u v (insert i T) = g T + g {i} := by
    funext j
    by_cases hji : j = i
    · subst j
      simp [g, activeInput,hT]
    · simp [g, activeInput,hji]
  have hle : g A ≤ g B := by
    intro j
    by_cases hA : j ∈ A
    · simp [g,activeInput,hA,h hA]
    · simp [g,activeInput,hA]
      split <;> norm_num
  have hn : 0 ≤ g {i} := by
    intro j
    simp only [Pi.zero_apply,g,activeInput]
    split <;> norm_num
  have hA : i ∉ A := fun ha => hi (h ha)
  dsimp only
  rw [he A hA, he B hi]
  refine hf _ _ _ hle hn (hb A) (hb B) ?_ ?_
  · rw [← he A hA]
    exact hb _
  · rw [← he B hi]
    exact hb _

def Site.potential (S : Site F) (a b : ℕ) (d : Table n) (s : ℕ)
    (W : Rule) (k : Fin 140) (z : Grid) (T : Finset (Fin n)) :=
  layerCharge S s z a b (fun u v => W.rate z d (activeInput d u v T)) k

lemma Site.layerPair_nn (S : Site F) (s : ℕ) (z : Grid) (a b : ℕ)
    (k : Fin 140) (u v : ℕ) : 0 ≤ S.layerPair s z a b k u v := by
  have hx (i : Row) : S.vx s z i ≤ 5/6 :=
    (OddCoverClip.horizontal_bounds _ _ (xInd_bounds z i).1 (xInd_bounds z i).2).2.1
  have hy (j : VertY) : S.vy s z j ≤ 7/10 :=
    (OddCoverClip.vertical_bounds _ _ _ (cInd_bounds z j).1 (cInd_bounds z j).2
      (bInd_bounds F z j).1 (bInd_bounds F z j).2).2
  exact mul_nonneg (clipped_nn (by decide) ((hx _).trans (by norm_num)) _ _)
    (clipped_nn (by decide) ((hy _).trans (by norm_num)) _ _)

theorem Site.potential_inc (S : Site F) (a b : ℕ) (d : Table n) (s : ℕ)
    (W : Rule) (k : Fin 140) (z : Grid) :
    IncreasingDifferences (S.potential a b d s W k z) := by
  intro A B i h hi
  simp only [Site.potential,layerCharge,← sum_sub_distrib,← mul_sub]
  refine sum_le_sum fun u _ => sum_le_sum fun v _ =>
    mul_le_mul_of_nonneg_left ?_ (S.layerPair_nn _ _ _ _ _ _ _)
  exact (W.rate_inc z d).lift d u v A B i h hi

end
end OddCoverShape
#print axioms OddCoverShape.IncreasingDifferences.mixed
#print axioms OddCoverShape.Site.potential_inc
