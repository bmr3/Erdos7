import Collapse15

/-! Sum the cofactor exponents on a single axis. The next state only
depends on min 2 e. At a nonterminal level j, exponents e ≥ 2 occur
exactly j - 1 times. The omitted mass of that class goes to slot 16. -/
namespace OddCoverSlots
open Finset OddCoverLive OddCoverAnalytic
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000

def mass2 (p : ℕ) (c : ℝ) (m : ℕ) : ℝ :=
  c/((p:ℝ)-1) - c/p -
    ∑ j ∈ Ico 2 (15/m), ((j-1:ℕ):ℝ) * density15 p c j

def collapse2 (p : ℕ) (c : ℝ) (m : ℕ) (G : ℕ → ℝ) : ℝ :=
  (∑ j ∈ Ico 2 (15/m), ((j-1:ℕ):ℝ) * density15 p c j * G (m*(j+1))) +
    mass2 p c m * G 16

def whole (p : ℕ) (c : ℝ) (m : ℕ) (G : ℕ → ℕ → ℝ) : ℝ :=
  collapse p c 0 m (G 0) + collapse p c 1 m (G 1) + collapse2 p c m (G 2)

def residual2 (p : ℕ) (c : ℝ) (N : ℕ) : ℝ :=
  p*c / (((p:ℝ)-1) * p^N)

lemma survival_nn {p : ℕ} {c : ℝ} (hc : 0 ≤ c) (j : ℕ) :
    0 ≤ survival p c j := by
  unfold survival
  split <;> positivity

lemma density15_nn {p : ℕ} {c : ℝ} (hp : 1 < p) (hc : 0 ≤ c) (hu : c ≤ p) (j : ℕ) :
    0 ≤ density15 p c j := by
  have h : 1 < (p:ℝ) := by exact_mod_cast hp
  unfold density15
  split
  · exact sub_nonneg.mpr ((div_le_one (by linarith : 0 < (p:ℝ))).mpr hu)
  · exact div_nonneg (mul_nonneg hc (sub_nonneg.mpr h.le)) (by positivity)

lemma collapse_nonneg (p : ℕ) (c : ℝ) (e m : ℕ) (G : ℕ → ℝ)
    (hp : 1 < p) (hc : 0 ≤ c) (hu : c ≤ p) (hm : 0 < m)
    (hG : ∀ i, 1 ≤ i → i ≤ 16 → 0 ≤ G i) : 0 ≤ collapse p c e m G := by
  refine add_nonneg (sum_nonneg fun j hj => mul_nonneg (density15_nn hp hc hu j) ?_)
    (mul_nonneg (survival_nn hc _) (hG 16 (by decide) le_rfl))
  exact hG _ (Nat.mul_pos hm (Nat.succ_pos _)) ((prod_short hm).mp (mem_Ico.mp hj).2).le

theorem collapse_mono (p : ℕ) (c : ℝ) (e m : ℕ) (G L : ℕ → ℝ)
    (hp : 1 < p) (hc : 0 ≤ c) (hu : c ≤ p) (hm : 0 < m)
    (hG : ∀ i, 1 ≤ i → i ≤ 16 → G i ≤ L i) :
    collapse p c e m G ≤ collapse p c e m L := by
  refine add_le_add (sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (density15_nn hp hc hu j))
    (mul_le_mul_of_nonneg_left (hG 16 (by decide) le_rfl) (survival_nn hc _))
  exact hG _ (Nat.mul_pos hm (Nat.succ_pos _)) ((prod_short hm).mp (mem_Ico.mp hj).2).le

lemma density15_difference {p : ℕ} (hp : 1 < p) (c : ℝ) (j : ℕ) :
    density15 p c j = survival p c j - survival p c (j+1) := by
  have h : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p by omega)
  by_cases hj : j = 0
  · simp [density15,survival,hj]
  simp only [density15,survival,if_neg hj,if_neg (Nat.succ_ne_zero _),pow_succ]
  field_simp

lemma survival_max {p : ℕ} (hp : 1 < p) (c : ℝ) (e k : ℕ) :
    survival p c (max e k) = survival p c e - ∑ j ∈ Ico e k, density15 p c j := by
  rcases le_total e k with h|h
  · rw [max_eq_right h]
    have hs := sum_Ico_sub (survival p c) h
    simp only [density15_difference hp, sum_sub_distrib] at hs ⊢
    linarith
  · rw [max_eq_left h,Ico_eq_empty_of_le h,sum_empty,sub_zero]

lemma sum_geometric2 {p N : ℕ} (hp : 1 < p) (hN : 2 ≤ N) (c : ℝ) :
    (∑ e ∈ Ico 2 N, survival p c e) + residual2 p c N = c/((p:ℝ)-1)-c/p := by
  have h1 : (1:ℝ) < p := by exact_mod_cast hp
  have h2 : 0 < (p:ℝ)-1 := sub_pos.mpr h1
  have h3 : 0 < (p:ℝ) := by linarith
  induction N, hN using Nat.le_induction with
  | base =>
    simp only [Ico_self,sum_empty,zero_add,residual2]
    field_simp
    ring
  | succ N hN ih =>
    have he : survival p c N + residual2 p c (N+1) = residual2 p c N := by
      simp only [survival,if_neg (by omega : N ≠ 0),residual2,pow_succ]
      field_simp
      ring
    rw [sum_Ico_succ_top hN,add_assoc,he,ih]

lemma triangle2 {k N : ℕ} (hk : k ≤ N) (f : ℕ → ℝ) :
    (∑ e ∈ Ico 2 N, ∑ j ∈ Ico e k, f j) =
      ∑ j ∈ Ico 2 k, ((j-1:ℕ):ℝ) * f j := by
  have hf (e : ℕ) (he : e ∈ Ico 2 N) :
      (∑ j ∈ Ico e k, f j) = ∑ j ∈ Ico 2 k, if e ≤ j then f j else 0 := by
    rw [← sum_filter]
    have he' := (mem_Ico.mp he).1
    refine sum_congr ?_ fun j _ => rfl
    ext j
    simp only [mem_Ico,mem_filter]
    omega
  rw [sum_congr rfl hf,sum_comm]
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_Ico.mp hj
  have he : (Ico 2 N).filter (fun e => e ≤ j) = Ico 2 (j+1) := by
    ext e
    simp only [mem_Ico,mem_filter]
    omega
  rw [← sum_filter,he,sum_const,Nat.card_Ico,nsmul_eq_mul,show j+1-2 = j-1 by omega]

lemma tail_mass2 {p N : ℕ} (c : ℝ) (m : ℕ) (hp : 1 < p) (hN : 2 ≤ N)
    (hk : 15/m ≤ N) :
    (∑ e ∈ Ico 2 N, survival p c (max e (15/m))) + residual2 p c N = mass2 p c m := by
  simp only [survival_max hp,sum_sub_distrib,triangle2 hk,mass2]
  linarith only [sum_geometric2 hp hN c]

lemma residual2_nn {p : ℕ} {c : ℝ} (hp : 1 < p) (hc : 0 ≤ c) (N : ℕ) :
    0 ≤ residual2 p c N := by
  have hp' : 1 < (p:ℝ) := by exact_mod_cast hp
  exact div_nonneg (by positivity) (mul_nonneg (sub_nonneg.mpr hp'.le) (by positivity))

lemma mass2_nn {p : ℕ} {c : ℝ} (hp : 1 < p) (hc : 0 ≤ c) (m : ℕ) :
    0 ≤ mass2 p c m := by
  rw [← tail_mass2 c m hp (le_max_left 2 (15/m)) (le_max_right _ _)]
  exact add_nonneg (sum_nonneg fun _ _ => survival_nn hc _) (residual2_nn hp hc _)

lemma collapse2_mono (p : ℕ) (c : ℝ) (m : ℕ) (G L : ℕ → ℝ)
    (hp : 1 < p) (hc : 0 ≤ c) (hu : c ≤ p) (hm : 0 < m)
    (hG : ∀ i, 1 ≤ i → i ≤ 16 → G i ≤ L i) :
    collapse2 p c m G ≤ collapse2 p c m L := by
  refine add_le_add (sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (Nat.cast_nonneg _) (density15_nn hp hc hu j)))
    (mul_le_mul_of_nonneg_left (hG 16 (by decide) le_rfl) (mass2_nn hp hc m))
  exact hG _ (Nat.mul_pos hm (Nat.succ_pos _)) ((prod_short hm).mp (mem_Ico.mp hj).2).le

theorem whole_mono (p : ℕ) (c : ℝ) (m : ℕ) (G L : ℕ → ℕ → ℝ)
    (hp : 1 < p) (hc : 0 ≤ c) (hu : c ≤ p) (hm : 0 < m)
    (hG : ∀ e, e ≤ 2 → ∀ i, 1 ≤ i → i ≤ 16 → G e i ≤ L e i) :
    whole p c m G ≤ whole p c m L :=
  add_le_add (add_le_add
    (collapse_mono _ _ _ _ _ _ hp hc hu hm (hG 0 (by decide)))
    (collapse_mono _ _ _ _ _ _ hp hc hu hm (hG 1 (by decide))))
    (collapse2_mono _ _ _ _ _ hp hc hu hm (hG 2 le_rfl))

theorem whole_nn (p : ℕ) (c : ℝ) (m : ℕ) (G : ℕ → ℕ → ℝ)
    (hp : 1 < p) (hc : 0 ≤ c) (hu : c ≤ p) (hm : 0 < m)
    (hG : ∀ e, e ≤ 2 → ∀ i, 1 ≤ i → i ≤ 16 → 0 ≤ G e i) :
    0 ≤ whole p c m G := by
  have h := whole_mono p c m (fun _ _ => 0) G hp hc hu hm hG
  simpa only [whole,collapse,collapse2,mul_zero,sum_const_zero,add_zero] using h

theorem sum_collapse2_eq (p : ℕ) (c : ℝ) (m N : ℕ) (G : ℕ → ℝ) (hp : 1 < p)
    (hN : 2 ≤ N) (hk : 15/m ≤ N) :
    (∑ e ∈ Ico 2 N, collapse p c e m G) + residual2 p c N * G 16 =
      collapse2 p c m G := by
  simp only [collapse,sum_add_distrib,triangle2 hk,← sum_mul]
  rw [add_assoc,← add_mul,tail_mass2 c m hp hN hk]
  simp only [collapse2,mul_assoc]

/-- Exact accounting for every sufficiently high finite cutoff. -/
theorem sum_collapse_eq (p : ℕ) (c : ℝ) (m N : ℕ) (G : ℕ → ℕ → ℝ) (hp : 1 < p)
    (hN : 2 ≤ N) (hk : 15/m ≤ N) :
    (∑ e ∈ range N, collapse p c e m (G (min 2 e))) + residual2 p c N * G 2 16 =
      whole p c m G := by
  have he : (∑ e ∈ Ico 2 N, collapse p c e m (G (min 2 e))) =
      ∑ e ∈ Ico 2 N, collapse p c e m (G 2) := by
    refine sum_congr rfl fun e he => ?_
    rw [min_eq_left (mem_Ico.mp he).1]
  rw [← sum_range_add_sum_Ico _ hN,he,add_assoc,sum_collapse2_eq p c m N _ hp hN hk]
  rw [show 2 = 1+1 by decide, sum_range_succ, sum_range_one]
  rfl

/-- The recurrence may be bounded using only states reached by collapse. -/
theorem sum_collapse_le_on (p : ℕ) (c : ℝ) (m H : ℕ) (G : ℕ → ℕ → ℝ)
    (hp : 1 < p) (hc : 0 ≤ c) (hu : c ≤ p) (hm : 0 < m)
    (hG : ∀ e, e ≤ 2 → ∀ i, 1 ≤ i → i ≤ 16 → 0 ≤ G e i) :
    (∑ e ∈ range (H+1), collapse p c e m (G (min 2 e))) ≤ whole p c m G := by
  let N := max (H+1) 15
  have hH : H+1 ≤ N := le_max_left _ _
  have h15 : 15 ≤ N := le_max_right _ _
  have hN : 2 ≤ N := by omega
  have hk : 15/m ≤ N := (Nat.div_le_self _ _).trans h15
  rw [← sum_collapse_eq p c m N G hp hN hk]
  refine le_trans (sum_le_sum_of_subset_of_nonneg (range_mono hH) ?_)
    (le_add_of_nonneg_right (mul_nonneg (residual2_nn hp hc N) (hG 2 le_rfl 16 (by decide) le_rfl)))
  exact fun i _ _ => collapse_nonneg _ _ _ _ _ hp hc hu hm (hG _ (min_le_left _ _))

/-- Arbitrary heights, with the full correction for e ≥ 2. -/
theorem sum_collapse_le (p : ℕ) (c : ℝ) (m H : ℕ) (G : ℕ → ℕ → ℝ)
    (hp : 1 < p) (hc : 0 ≤ c) (hu : c ≤ p) (hm : 0 < m) (hG : ∀ i t, 0 ≤ G i t) :
    (∑ e ∈ range (H+1), collapse p c e m (G (min 2 e))) ≤ whole p c m G :=
  sum_collapse_le_on p c m H G hp hc hu hm (fun e _ i _ _ => hG e i)

/-- When conditioning on a positive level at 7, exponents zero and one
are both accepted from level one onward. -/
def wholePos (p : ℕ) (c : ℝ) (m : ℕ) (G : ℕ → ℕ → ℝ) : ℝ :=
  collapse p c 1 m (G 0) + collapse p c 1 m (G 1) + collapse2 p c m (G 2)

theorem sum_collapse_pos_le (p : ℕ) (c : ℝ) (m H : ℕ) (G : ℕ → ℕ → ℝ)
    (hp : 1 < p) (hc : 0 ≤ c) (hu : c ≤ p) (hm : 0 < m)
    (hG : ∀ e, e ≤ 2 → ∀ i, 1 ≤ i → i ≤ 16 → 0 ≤ G e i) :
    (∑ e ∈ range (H+1), collapse p c (max 1 e) m (G (min 2 e))) ≤ wholePos p c m G := by
  have he (e : ℕ) : collapse p c (max 1 e) m (G (min 2 e)) =
      collapse p c e m (G (min 2 e)) +
        (if e = 0 then collapse p c 1 m (G 0) - collapse p c 0 m (G 0) else 0) := by
    by_cases h : e = 0
    · subst e
      simp
    · rw [if_neg h,add_zero,max_eq_right (by omega : 1 ≤ e)]
  simp only [he,sum_add_distrib,sum_ite_eq',if_pos (mem_range.mpr (Nat.succ_pos H))]
  have h := sum_collapse_le_on p c m H G hp hc hu hm hG
  unfold whole at h
  unfold wholePos
  linarith only [h]

lemma raw_geom_mass15 (p H : ℕ) (hp : 1 < p) :
    (∑ a ∈ range H, geom p a) = 1 - 1/(p:ℝ)^H := by
  have h : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p by omega)
  induction H with
  | zero => simp
  | succ H ih =>
    rw [sum_range_succ, ih, geom, pow_succ]
    field_simp
    ring

theorem sum_endpoint15 (p H s : ℕ) (b d : ℝ) (hp : 1 < p) (hb : 0 ≤ b) (hd : 0 ≤ d) :
    (∑ e ∈ range (H+1), if 2 ≤ s ∧ 0 < e then geom p (e-1)*b/d else 0) ≤
      if 2 ≤ s then b/d else 0 := by
  by_cases hs : 2 ≤ s
  · rw [sum_range_succ']
    simp only [hs,Nat.succ_pos,true_and,if_true,Nat.add_sub_cancel,lt_self_iff_false,
      if_false,add_zero,← sum_div,← sum_mul,raw_geom_mass15 p H hp]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_left hb
      (sub_le_self _ (by positivity))) hd
  · simp [hs]

end
end OddCoverSlots
#print axioms OddCoverSlots.collapse_mono
#print axioms OddCoverSlots.whole_mono
#print axioms OddCoverSlots.sum_collapse_eq
#print axioms OddCoverSlots.sum_collapse_le
#print axioms OddCoverSlots.sum_collapse_pos_le
#print axioms OddCoverSlots.sum_endpoint15
