import Offset13

/-!
# Eliminating the heights in the constant contribution

For state count M, take the full ordinary geometric expectation of the
future excess charges. As a function of M this is increasing and affine
above 16, the largest later-prime threshold. A truncated law with its
last atom and a single first-moment correction suffice to compute it.
-/
namespace OddCoverAnalytic
open Finset OddCoverLive OddCoverSplit OddCoverMixed
noncomputable section
set_option maxHeartbeats 1200000
variable {ι : Type*}

def Stable (f : ℕ → ℝ) : Prop :=
  (∀ m n, 0 < m → m ≤ n → f m ≤ f n) ∧
  ∃ a b : ℝ, 0 ≤ a ∧ ∀ n : ℕ, 16 ≤ n → f n = a*n+b

def trunc (q : Axis ι) : Axis ι :=
  { q with H := 16, d := fun _ => 0, hd := fun _ => Nat.zero_le _ }

def adj (q : Axis ι) (j : ℕ) : ℝ := q.c / ((q.p:ℝ)^j * ((q.p:ℝ) - 1))

def ordinary (q : Axis ι) (f : ℕ → ℝ) (m : ℕ) : ℝ :=
  (∑ j ∈ (trunc q).levels, (trunc q).law 1 j * f (m*(j+1))) +
  adj q 16 * (f (m*18) - f (m*17))

lemma adj_nn (q : Axis ι) (j : ℕ) : 0 ≤ adj q j := by
  have hp : (1:ℝ) < q.p := by exact_mod_cast q.hp
  exact div_nonneg q.hc (mul_nonneg (pow_nonneg q.pposR.le _) (by linarith))

lemma adj_diff (q : Axis ι) (j : ℕ) : adj q j - adj q (j+1) = q.c/(q.p:ℝ)^(j+1) := by
  have hp : (1:ℝ) < q.p := by exact_mod_cast q.hp
  have h := q.pposR
  have h' : (q.p:ℝ)-1 ≠ 0 := by linarith
  unfold adj
  rw [pow_succ]
  field_simp

lemma by_parts (q : Axis ι) (g : ℕ → ℝ) :
    (∑ j ∈ q.levels, q.law 1 j * g j) =
      g 0 + ∑ j ∈ range q.H, (q.c/(q.p:ℝ)^(j+1)) * (g (j+1)-g j) := by
  have point (j : ℕ) :
      q.law 1 j * g j = (q.tail 1 j * g j - q.tail 1 (j+1) * g (j+1)) +
        q.tail 1 (j+1) * (g (j+1)-g j) := by unfold Axis.law; ring
  have eq (j : ℕ) (hj : j ∈ range q.H) :
      q.tail 1 (j+1) * (g (j+1)-g j) = q.c/(q.p:ℝ)^(j+1) * (g (j+1)-g j) := by
    have h : j+1 ≤ q.H := mem_range.mp hj
    simp [Axis.tail,h]
  simp only [Axis.levels, point, sum_add_distrib]
  rw [sum_range_sub' (fun j => q.tail 1 j * g j), sum_range_succ,
    sum_congr rfl eq]
  simp [Axis.tail]

lemma full_dominates (q : Axis ι) (g : ℕ → ℝ) (hg : ∀ j, g j ≤ g (j+1))
    (ht : ∀ j, 16 ≤ j → g (j+1)-g j = g 17 - g 16) :
    (∑ j ∈ q.levels, q.law 1 j * g j) ≤
      (∑ j ∈ (trunc q).levels, (trunc q).law 1 j * g j) +
      adj q 16 * (g 17 - g 16) := by
  rw [by_parts, by_parts, add_assoc]
  refine add_le_add le_rfl ?_
  let v (j : ℕ) := (q.c/(q.p:ℝ)^(j+1)) * (g (j+1)-g j)
  change ∑ j ∈ range q.H, v j ≤ (∑ j ∈ range 16, v j) + adj q 16 * (g 17 - g 16)
  have nn := sub_nonneg.mpr (hg 16)
  rcases le_total q.H 16 with h|h
  · exact le_add_of_le_of_nonneg
      (sum_le_sum_of_subset_of_nonneg (range_mono h) (fun j _ _ =>
        mul_nonneg (div_nonneg q.hc (pow_nonneg q.pposR.le _)) (sub_nonneg.mpr (hg _))))
      (mul_nonneg (adj_nn q _) nn)
  · rw [← sum_range_add_sum_Ico _ h]
    apply add_le_add le_rfl
    have eq (j : ℕ) (hj : j ∈ Ico 16 q.H) :
        v j = adj q j * (g 17-g 16) - adj q (j+1) * (g 17-g 16) := by
      unfold v
      rw [ht j (mem_Ico.mp hj).1, ← sub_mul, adj_diff]
    rw [sum_congr rfl eq, sum_Ico_eq_sub _ h,
        sum_range_sub' (fun i => adj q i * (g 17-g 16)),
        sum_range_sub' (fun i => adj q i * (g 17-g 16))]
    linarith [mul_nonneg (adj_nn q q.H) nn]

lemma ordinary_bound (q : Axis ι) {f : ℕ → ℝ} (hf : Stable f) {m : ℕ} (hm : 0 < m) :
    (∑ j ∈ q.levels, q.law 1 j * f (m*(j+1))) ≤ ordinary q f m := by
  refine full_dominates q (fun j => f (m*(j+1))) ?_ ?_
  · intro j
    exact hf.1 _ _ (Nat.mul_pos hm (Nat.succ_pos _))
      (Nat.mul_le_mul_left m (Nat.le_succ _))
  · intro j hj
    obtain ⟨a,b,_,ha⟩ := hf.2
    have step (i : ℕ) (hi : 16 ≤ i) : 16 ≤ m*i := hi.trans (Nat.le_mul_of_pos_left i hm)
    dsimp only
    rw [ha _ (step _ (by omega)), ha _ (step _ (by omega)),
       ha _ (step _ (by omega)), ha _ (step _ (by omega))]
    push_cast
    ring

lemma stable_ordinary (q : Axis ι) {f : ℕ → ℝ} (hf : Stable f) : Stable (ordinary q f) := by
  obtain ⟨a,b,ha,hf'⟩ := hf.2
  have inc (m : ℕ) (hm : 0 < m) : f (m*18) - f (m*17) = a*m := by
    have h (i : ℕ) (hi : 16 ≤ i) : 16 ≤ m*i := hi.trans (Nat.le_mul_of_pos_left i hm)
    rw [hf' _ (h 18 (by decide)), hf' _ (h 17 (by decide))]
    push_cast
    ring
  constructor
  · intro m n hm hmn
    unfold ordinary
    rw [inc m hm, inc n (hm.trans_le hmn)]
    refine add_le_add ?_ (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hmn) ha) (adj_nn q _))
    exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
      (hf.1 _ _ (Nat.mul_pos hm (Nat.succ_pos _)) (Nat.mul_le_mul_right _ hmn))
      ((trunc q).law_nonneg (trunc q).total j hj)
  · let c := (trunc q).law 1
    let S := (trunc q).levels
    refine ⟨(∑ j ∈ S, c j * (a*((j:ℝ)+1))) + adj q 16 * a, ∑ j ∈ S, c j*b, ?_, ?_⟩
    · exact add_nonneg (sum_nonneg fun j hj => mul_nonneg
        ((trunc q).law_nonneg (trunc q).total j hj) (mul_nonneg ha (by positivity)))
        (mul_nonneg (adj_nn q _) ha)
    intro n hn
    have eq (j : ℕ) (hj : j ∈ S) : c j * f (n*(j+1)) =
        c j * (a*((j:ℝ)+1)) * n + c j*b := by
      rw [hf' _ (hn.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos j)))]
      push_cast
      ring
    change (∑ j ∈ S, c j * f (n*(j+1))) + _ = _
    rw [sum_congr rfl eq, sum_add_distrib, ← sum_mul, inc n (by omega)]
    ring

end
end OddCoverAnalytic
#print axioms OddCoverAnalytic.full_dominates
#print axioms OddCoverAnalytic.ordinary_bound
#print axioms OddCoverAnalytic.stable_ordinary
