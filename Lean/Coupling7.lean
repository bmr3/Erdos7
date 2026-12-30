import Mathlib.Analysis.Convex.Jensen
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/-!
# Coupling within one layer of the rank-nine estimate

A member of a group is a whole placement vector. The score of the vector of
total loads can average a convex function over sites. Thus the representative
chosen for a group is shared by all sites. The groups themselves use independent
uniform choices. The first slots in three groups can be kept fixed across layers.
-/
namespace OddCoverCoupling
open Finset
noncomputable section

/-- A weighted score is convex even if the weights are unnormalized. -/
theorem convex_score {Ω : Type*} (S : Finset Ω) (p : Ω → ℝ)
    (hp : ∀ z ∈ S, 0 ≤ p z) (f : ℝ → ℝ) (hf : ConvexOn ℝ Set.univ f) :
    ConvexOn ℝ Set.univ (fun x : Ω → ℝ => ∑ z ∈ S, p z * f (x z)) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ r s hr hs hrs
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun z hz => ?_
  have h := mul_le_mul_of_nonneg_left
    (hf.2 (Set.mem_univ (x z)) (Set.mem_univ (y z)) hr hs hrs) (hp z hz)
  simp only [smul_eq_mul] at h
  apply h.trans_eq
  ring

/-- Uniform choice from the first n slots. -/
def avg (n : ℕ) (f : ℕ → ℝ) : ℝ := (n : ℝ)⁻¹ * ∑ i ∈ range n, f i

/-- True retains the prescribed first slot. False frees the choice.
The respective probabilities are 1/(n+1) and n/(n+1). -/
def mix (n : ℕ) (M : Bool → ℝ) : ℝ :=
  ((n : ℝ)+1)⁻¹ * (M true + n * M false)

lemma avg_mono (n : ℕ) {f g : ℕ → ℝ} (h : ∀ i < n, f i ≤ g i) :
    avg n f ≤ avg n g :=
  mul_le_mul_of_nonneg_left (sum_le_sum fun i hi => h i (mem_range.mp hi)) (by positivity)

/-- Relaxing every slot to a common upper bound. -/
lemma avg_free {n : ℕ} (hn : 0 < n) {f : ℕ → ℝ} {m : ℝ} (h : ∀ i < n, f i ≤ m) :
    avg n f ≤ m := by
  apply (avg_mono n (g := fun _ => m) h).trans_eq
  have h₀ : (n : ℝ) ≠ 0 := by positivity
  simp [avg, h₀]

/-- If another slot repeats the first one, it can still be bounded by the free maximum. -/
lemma avg_first (n : ℕ) {f : ℕ → ℝ} {M : Bool → ℝ}
    (h : ∀ i < n+1, f i ≤ M (i == 0)) :
    avg (n+1) f ≤ mix n M := by
  apply (avg_mono (n+1) (g := fun i => M (i == 0)) h).trans_eq
  simp [avg, mix, sum_range_succ', add_comm]

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Load vector before and after selecting one slot, respectively. -/
def total (n : ℕ) (g : ℕ → E) : E := ∑ i ∈ range n, g i

def pick (n : ℕ) (g : ℕ → E) (i : ℕ) : E := (n : ℝ) • g i

lemma translate {F : E → ℝ} (hF : ConvexOn ℝ Set.univ F) (d : E) :
    ConvexOn ℝ Set.univ (fun x => F (x+d)) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ r s hr hs hrs
  have h := hF.2 (Set.mem_univ (x+d)) (Set.mem_univ (y+d)) hr hs hrs
  rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hrs, one_smul] at h
  exact h

/-- Jensen with one representative for the whole group. -/
theorem one_group {F : E → ℝ} (hF : ConvexOn ℝ Set.univ F)
    (b : E) {n : ℕ} (hn : 0 < n) (g : ℕ → E) :
    F (b + total n g) ≤ avg n (fun i => F (b + pick n g i)) := by
  have h₀ : (n : ℝ) ≠ 0 := by positivity
  have hsum : ∑ _i ∈ range n, (n : ℝ)⁻¹ = 1 := by simp [h₀]
  have h := hF.map_sum_le (p := fun i => b + pick n g i) (fun _ _ => by positivity)
    hsum (fun _ _ => Set.mem_univ _)
  rw [show (∑ i ∈ range n, (n : ℝ)⁻¹ • (b + pick n g i)) = b + total n g from by
    simp only [pick, smul_add, smul_smul, inv_mul_cancel₀ h₀, one_smul]
    rw [sum_add_distrib, ← sum_smul, hsum, one_smul]
    rfl] at h
  simpa only [avg, mul_sum, smul_eq_mul] using h

/-- Independent choices in four groups of arbitrary positive sizes. -/
theorem four_groups {F : E → ℝ} (hF : ConvexOn ℝ Set.univ F)
    (b : E) {r c d s : ℕ} (hr : 0 < r) (hc : 0 < c) (hd : 0 < d) (hs : 0 < s)
    (R C D S : ℕ → E) :
    F (b + total r R + total c C + total d D + total s S) ≤
      avg r (fun i => avg c (fun j => avg d (fun k => avg s (fun l =>
        F (b + pick r R i + pick c C j + pick d D k + pick s S l))))) := by
  have h₁ := translate hF (total s S)
  have h₂ := translate h₁ (total d D)
  have h₃ := translate h₂ (total c C)
  apply (one_group h₃ b hr R).trans
  refine avg_mono r fun i _ => ?_
  apply (one_group h₂ (b + pick r R i) hc C).trans
  refine avg_mono c fun j _ => ?_
  apply (one_group h₁ (b + pick r R i + pick c C j) hd D).trans
  exact avg_mono d fun k _ =>
    one_group hF (b + pick r R i + pick c C j + pick d D k) hs S

/-- The three Boolean flags indicate which of row, column and block retains
its prescribed first placement. For each flag pattern M can be the maximum
over the remaining choices, with the singleton placement always free. -/
theorem layer_bound {F : E → ℝ} (hF : ConvexOn ℝ Set.univ F)
    (b : E) (u v : ℕ) (R C D S : ℕ → E) (M : Bool → Bool → Bool → ℝ)
    (hM : ∀ i < u+1, ∀ j < v+1, ∀ k < v+1, ∀ l < (u+1)*(v+1),
      F (b + pick (u+1) R i + pick (v+1) C j + pick (v+1) D k +
        pick ((u+1)*(v+1)) S l) ≤ M (i == 0) (j == 0) (k == 0)) :
    F (b + total (u+1) R + total (v+1) C + total (v+1) D +
      total ((u+1)*(v+1)) S) ≤ mix u (fun x => mix v (fun y => mix v (M x y))) := by
  have hs : 0 < (u+1)*(v+1) := by positivity
  apply (four_groups hF b (Nat.succ_pos u) (Nat.succ_pos v) (Nat.succ_pos v) hs R C D S).trans
  refine avg_first u fun i hi => ?_
  refine avg_first v fun j hj => ?_
  refine avg_first v fun k hk => ?_
  exact avg_free hs (hM i hi j hj k hk)

omit [AddCommGroup E] [Module ℝ E] in
/-- The prescribed vector occurs with probability at least the weight of slot zero. -/
lemma first_probability [DecidableEq E] (n : ℕ) (g : ℕ → E) :
    1 / ((n : ℝ)+1) ≤ avg (n+1) (fun i => if g i = g 0 then 1 else 0) := by
  rw [one_div, avg, Nat.cast_add, Nat.cast_one, sum_range_succ']
  simp only [if_true]
  exact le_mul_of_one_le_right (by positivity)
    (le_add_of_nonneg_left (sum_nonneg fun i _ => by split <;> norm_num))

/-- A prescribed placement or the maximum over a finite set of choices. -/
def best (A : Finset E) (a : E) (ha : a ∈ A) (fixed : Bool) (f : E → ℝ) : ℝ :=
  if fixed then f a else A.sup' ⟨a, ha⟩ f

omit [AddCommGroup E] [Module ℝ E] in
lemma le_best (A : Finset E) (g : ℕ → E) (h₀ : g 0 ∈ A) (i : ℕ)
    (hi : g i ∈ A) (f : E → ℝ) : f (g i) ≤ best A (g 0) h₀ (i == 0) f := by
  by_cases h : i = 0
  · simp [best, h]
  · simp only [best, beq_iff_eq, if_neg h]
    exact le_sup' f hi

/-- An explicit upper bound with eight flag patterns and exact finite maxima.
The same b and the same prescribed vectors can be used across different layers. -/
theorem layer_max {F : E → ℝ} (hF : ConvexOn ℝ Set.univ F)
    (b : E) (u v : ℕ) (R C D S : ℕ → E) (rows cols blocks sites : Finset E)
    (hR : ∀ i < u+1, R i ∈ rows) (hC : ∀ j < v+1, C j ∈ cols)
    (hD : ∀ k < v+1, D k ∈ blocks) (hS : ∀ l < (u+1)*(v+1), S l ∈ sites) :
    F (b + total (u+1) R + total (v+1) C + total (v+1) D +
      total ((u+1)*(v+1)) S) ≤
    mix u fun x => mix v fun y => mix v fun z =>
      best rows (R 0) (hR 0 (Nat.succ_pos _)) x fun r =>
      best cols (C 0) (hC 0 (Nat.succ_pos _)) y fun c =>
      best blocks (D 0) (hD 0 (Nat.succ_pos _)) z fun d =>
      sites.sup' ⟨S 0, hS 0 (by positivity)⟩ fun s =>
        F (b + ((u+1 : ℕ) : ℝ) • r + ((v+1 : ℕ) : ℝ) • c + ((v+1 : ℕ) : ℝ) • d +
          (((u+1)*(v+1) : ℕ) : ℝ) • s) := by
  apply layer_bound hF
  intro i hi j hj k hk l hl
  apply le_trans _ (le_best rows R _ i (hR i hi) _)
  apply le_trans _ (le_best cols C _ j (hC j hj) _)
  apply le_trans _ (le_best blocks D _ k (hD k hk) _)
  exact le_sup' (fun s => F (b + pick (u+1) R i + pick (v+1) C j +
      pick (v+1) D k + (((u+1)*(v+1) : ℕ) : ℝ) • s)) (hS l hl)

/-- Evaluating a singleton placement needs only the gain at its site. -/
theorem singleton_gain {Ω : Type*} [DecidableEq Ω] (A : Finset Ω) (p x : Ω → ℝ)
    (f : ℝ → ℝ) (c : ℝ) (s : Ω) (hs : s ∈ A) :
    ∑ z ∈ A, p z * f (x z + c * (if z = s then 1 else 0)) =
      ∑ z ∈ A, p z * f (x z) + p s * (f (x s + c) - f (x s)) := by
  have h : (∑ z ∈ A, if z = s then p z * (f (x z + c) - f (x z)) else 0) =
      p s * (f (x s + c) - f (x s)) := by simp [hs]
  rw [← h, ← sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  by_cases hzs : z = s <;> simp [hzs]
  ring

end
end OddCoverCoupling
#print axioms OddCoverCoupling.convex_score
#print axioms OddCoverCoupling.one_group
#print axioms OddCoverCoupling.four_groups
#print axioms OddCoverCoupling.layer_bound
#print axioms OddCoverCoupling.first_probability
#print axioms OddCoverCoupling.layer_max
#print axioms OddCoverCoupling.singleton_gain
