import Grow15

/-! Exact compression of a single cofactor's weighted continuation.
After growing the cutoff, the only states to enumerate have product <16.
Remaining mass at every larger product goes to state 16. The acceptance
threshold d can exceed 16. -/
namespace OddCoverSlots
open Finset OddCoverLive OddCoverAnalytic
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 4000
variable {ι : Type*}

def survival (p : ℕ) (c : ℝ) (j : ℕ) : ℝ :=
  if j = 0 then 1 else c/(p:ℝ)^j

def collapse (p : ℕ) (c : ℝ) (d m : ℕ) (G : ℕ → ℝ) : ℝ :=
  (∑ j ∈ Ico d (15/m), density15 p c j * G (m*(j+1))) +
    survival p c (max d (15/m)) * G 16

lemma prod_short {m j : ℕ} (hm : 0 < m) :
    j < 15 / m ↔ m * (j + 1) < 16 := by
  rw [show j < 15/m ↔ j+1 ≤ 15/m by omega,Nat.le_div_iff_mul_le hm,mul_comm (j+1)]
  omega

lemma survival_mass (q : Axis ι) {d : ℕ} (hd : d ≤ q.H) :
    (∑ j ∈ q.levels, if d ≤ j then q.law 1 j else 0) =
      survival q.p q.c d := by
  rw [q.marginal _ d hd, Axis.tail,if_pos hd]
  rfl

theorem collapse_eq (q : Axis ι) {m d : ℕ} (hm : 0 < m) (hd : d ≤ q.H)
    (hh : 15/m ≤ q.H) (G : ℕ → ℝ) :
    (∑ j ∈ q.levels, q.law 1 j * (if d ≤ j then G (min 16 (m*(j+1))) else 0)) =
      collapse q.p q.c d m G := by
  have he (j : ℕ) : q.law 1 j * (if d ≤ j then G (min 16 (m*(j+1))) else 0) =
      (if d ≤ j ∧ j < 15/m then density15 q.p q.c j * G (m*(j+1)) else 0) +
      (if max d (15/m) ≤ j then q.law 1 j else 0) * G 16 := by
    by_cases h : d ≤ j
    · rw [if_pos h]
      rcases lt_or_ge j (15/m) with hs|hs
      · rw [if_pos (And.intro h hs),if_neg (by omega : ¬max d (15/m) ≤ j),
          min_eq_right ((prod_short hm).mp hs).le,zero_mul,add_zero,
          law_inside q (hs.trans_le hh)]
      · have ht : 16 ≤ m*(j+1) := not_lt.mp (mt (prod_short hm).mpr (not_lt.mpr hs))
        rw [if_pos (max_le h hs),if_neg (by omega : ¬(d ≤ j ∧ j < 15/m)),
          min_eq_left ht,zero_add]
    · rw [if_neg h,if_neg (by omega : ¬(d ≤ j ∧ j < 15/m)),
        if_neg (by omega : ¬max d (15/m) ≤ j),mul_zero,zero_mul,add_zero]
  have hf : q.levels.filter (fun j => d ≤ j ∧ j < 15/m) = Ico d (15/m) := by
    ext j
    simp only [Axis.levels,mem_filter,mem_range,mem_Ico]
    omega
  simp only [he,sum_add_distrib,← sum_mul]
  rw [survival_mass q (max_le hd hh),← sum_filter,hf,collapse]

lemma truncate_prod {m : ℕ} (j : ℕ) :
    min 16 (m*(j+1)) = min 16 ((min 16 m)*(j+1)) := by
  by_cases h : m ≤ 16
  · rw [min_eq_right h]
  · have hh : 16 ≤ m := by omega
    rw [min_eq_left hh,
      min_eq_left (hh.trans (Nat.le_mul_of_pos_right m (Nat.succ_pos j))),
      min_eq_left (Nat.le_mul_of_pos_right _ (Nat.succ_pos j))]

theorem grow_collapse (N : ℕ) (hN : 15 ≤ N) (q : Axis ι) {m d : ℕ}
    (hm : 0 < m) (hd : d ≤ q.H) (G : ℕ → ℝ) :
    (∑ j ∈ (grow N q).levels, (grow N q).law 1 j *
      (if d ≤ j then G (min 16 (m*(j+1))) else 0)) =
      collapse q.p q.c d (min 16 m) G := by
  have h1 : 0 < min 16 m := by omega
  have h2 : d ≤ (grow N q).H := hd.trans (le_max_right _ _)
  have h3 : 15/(min 16 m) ≤ (grow N q).H :=
    (Nat.div_le_self _ _).trans (hN.trans (le_max_left _ _))
  refine Eq.trans ?_ (collapse_eq _ h1 h2 h3 G)
  refine sum_congr rfl fun j _ => ?_
  rw [truncate_prod]

end
end OddCoverSlots
#print axioms OddCoverSlots.collapse_eq
#print axioms OddCoverSlots.grow_collapse
