import Spatial10

/-!
# Finite live laws for prefix cylinders
Residues in [0,p^h) encode words from the least significant digit upward.
Weights are allowed to include fictitious labels for upper estimates.
-/
namespace OddCoverLive
open Finset
open scoped Classical
noncomputable section

variable {ι Ω : Type*}

/-- Comonotone replacement in a finite submeasure. Labels need no ordering
and may have the same cut, irrespective of the overlap of the real events. -/
theorem nested (S : Finset ι) (A : Finset Ω) (μ : Ω → ℝ) (B : Finset ℕ) (ν : ℕ → ℝ)
    (E : ι → Ω → Prop) (d : ι → ℕ) (w : ι → ℝ) (f : ℝ → ℝ)
    (hμ : ∀ z ∈ A, 0 ≤ μ z)
    (ht : ∑ z ∈ A, μ z ≤ ∑ k ∈ B, ν k)
    (hcap : ∀ i, ∑ z ∈ A, (if E i z then μ z else 0) ≤
        ∑ k ∈ B, (if d i ≤ k then ν k else 0))
    (hw : ∀ i, 0 ≤ w i) (hf : ConvexOn ℝ Set.univ f) (hm : Monotone f) (h0 : 0 ≤ f 0) :
    (∑ z ∈ A, μ z * f (∑ i ∈ S, if E i z then w i else 0)) ≤
     ∑ k ∈ B, ν k * f (∑ i ∈ S, if d i ≤ k then w i else 0) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h | h
    · subst S
      simpa only [sum_empty, ← sum_mul] using mul_le_mul_of_nonneg_right ht h0
    obtain ⟨a, ha, hmax⟩ := S.exists_max_image d h
    let T := S.erase a
    have hT : T ⊂ S := erase_ssubset ha
    let y := ∑ i ∈ T, w i
    let D := f (y + w a) - f y
    have hD : 0 ≤ D := sub_nonneg.mpr (hm (le_add_of_nonneg_right (hw a)))
    have step (z : Ω) (hz : z ∈ A) :
        μ z * f (∑ i ∈ S, if E i z then w i else 0) ≤
        μ z * f (∑ i ∈ T, if E i z then w i else 0) + (if E a z then μ z else 0)*D := by
      have hy : (∑ i ∈ T, if E i z then w i else 0) ≤ y :=
        sum_le_sum (fun i _ => by split <;> simp [hw i])
      rw [← sum_erase_add S _ ha]
      change μ z * f ((∑ i ∈ T, if E i z then w i else 0) +
        (if E a z then w a else 0)) ≤ _
      by_cases he : E a z
      · simp only [if_pos he, ← mul_add]
        exact mul_le_mul_of_nonneg_left (by
          have u := OddCoverNested.inc_mono hf hy (hw a)
          exact sub_le_iff_le_add'.mp u) (hμ z hz)
      · simp [he]
    have join (k : ℕ) :
        ν k * f (∑ i ∈ T, if d i ≤ k then w i else 0) +
        (if d a ≤ k then ν k else 0)*D =
        ν k * f (∑ i ∈ S, if d i ≤ k then w i else 0) := by
      rw [← sum_erase_add S _ ha]
      change _ = ν k * f ((∑ i ∈ T, if d i ≤ k then w i else 0) +
        (if d a ≤ k then w a else 0))
      by_cases hk : d a ≤ k
      · have hh : (∑ i ∈ T, if d i ≤ k then w i else 0) = y :=
          sum_ite_of_true (fun i h => (hmax i (hT.1 h)).trans hk) w _
        rw [hh, if_pos hk, if_pos hk]
        unfold D
        ring
      · simp [hk]
    apply (sum_le_sum step).trans
    rw [sum_add_distrib, ← sum_mul]
    apply (add_le_add (ih T hT) (mul_le_mul_of_nonneg_right (hcap a) hD)).trans_eq
    rw [sum_mul, ← sum_add_distrib]
    exact sum_congr rfl (fun k _ => join k)

/-- One axis with arbitrary finite height. Charge padding may cover e.g.
the tail of omitted pure powers. -/
structure Axis (ι : Type*) where
  p : ℕ
  H : ℕ
  d : ι → ℕ
  r : ι → ℕ
  c : ℝ
  pad : ℝ
  hp : 1 < p
  hd : ∀ i, d i ≤ H
  hc : 0 ≤ c
  hc' : c ≤ p
  hpad : 0 ≤ pad

namespace Axis
variable (q : Axis ι)

def size := q.p ^ q.H

def Hit (i : ι) (z : ℕ) : Prop := z % q.p ^ q.d i = q.r i

def words := range q.size

def levels := range (q.H+1)

lemma ppos : 0 < q.p := by have := q.hp; omega
lemma pposR : 0 < (q.p : ℝ) := by exact_mod_cast q.ppos

lemma size_pos : 0 < q.size := pow_pos q.ppos _
lemma size_posR : 0 < (q.size : ℝ) := by exact_mod_cast q.size_pos

lemma card_hit (i : ι) : (q.words.filter (q.Hit i)).card ≤ q.p ^ (q.H - q.d i) := by
  rw [← card_range (q.p ^ (q.H - q.d i))]
  apply card_le_card_of_injOn (fun x => x / q.p ^ q.d i)
  · intro x hx
    have h := mem_range.mp (mem_filter.mp hx).1
    change x < q.p ^ q.H at h
    apply mem_range.mpr
    rw [Nat.div_lt_iff_lt_mul (pow_pos q.ppos _), ← pow_add, Nat.sub_add_cancel (q.hd i)]
    exact h
  · intro x hx y hy h
    change x ∈ q.words.filter (q.Hit i) at hx
    change y ∈ q.words.filter (q.Hit i) at hy
    have u := (mem_filter.mp hx).2
    have v := (mem_filter.mp hy).2
    unfold Hit at u v
    change x / q.p ^ q.d i = y / q.p ^ q.d i at h
    calc
      x = x % q.p ^ q.d i + q.p ^ q.d i * (x / q.p ^ q.d i) :=
        (Nat.mod_add_div _ _).symm
      _ = y := by rw [u, ← v, h, Nat.mod_add_div]

lemma card_hitR (i : ι) :
    ((q.words.filter (q.Hit i)).card : ℝ) ≤ q.size / (q.p : ℝ) ^ q.d i := by
  have hp := q.pposR
  rw [le_div_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_right
    (show ((q.words.filter (q.Hit i)).card : ℝ) ≤ (q.p : ℝ) ^ (q.H - q.d i)
      by exact_mod_cast q.card_hit i) (by positivity : 0 ≤ (q.p : ℝ)^q.d i)).trans_eq
  rw [← pow_add, Nat.sub_add_cancel (q.hd i), size, Nat.cast_pow]

/-- Survival cap at depth zero is b; the positive-depth caps do not change. -/
def tail (b : ℝ) (k : ℕ) : ℝ :=
  if k ≤ q.H then (if k = 0 then b else q.c / (q.p : ℝ)^k) else 0

def law (b : ℝ) (k : ℕ) : ℝ := q.tail b k - q.tail b (k+1)

lemma tail_nonneg {b : ℝ} (hb : q.c / q.p ≤ b) (k : ℕ) : 0 ≤ q.tail b k := by
  unfold tail
  split
  · split
    · exact (div_nonneg q.hc q.pposR.le).trans hb
    · exact div_nonneg q.hc (pow_nonneg q.pposR.le _)
  · exact le_rfl

lemma law_nonneg {b : ℝ} (hb : q.c / q.p ≤ b) (k : ℕ) (hk : k ∈ q.levels) :
    0 ≤ q.law b k := by
  have hl : k ≤ q.H := Nat.le_of_lt_succ (mem_range.mp hk)
  apply sub_nonneg.mpr
  by_cases hn : k+1 ≤ q.H
  · simp only [tail, if_pos hn, if_pos hl, Nat.succ_ne_zero, if_false]
    split
    · subst k; simpa using hb
    · have h1 : (1:ℝ) ≤ q.p := by exact_mod_cast q.hp.le
      exact div_le_div_of_nonneg_left q.hc (pow_pos q.pposR _)
        (pow_le_pow_right₀ h1 (Nat.le_succ k))
  · simp only [show q.tail b (k+1) = 0 by simp [tail, hn]]
    exact q.tail_nonneg hb _

lemma marginal (b : ℝ) (d : ℕ) (hd : d ≤ q.H) :
    ∑ k ∈ q.levels, (if d ≤ k then q.law b k else 0) = q.tail b d := by
  have hF : q.levels.filter (fun k => d ≤ k) = Ico d (q.H+1) := by
    ext k
    simp [levels, and_comm]

  rw [← sum_filter, hF, sum_Ico_eq_sub _ (by omega : d ≤ q.H+1)]
  unfold law
  rw [sum_range_sub', sum_range_sub']
  simp [tail, hd]

lemma law_mass (b : ℝ) : ∑ k ∈ q.levels, q.law b k = b := by
  simpa [tail] using q.marginal b 0 (Nat.zero_le _)

end Axis
end
end OddCoverLive
#print axioms OddCoverLive.nested
#print axioms OddCoverLive.Axis.marginal
#print axioms OddCoverLive.Axis.card_hitR
