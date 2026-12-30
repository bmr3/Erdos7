import Mixed12
import Price12
import Integral11

/-! Bounding the weighted mass lost to all remaining 3,5-only boxes. -/
namespace OddCoverMixed
open Finset OddCoverLive OddCoverIntegral OddCoverBridge
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000
variable {n : ℕ} {d t : Table n}

abbrev Point := ℕ × ℕ

def Prepared (d t : Table n) (a b s : ℕ) (U : Finset Point) :=
  U ⊆ plane a b ∧ ∀ z ∈ U, ∀ k, Pure d k → Anchor d t z.1 z.2 k →
     allowed s (d k 0) (d k 1)

lemma outside {a b s : ℕ} {U : Finset Point} (h : Prepared d t a b s U)
    {z : Point} (hz : z ∈ U) (he : z ∉ deleted a b s d t) :
    free d t z.1 z.2 := by
  intro k hk
  by_contra! h0
  have hp : Pure d k := fun i hi => Nat.eq_zero_of_le_zero (h0 i hi)
  have hz' := mem_product.mp (h.1 hz)
  apply he
  refine mem_biUnion.mpr ⟨k,mem_filter.mpr ⟨mem_univ _, hp, h.2 z hz k hp hk⟩,?_⟩
  exact mem_product.mpr ⟨mem_filter.mpr ⟨hz'.1,hk.1⟩, mem_filter.mpr ⟨hz'.2,hk.2⟩⟩

structure Mix where
  wt : Point → Fin 3 → ℝ
  off : Fin 3 → ℝ
  x : Point → ℝ
  y : Point → ℝ
  hw : ∀ z i, 0 ≤ wt z i
  hw' : ∀ z, ∑ i, wt z i ≤ 1
  ho : ∀ i, off i < 1
  hx : ∀ z, x z ≤ 4
  hy : ∀ z, y z ≤ 4

def Mix.mass (m : Mix) (z : Point) := ∑ i, m.wt z i

def knob (i : Fin 3) : ℝ := i.val+1
lemma knob_le (i : Fin 3) : knob i ≤ 3 := by fin_cases i <;> norm_num [knob]
lemma knob_lo (i : Fin 3) : 1 ≤ knob i := by fin_cases i <;> norm_num [knob]

def Mix.bill (m : Mix) (d t : Table n) (z : Point) :=
  if free d t z.1 z.2 then
    ∑ i, m.wt z i * net (explicit7 d (weights d t z.1 z.2)
      (knob i) (knob_le i) (m.x z) (m.y z)) (m.off i)
  else 0

lemma pay {a b s : ℕ} {U : Finset Point} (h : Prepared d t a b s U)
    (H : AllWords d t) (m : Mix) {z : Point} (hz : z ∈ U) :
    m.mass z ≤ m.bill d t z + if z ∈ deleted a b s d t then 1 else 0 := by
  by_cases hf : free d t z.1 z.2
  · rw [Mix.bill, if_pos hf]
    apply le_add_of_le_of_nonneg _ (by split <;> norm_num)
    unfold Mix.mass
    apply sum_le_sum
    intro i _
    apply le_mul_of_one_le_right (m.hw z i)
    apply net_ge _ (m.ho i)
    exact (anchor_price H _ hf).trans
      (price_le_explicit7 _ _ (knob_lo i) (knob_le i) (m.hx z) (m.hy z))
  · have he : z ∈ deleted a b s d t := by
      by_contra hc
      exact hf (outside h hz hc)
    rw [Mix.bill,if_neg hf,if_pos he,zero_add]
    exact m.hw' z

/-- The three correction amounts per 45-cell are 105/120, 65/120 and 41/120. -/
theorem plane_bound (a b s : ℕ) (U : Finset Point) (m : Mix)
    (hi : Function.Injective d) (H : AllWords d t)
    (ha : ∀ k, d k 0 ≤ a+3) (hb : ∀ k, d k 1 ≤ b+2)
    (h : Prepared d t a b s U) :
    (∑ z ∈ U, m.mass z) - (cost s : ℝ) * (3^a * 5^b) / 8 <
      ∑ z ∈ U, m.bill d t z := by
  have aux := sum_le_sum (s := U) fun z hz => pay h H m hz
  rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul, mul_one] at aux
  have hsub : U.filter (fun z => z ∈ deleted a b s d t) ⊆ deleted a b s d t :=
    fun _ hz => (mem_filter.mp hz).2
  have ht := lt_of_le_of_lt (Nat.mul_le_mul_left 8 (card_le_card hsub)) (budget a b s d t hi ha hb)
  have ht' : (8:ℝ)*((U.filter fun z => z ∈ deleted a b s d t).card : ℝ) <
      (cost s : ℝ)*(3^a * 5^b) := by exact_mod_cast ht
  linarith

end
end OddCoverMixed
#print axioms OddCoverMixed.plane_bound
