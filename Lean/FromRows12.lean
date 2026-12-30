import Plane12
import Word12

/-! The remaining hypotheses are geometric and analytic estimates for layouts.
There is no axiom identifying an external program with a kernel calculation. -/

namespace OddCoverMixed
open Finset OddCoverBridge OddCoverLive OddCoverWords
noncomputable section
variable {n : ℕ}

def amount (z : ℕ) (i : Fin 140) : ℝ :=
  (bill (readAt i.val z) : ℝ)/1000000000
def supportMass (z : ℕ) (i : Fin 140) : ℝ :=
  (funds (readAt i.val z) : ℝ)/120000

lemma compare {z : ℕ} (h : check 140 z = true) (i : Fin 140) :
    amount z i < supportMass z i := by
  have aux : (120000:ℝ)*bill (readAt i.val z) < 1000000000*funds (readAt i.val z) :=
    by exact_mod_cast checked h i.isLt
  unfold amount supportMass
  linarith

/-- Every vertex must refer to the same observed configuration, with one
fixed weighting m. Scale includes the interpolation coefficient, the units
of the 45-cell and any rescaling to a common upper ratio. -/
structure Realization (rows : List ℕ) (d t : Table n) where
  a : ℕ
  b : ℕ
  s : ℕ
  U : Finset Point
  m : Mix
  ha : ∀ k, d k 0 ≤ a+3
  hb : ∀ k, d k 1 ≤ b+2
  ready : Prepared d t a b s U
  row : ℕ
  belongs : row ∈ rows
  scale : Fin 140 → ℝ
  nonneg : ∀ i, 0 ≤ scale i
  upper : (∑ z ∈ U, m.bill d t z) ≤ ∑ i, scale i * amount row i
  lower : (∑ i, scale i * supportMass row i) ≤
    (∑ z ∈ U, m.mass z) - (cost s : ℝ) * (3^a * 5^b) / 8

def CoversLayouts (rows : List ℕ) : Prop :=
  ∀ (n : ℕ) (d t : Table n), Function.Injective d → (∀ k, d k ≠ 0) →
    Nonempty (Realization rows d t)

theorem from_rows {rows : List ℕ} (hr : rows.all (check 140) = true)
    (h : CoversLayouts rows) {L : ℕ} {a : Fin L → ℤ} {m : Fin L → ℕ} (c : Cover a m) :
    10 ≤ (univ.lcm m).primeFactors.card := by
  refine rank_ten ?_ c
  rintro ⟨n,d,t,hi,hn,hc⟩
  obtain ⟨R⟩ := h n d t hi hn
  have hd := List.all_eq_true.mp hr _ R.belongs
  have hb := plane_bound R.a R.b R.s R.U R.m hi (show AllWords d t from hc) R.ha R.hb R.ready
  apply (not_le_of_gt hb)
  exact R.upper.trans ((sum_le_sum (fun i _ =>
    mul_le_mul_of_nonneg_left (compare hd i).le (R.nonneg i))).trans R.lower)

end
end OddCoverMixed
#print axioms OddCoverMixed.from_rows
