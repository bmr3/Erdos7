import Checks16
import Classes17
import Fuel17

/-! One unconditioned table of 140 upper costs suffices for every group.
The reserve and mixture comparisons are proved unconditionally. -/
namespace OddCoverPacked
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverGroups OddCoverSlots
  OddCoverInteger OddCoverCoarse OddCoverSummary
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
attribute [local irreducible] coarseRows middleRows ordinaryRows groups17 costWord fuelWord

lemma sum_fin17 {n : ℕ} (f : Fin n → ℕ) :
    ((List.finRange n).map f).sum = ∑ i, f i := by
  rw [← List.sum_toFinset f (List.nodup_finRange n),List.toFinset_finRange]

lemma fuel_reserve (s : ℕ) (p : Places) : fuel s p = reserveN (frame16 s) p := by
  unfold fuel reserveN
  rw [Frame.active,cells,Finset.sum_filter,Fintype.sum_prod_type]
  simp only [sum_fin17]
  rfl

theorem reserves17 (s : ℕ) (p : Places) :
    slot (fuelWord s) (index p) = reserveN (frame16 s) p :=
  (fuel_eq s p).trans (fuel_reserve s p)

lemma fast_word (x : ℕ) (v t : Places) :
    fastBlend v t (fun p => slot x (index p)) =
      blendValue v.1.val v.2.1.val v.2.2.val t.1.val t.2.1.val t.2.2.val x := by rfl

lemma fast_mono (v t : Places) {X Y : Places → ℕ} (h : ∀ p, X p ≤ Y p) :
    fastBlend v t X ≤ fastBlend v t Y := by
  let y (f : Places → ℕ) (l : Row) :=
    4*(4*f (l,v.2.1,v.2.2) + f (l,v.2.1,t.2.2)) +
      (4*f (l,t.2.1,v.2.2) + f (l,t.2.1,t.2.2))
  have hy (l : Row) : y X l ≤ y Y l := by
    unfold y
    exact Nat.add_le_add
      (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ (h _)) (h _)))
      (Nat.add_le_add (Nat.mul_le_mul_left _ (h _)) (h _))
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (hy v.1)) (hy t.1)

def ceilingCost (g : ℕ) (p : Places) := slot (costWord g) (index p)

/-- For each direct initial record and every residual vertex, the proposed
upper cost after mixing obeys the recorded ratio with the actual reserve. -/
theorem blends17 (x : ℕ) (hx : x ∈ coarseRows) (t : Places) :
    120000 * fastBlend (decodeV16 (idx x).2.2) t (ceilingCost (tableKey x)) ≤
      ceiling x * fastBlend (decodeV16 (idx x).2.2) t (reserveN (frame16 (idx x).1)) := by
  have he : reserveN (frame16 (idx x).1) =
      fun p => slot (fuelWord (idx x).1) (index p) := funext fun p => (reserves17 _ p).symm
  unfold ceilingCost
  rw [he, fast_word, fast_word]
  exact residual_bound _ hx _ _ _ t.1.isLt t.2.1.isLt t.2.2.isLt

def baseTable (T : TableRates) (s j b : ℕ) :=
  let F := frame16 s
  let q := decodeQ16 j
  let W := basicRule F q b mainW main_small
  baseCostN F (priceTable W mainW T) (massTable T {1}) q

def CostCaps17 (T : TableRates) :=
  ∀ g ∈ groups17, ∀ t : Places, baseTable T (g/560) (g/2%280) (g%2) t ≤ ceilingCost g t

lemma tableKey_eq (x : ℕ) :
    tableKey x / 560 = (idx x).1 ∧ tableKey x / 2 % 280 = (idx x).2.1 ∧
      tableKey x % 2 = OddCoverSummary.discount x := by
  simp only [tableKey,idx,OddCoverSummary.discount]
  omega

theorem initial_of_costs {T : TableRates} (h : CostCaps17 T) :
    ∀ x ∈ coarseRows, priceTest T 0 x := by
  intro x hx
  obtain ⟨hs,hj,hb⟩ := tableKey_eq x
  have hc := h _ (groups_complete _ hx)
  rw [hs,hj,hb] at hc
  change initialTest T (frame16 (idx x).1) (decodeV16 (idx x).2.2) (decodeQ16 (idx x).2.1)
    (OddCoverSummary.discount x) (ceiling x)
  intro t
  exact (Nat.mul_le_mul_left _ (fast_mono _ t hc)).trans (blends17 _ hx t)

theorem checks_of_costs {T : TableRates} (h : CostCaps17 T)
    (hm : ∀ x ∈ middleRows, priceTest T 1 x)
    (ho : ∀ x ∈ ordinaryRows, priceTest T 2 x) (hs : leafTest T) : Checks16 T :=
  ⟨initial_of_costs h,hm,ho,hs⟩

end
end OddCoverPacked
#print axioms OddCoverPacked.reserves17
#print axioms OddCoverPacked.blends17
#print axioms OddCoverPacked.initial_of_costs
#print axioms OddCoverPacked.checks_of_costs
#check OddCoverPacked.blends17
