import Bound14
import Offset13

/-! Sum the first term in marginal7. Also compare a padded later slot to
its spatial envelope whenever the slot extracts labels of one cofactor. -/
namespace OddCoverShape
open Finset OddCoverMixed OddCoverLive OddCoverAnalytic
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
variable {n a b : ℕ} {F : Frame} {d t : Table n} {w : Tail7}

def firstTerm (d t : Table n) (x y c : ℝ) (p : Point) :=
  (∑ e ∈ range (height7 d), geom7 e *
    max (completed7 d (weights d t p.1 p.2) x y e - c) 0) / (6-c)

def Region.firstBound (R : Region F d t a b) (s : ℕ) (z : Grid)
    (A : ∀ e, CofactorMarks F d t (powerTail e)) (c : ℝ) (k : Fin 140) :=
  (∑ e ∈ range (height7 d), geom7 e * layerCharge R.toSite s z a b
    (fun u v => max ((A e).envelope z u v - c) 0) k) / (6-c)

private lemma div_sum {α β : Type*} (S : Finset α) (T : Finset β)
    (q : α → ℝ) (r : β → ℝ) (g : α → β → ℝ) (D : ℝ) :
    (∑ i ∈ S, q i * ((∑ j ∈ T, r j * g i j) / D)) =
      (∑ j ∈ T, r j * (∑ i ∈ S, q i * g i j)) / D := by
  simp only [← mul_div_assoc,← sum_div,mul_sum]
  rw [sum_comm]
  exact congrArg (· / D) (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)

theorem Region.first_term_bound (R : Region F d t a b) (ha : 1 ≤ a)
    (hi : Function.Injective d) (hd : ∀ i, d i 0 ≤ a+3) (he : ∀ i, d i 1 ≤ b+2) :
    ∃ A : ∀ e, CofactorMarks F d t (powerTail e), ∀ s z, z ∈ F.active → ∀ c : ℝ, c ≤ 3 →
    R.cellCost s z (firstTerm d t
      (discount F (A 0).code z).val (discount F (A 1).code z).val c) ≤
      ∑ k, R.coeff k * R.firstBound s z A c k := by
  obtain ⟨A,hA⟩ := R.seven_hinge ha hi hd he
  refine ⟨A,fun s z hz c hc => ?_⟩
  unfold Region.cellCost firstTerm Region.firstBound
  rw [div_sum,div_sum]
  exact div_le_div_of_nonneg_right
    (sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hA s z hz e c)
      (by unfold geom7; positivity)) (by linarith)

theorem Region.padded_bound (R : Region F d t a b) (ha : 1 ≤ a) (hi : Function.Injective d)
    (s : ℕ) {z : Grid} (hz : z ∈ F.active)
    (hd : ∀ i, d i 0 ≤ a+3) (he : ∀ i, d i 1 ≤ b+2)
    (A : CofactorMarks F d t w) (q : Axis (Fin n)) (L : Finset (Fin n))
    (slot : Fin n → ℕ) (W : Point → Fin n → ℝ) (r j : ℕ)
    (ht : ∀ p i, i ∈ L → q.d i = r+1 → slot i = j → W p i = 1 → tail7 d i = w)
    (hw : ∀ p i, W p i = 1 → Anchor d t p.1 p.2 i)
    {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) (hmono : Monotone f) :
    R.cellCost s z (fun p => f (padded q L slot (W p) r j)) ≤
      ∑ k, R.coeff k * layerCharge R.toSite s z a b (fun u v => f (A.envelope z u v)) k := by
  apply R.cofactor_bound ha s hz hd he A (fun p => (padded q L slot (W p) r j:ℝ)) _ hf hmono
  intro p hu hv
  have hsub : count q L slot (W p) r j ≤ (hits d t w p).card := by
    apply card_le_card
    intro i hi'
    obtain ⟨hL,hr,hj,hp⟩ := mem_filter.mp hi'
    exact mem_filter.mpr ⟨mem_univ i,ht p i hL hr hj hp,hw p i hp⟩
  unfold padded CofactorMarks.fixed
  have hs := hsub.trans (A.all_hits hi hz hu hv)
  have ho : 1 ≤ 1 + A.quad.score F z + (if A.atDepth 2 1 = z then 1 else 0) +
      (residualHits d t w p).card := by omega
  dsimp only
  exact_mod_cast max_le ho hs

end
end OddCoverShape
#print axioms OddCoverShape.Region.first_term_bound
#print axioms OddCoverShape.Region.padded_bound
