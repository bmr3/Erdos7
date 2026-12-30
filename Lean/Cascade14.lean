import Linear14
import SlotCone14
import FirstCone14

/-! Removing the two spatial axes from the full recursive price. -/
namespace OddCoverShape
open Finset OddCoverLive OddCoverMixed OddCoverAnalytic OddCoverSplit OddCoverHinge
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6800
variable {n a b : ℕ} {d t : Table n} {F : Frame}

theorem entry_dom (R : Region F d t a b) (ha : 1 ≤ a) (s : ℕ) {z : Grid}
    (hz : z ∈ F.active) (hd : ∀ i, d i 0 ≤ a+3) (he : ∀ i, d i 1 ≤ b+2)
    (q : Axis (Fin n)) (L : Finset (Fin n)) (slot : Fin n → ℕ)
    (M : Finset (Fin n)) (r k m : ℕ) (hm : 0 < m) :
    Dom R s z
      (fun p => variableEntry k m (padded q L slot (mask M (weights d t p.1 p.2)) r))
      (fun u v => variableEntry k m (padded q L slot (mask M (nestedWeights d t F z u v)) r)) := by
  have h := slot_dom R ha s hz hd he q L slot M r
  by_cases hkm : m < k
  · simp only [variableEntry,if_pos hkm,blended12]
    refine (h 0 _).add (Dom.sum _ (fun j _ => ?_))
    have hf := frac12_bounds k hm
    exact (Dom.mul (sub_nonneg.mpr hf.2) (h j _)).add (Dom.mul hf.1 (h j _))
  · simp only [variableEntry,if_neg hkm]
    exact Dom.sum _ fun j _ => h j 1

theorem marginal_dom (R : Region F d t a b) (ha : 1 ≤ a) (s : ℕ) {z : Grid}
    (hz : z ∈ F.active) (hd : ∀ i, d i 0 ≤ a+3) (he : ∀ i, d i 1 ≤ b+2)
    (S : Finset (Fin n)) (qs : List (Axis (Fin n)))
    (hc : ∀ q ∈ qs, Correct q (threshold q.p))
    (slot : Fin n → ℕ) (M : Finset (Fin n)) (m : ℕ) (hm : 0 < m) :
    Dom R s z
      (fun p => marginal S qs m slot (mask M (weights d t p.1 p.2)))
      (fun u v => marginal S qs m slot (mask M (nestedWeights d t F z u v))) := by
  induction qs generalizing slot M m with
  | nil => exact Dom.zero R s z
  | cons q qs ih =>
    simp only [marginal,variableStage,accept_mask]
    refine Dom.add (Dom.div (hc q (List.mem_cons_self ..)).2.1.le ?_) ?_
    · refine Dom.sum _ fun r _ => Dom.mul (geom_nonneg q r) ?_
      exact entry_dom R ha s hz hd he q _ slot M r _ m hm
    · refine Dom.sum _ fun j hj => Dom.mul (q.law_nonneg q.total j hj) ?_
      exact ih (fun r hr => hc r (List.mem_cons_of_mem _ hr)) _ _ _ (Nat.mul_pos hm (Nat.succ_pos _))

def fixedPrice (d : Table n) (w : Fin n → ℝ) (k : ℝ) (hk : k ≤ 3) (x y : ℝ) :=
  let C := plan7 k hk 0
  let p := (axis d 0 C 2).eraseTarget
  (∑ e ∈ range (height7 d), geom7 e * max (completed7 d w x y e - k) 0)/(6-k) +
    ∑ j ∈ p.levels, ((if j = 0 then gamma7 k x y else 1) * p.law 1 j) *
      marginal univ (later7 d C) (j+1) p.d (p.accept j w)

lemma fixed_eq (d : Table n) (w : Fin n → ℝ) (k : ℝ) (hk : k ≤ 3) (x y : ℝ) :
    marginal7 d w k hk x y = fixedPrice d w k hk x y := by rfl

lemma mask_all (q : Axis (Fin n)) (j : ℕ) (W : Fin n → ℝ) :
    q.accept j W = mask (univ.filter fun i => q.d i ≤ j) W := by
  funext i
  simp only [Axis.accept,mask,mem_filter,mem_univ,true_and]

theorem price_dom (R : Region F d t a b) (ha : 1 ≤ a) (s : ℕ) {z : Grid}
    (hz : z ∈ F.active) (hd : ∀ i, d i 0 ≤ a+3) (he : ∀ i, d i 1 ≤ b+2)
    {k x y : ℝ} (hk : k ≤ 3) (hx : x ≤ 4) (hy : y ≤ 4) :
    Dom R s z
      (fun p => marginal7 d (weights d t p.1 p.2) k hk x y)
      (fun u v => marginal7 d (nestedWeights d t F z u v) k hk x y) := by
  let C := plan7 k hk 0
  let q := (axis d 0 C 2).eraseTarget
  have hc : ∀ q ∈ later7 d C, Correct q (threshold q.p) := correct_later7 d 0 hk 0 0
  simp only [fixed_eq,fixedPrice,mask_all]
  refine Dom.add (Dom.div (by linarith : 0 ≤ 6-k) ?_) ?_
  · refine Dom.sum _ fun e _ => Dom.mul (by unfold geom7; positivity) ?_
    exact first_dom R ha s hz hd he e x y k
  · refine Dom.sum _ fun j hj => Dom.mul (mul_nonneg ?_ (q.law_nonneg q.total j hj)) ?_
    · split
      · exact (gamma7_bounds hk hx hy).1
      · exact zero_le_one
    · exact marginal_dom R ha s hz hd he univ _ hc _ _ _ (Nat.succ_pos _)

end
end OddCoverShape
#print axioms OddCoverShape.entry_dom
#print axioms OddCoverShape.marginal_dom
#print axioms OddCoverShape.price_dom
