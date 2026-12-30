import Cone14

namespace OddCoverShape
open Finset OddCoverLive OddCoverMixed OddCoverAnalytic
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
variable {n a b s : ℕ} {d t : Table n} {F : Frame} {R : Region F d t a b}
  {z : Grid} {f f' : Point → ℝ} {g g' : ℕ → ℕ → ℝ}

theorem Dom.add (h : Dom R s z f g) (h' : Dom R s z f' g') :
    Dom R s z (fun p => f p + f' p) (fun u v => g u v + g' u v) := by
  unfold Dom Region.cellCost layerCharge at *
  simp only [mul_add,sum_add_distrib]
  exact add_le_add h h'

theorem Dom.zero (R : Region F d t a b) (s : ℕ) (z : Grid) :
    Dom R s z (fun _ => 0) (fun _ _ => 0) := by simp [Dom,Region.cellCost,layerCharge]

theorem Dom.mul {c : ℝ} (hc : 0 ≤ c) (h : Dom R s z f g) :
    Dom R s z (fun p => c * f p) (fun u v => c * g u v) := by
  unfold Dom Region.cellCost layerCharge at *
  have he := mul_le_mul_of_nonneg_left h hc
  simp only [mul_sum] at he
  simp only [mul_sum]
  convert he using 1
  · exact sum_congr rfl fun _ _ => by ring
  · exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem Dom.div {c : ℝ} (hc : 0 ≤ c) (h : Dom R s z f g) :
    Dom R s z (fun p => f p / c) (fun u v => g u v / c) := by
  simpa only [div_eq_inv_mul] using Dom.mul (inv_nonneg.mpr hc) h

theorem Dom.sum {ι : Type*} (S : Finset ι) {u : ι → Point → ℝ} {v : ι → ℕ → ℕ → ℝ}
    (h : ∀ i ∈ S, Dom R s z (u i) (v i)) :
    Dom R s z (fun p => ∑ i ∈ S, u i p) (fun x y => ∑ i ∈ S, v i x y) := by
  induction S using Finset.induction_on with
  | empty => simpa using Dom.zero R s z
  | @insert i S hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem accept_mask (q : Axis (Fin n)) (j : ℕ) (M : Finset (Fin n)) (W : Fin n → ℝ) :
    q.accept j (mask M W) = mask (M.filter fun i => q.d i ≤ j) W := by
  funext i
  simp only [Axis.accept,mask,mem_filter]
  split_ifs <;> simp_all

end
end OddCoverShape
#print axioms OddCoverShape.Dom.sum
#print axioms OddCoverShape.Dom.mul
