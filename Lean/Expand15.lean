import Six15
namespace OddCoverSlots
open Finset OddCoverLive OddCoverAnalytic OddCoverGroups OddCoverShape OddCoverMixed
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

lemma pos_expand {L : Tariff} (h : Positive L) {ι : Type} (S : Finset ι)
    (w : ι → ℝ) (H : ι → ℕ → ℝ) :
    L (fun j => ∑ i ∈ S, w i * H i j) = ∑ i ∈ S, w i * L (H i) := by
  induction S using Finset.induction_on with
  | empty =>
    simpa using h.linear 0 0 (fun _ => 0) (fun _ => 0)
  | @insert i S hi ih =>
    simp only [sum_insert hi]
    rw [← ih]
    simpa only [one_mul] using h.linear (w i) 1 (H i) (fun j => ∑ t ∈ S, w t * H t j)

lemma part_expand (v : Tail7) (a : Bool) (f : ℕ → ℝ)
    (h : heavy (tailDigits v) (v 0)) :
    part v a f = ∑ t : Fin 6, part v a (atom (t.val+1)) * f (t.val+1) := by
  have he : ∀ r : ℕ, 1 ≤ r → r ≤ 6 →
      f r = ∑ t : Fin 6, f (t.val+1) * atom (t.val+1) r := by
    intro r hr hu
    let u : Fin 6 := ⟨r-1,by omega⟩
    have he : u.val + 1 = r := by dsimp [u];omega
    rw [sum_eq_single_of_mem u (mem_univ _)]
    · simp [he,atom]
    · intro t _ ht
      have hn : t.val + 1 ≠ r := fun h => ht (Fin.ext (by omega))
      simp [atom,hn]
  rw [part_six v a h he,pos_expand (part_pos v a) univ
    (fun t : Fin 6 => f (t.val+1)) (fun t => atom (t.val+1))]
  exact sum_congr rfl fun _ _ => mul_comm _ _

abbrev Residual := Bool × Fin 6

def remWeight (v : Tail7) (t : Residual) := part v t.1 (atom (t.2.val+1))

def remPrice (t : Residual) (W : Rule) (z : Grid) (f : ℕ → ℝ) :=
  share W z t.1 * f (t.2.val+1)

theorem heavy_expand (v : Tail7) (W : Rule) (z : Grid) (f : ℕ → ℝ)
    (h : heavy (tailDigits v) (v 0)) :
    tailAfter v W z f = ∑ t : Residual, remWeight v t * remPrice t W z f := by
  rw [tailAfter_parts,Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [part_expand v a f h,mul_sum]
  exact sum_congr rfl fun t _ => mul_left_comm _ _ _

end
end OddCoverSlots
#print axioms OddCoverSlots.heavy_expand
