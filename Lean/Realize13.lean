import Cheap13
import Geometry13

/-!
# The precise content of CoversLayouts

The original definition allows arbitrary offsets below one, arbitrary
nonnegative vertex scales and a freely chosen row. Hence a low local
price suffices for every nonempty list, even with strictly positive scales.
It is necessary if the list passes the numerical test.
-/
namespace OddCoverMixed
open Finset OddCoverLive OddCoverIntegral OddCoverWords
open scoped Classical
noncomputable section
set_option maxHeartbeats 700000
variable {n : ℕ} {d t : Table n} {rows : List ℕ}

lemma room {z : Point} (d : Table n) :
    ∃ a b, z ∈ plane a b ∧ (∀ k, d k 0 ≤ a+3) ∧ (∀ k, d k 1 ≤ b+2) := by
  let a := z.1 + univ.sup (fun k => d k 0)
  let b := z.2 + univ.sup (fun k => d k 1)
  refine ⟨a,b,mem_product.mpr ⟨mem_range.mpr ?_,mem_range.mpr ?_⟩,?_,?_⟩
  · have h : z.1 ≤ a+3 := by unfold a; omega
    exact lt_of_le_of_lt h ((Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _))
  · have h : z.2 ≤ b+2 := by unfold b; omega
    exact lt_of_le_of_lt h ((Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left (by decide : 2 ≤ 5) _))
  · intro k
    have := le_sup (f := fun j => d j 0) (mem_univ k)
    dsimp only at this
    unfold a
    omega
  · intro k
    have := le_sup (f := fun j => d j 1) (mem_univ k)
    dsimp only at this
    unfold b
    omega

lemma scales (r : ℕ) {D : ℝ} (h : 0 < D) :
    ∃ s : ℝ, 0 < s ∧ (∑ i : Fin 140, s * supportMass r i) ≤ D := by
  let M := ∑ i : Fin 140, supportMass r i
  have hm : 0 ≤ M := by
    refine sum_nonneg fun i _ => ?_
    unfold supportMass
    positivity
  have hp : 0 < 1 + M := by positivity
  refine ⟨D / (1+M),div_pos h hp,?_⟩
  rw [← mul_sum]
  change D / (1+M) * M ≤ D
  calc
    _ ≤ D / (1+M) * (1+M) := mul_le_mul_of_nonneg_left (by linarith) (div_pos h hp).le
    _ = _ := div_mul_cancel₀ _ hp.ne'

theorem realize_any_row (hi : Function.Injective d) (hn : ∀ k, d k ≠ 0)
    (hc : Cheap d t) {r : ℕ} (hr : r ∈ rows) :
    ∃ R : Realization rows d t, R.row = r ∧ ∀ i, 0 < R.scale i := by
  obtain ⟨z,hf,i,x,y,hx,hy,hl⟩ := hc
  obtain ⟨a,b,hz,ha,hb⟩ := room (z:=z) d
  let U := cleared a b d t
  have hz' : z ∈ U := mem_cleared.mpr ⟨hz,hf⟩
  obtain ⟨m,hm,he⟩ := low_mix hz' (fun w hw => (mem_cleared.mp hw).2) hx hy hl
  have hcard : (675:ℝ) * (3^a * 5^b) < 8 * U.card := by
    exact_mod_cast cleared_card a b d t hi hn ha hb
  have hp : 0 < reserve a b 0 U m := by
    simp only [reserve, hm, sum_const, nsmul_eq_mul, mul_one]
    norm_num [cost]
    linarith [show (0:ℝ) < 3^a * 5^b by positivity]
  obtain ⟨s,hs,hs'⟩ := scales r hp
  have upper : (∑ z ∈ U, m.bill d t z) ≤ ∑ i : Fin 140, s * amount r i := by
    refine he.trans (sum_nonneg fun i _ => mul_nonneg hs.le ?_)
    unfold amount
    positivity
  exact ⟨⟨a,b,0,U,m,ha,hb,prepared_cleared a b 0 d t,r,hr,fun _ => s,fun _ => hs.le,upper,hs'⟩,
    rfl,fun _ => hs⟩

theorem realization_iff (hi : Function.Injective d) (hn : ∀ k, d k ≠ 0)
    (hr : rows.all (check 140) = true) (hne : rows ≠ []) :
    Nonempty (Realization rows d t) ↔ Cheap d t := by
  constructor
  · rintro ⟨R⟩
    exact cheap_of_realization hi hr R
  · intro h
    obtain ⟨r,hr'⟩ := List.exists_mem_of_ne_nil rows hne
    obtain ⟨R,_⟩ := realize_any_row hi hn h hr'
    exact ⟨R⟩

def LowPointPrinciple : Prop :=
  ∀ (n : ℕ) (d t : Table n), Function.Injective d → (∀ k, d k ≠ 0) → Cheap d t

theorem layouts_iff (hr : rows.all (check 140) = true) (hne : rows ≠ []) :
    CoversLayouts rows ↔ LowPointPrinciple :=
  ⟨fun nH n d t hi hn => (realization_iff hi hn hr hne).mp (nH n d t hi hn),
   fun nH n d t hi hn => (realization_iff hi hn hr hne).mpr (nH n d t hi hn)⟩

end
end OddCoverMixed
#print axioms OddCoverMixed.realize_any_row
#print axioms OddCoverMixed.layouts_iff
