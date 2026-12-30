import Rearrange14
import Interpolate14
import Pool14
/-! Compare every monotone convex charge on a cell with the same charge
on the nested two-axis layers. The residues need not be compatible. -/
namespace OddCoverShape
open Finset OddCoverLive OddCoverMixed
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
variable {ι : Type*}

private lemma cut (S : Finset ι) (w : ι → ℝ) (I J : ι → Prop)
    [DecidablePred I] :
    loadAt S (fun i => if I i then w i else 0) J =
    loadAt S w (fun i => I i ∧ J i) := by
  refine sum_congr rfl fun i _ => ?_
  split_ifs <;> simp_all

theorem tensor {A B : Finset ℕ} {a b : ℕ} {x y : ℝ}
    (T : Trim 3 2 a A x) (U : Trim 5 1 b B y) (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y)
    (S : Finset ι) (d e t r : ι → ℕ) (w : ι → ℝ)
    (hd : ∀ i ∈ S, d i ≤ a+2) (he : ∀ i ∈ S, e i ≤ b+1)
    (hw : ∀ i ∈ S, 0 ≤ w i)
    {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) (hmono : Monotone f) :
    (∑ l ∈ B, U.scale * ∑ k ∈ A, T.scale *
      f (loadAt S w fun i => k ≡ t i [MOD 3^d i] ∧ l ≡ r i [MOD 5^e i])) ≤
    (3^a*5^b : ℝ) * ∑ u ∈ range (a+1), ∑ v ∈ range (b+1),
      (clipped 3 x a u * clipped 5 y b v) *
        f (loadAt S w fun i => d i-2 ≤ u ∧ e i-1 ≤ v) := by
  let G := fun u l => f (loadAt S w fun i => d i-2 ≤ u ∧ l ≡ r i [MOD 5^e i])
  have h1 (l : ℕ) :
      (∑ k ∈ A, T.scale *
        f (loadAt S w fun i => k ≡ t i [MOD 3^d i] ∧ l ≡ r i [MOD 5^e i])) ≤
      (3:ℝ)^a * ∑ u ∈ range (a+1), clipped 3 x a u * G u l := by
    let V := fun i => if l ≡ r i [MOD 5^e i] then w i else 0
    have hh := T.nested hx S d t V hd (fun i hi => by unfold V;split; exact hw i hi;exact le_rfl) hf hmono
    simp only [V,cut,Nat.cast_ofNat] at hh
    simpa only [G,and_comm] using hh
  have h2 (u : ℕ) :
      (∑ l ∈ B, U.scale * G u l) ≤
      (5:ℝ)^b * ∑ v ∈ range (b+1), clipped 5 y b v *
        f (loadAt S w fun i => d i-2 ≤ u ∧ e i-1 ≤ v) := by
    let V := fun i => if d i-2 ≤ u then w i else 0
    have hh := U.nested hy S e r V he (fun i hi => by unfold V;split; exact hw i hi;exact le_rfl) hf hmono
    simpa only [G,V,cut,Nat.cast_ofNat] using hh
  refine le_trans (sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (h1 l) U.nn) ?_
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun u _ => ?_
  have h := mul_le_mul_of_nonneg_left (h2 u)
    (mul_nonneg (show (0:ℝ) ≤ 3^a by positivity) (clipped_nn (by decide) hx' a u (p:=3)))
  simp only [mul_sum] at h
  convert h using 1
  · exact sum_congr rfl fun l _ => by ring
  · exact sum_congr rfl fun v _ => by ring

end
end OddCoverShape
#print axioms OddCoverShape.tensor
