import Layers14
/-! Rearrangement into clipped prefixes for an arbitrary list of hits.
Events of equal depth can have completely different residues. -/
namespace OddCoverShape
open Finset OddCoverNested
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
variable {ι Ω : Type*}

def loadAt (S : Finset ι) (w : ι → ℝ) (I : ι → Prop) :=
  ∑ i ∈ S, if I i then w i else 0

theorem rearrange (A : Finset Ω) (p : Ω → ℝ) (B : Finset ℕ) (q : ℕ → ℝ)
    (hp : ∀ z ∈ A, 0 ≤ p z) (hm : ∑ z ∈ A, p z = ∑ k ∈ B, q k)
    (I : ι → Ω → Prop) (d : ι → ℕ) (w : ι → ℝ)
    {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) (hmono : Monotone f)
    (S : Finset ι) (hw : ∀ i ∈ S, 0 ≤ w i)
    (hcap : ∀ i ∈ S, (∑ z ∈ A, if I i z then p z else 0) ≤
      ∑ k ∈ B, if d i ≤ k then q k else 0) :
    (∑ z ∈ A, p z * f (loadAt S w (fun i => I i z))) ≤
      ∑ k ∈ B, q k * f (loadAt S w (fun i => d i ≤ k)) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with e|hne
    · subst S
      simp [loadAt,← sum_mul,hm]
    obtain ⟨i,hi,hmax⟩ := exists_max_image S d hne
    let T := S.erase i
    have hsub : T ⊆ S := erase_subset _ _
    have ih' := ih T (erase_ssubset hi) (fun j hj => hw j (hsub hj))
      (fun j hj => hcap j (hsub hj))
    let M := ∑ j ∈ T, w j
    let D := f (M + w i) - f M
    have hn : 0 ≤ D := sub_nonneg.mpr (hmono (le_add_of_nonneg_right (hw i hi)))
    have hadd (g : ι → Prop) :
        loadAt S w g = loadAt T w g + if g i then w i else 0 :=
      (sum_erase_add _ _ hi).symm
    have h1 (z : Ω) (hz : z ∈ A) :
        p z * f (loadAt S w (fun j => I j z)) ≤
        p z * f (loadAt T w (fun j => I j z)) + (if I i z then p z else 0) * D := by
      rw [hadd]
      by_cases h : I i z
      · rw [if_pos h,if_pos h,← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ (hp z hz)
        rw [add_comm (f _),← sub_le_iff_le_add]
        refine inc_mono hf (sum_le_sum fun j hj => ?_) (hw i hi)
        split
        · exact le_rfl
        · exact hw j (hsub hj)
      · simp [h]
    have h2 (k : ℕ) :
        q k * f (loadAt S w (fun j => d j ≤ k)) =
        q k * f (loadAt T w (fun j => d j ≤ k)) + (if d i ≤ k then q k else 0) * D := by
      rw [hadd]
      by_cases h : d i ≤ k
      · have ht : loadAt T w (fun j => d j ≤ k) = M :=
          sum_congr rfl fun j hj => if_pos ((hmax j (hsub hj)).trans h)
        rw [if_pos h,if_pos h,ht]
        unfold D
        ring
      · simp [h]
    have he := sum_le_sum h1
    rw [sum_add_distrib,← sum_mul] at he
    simp_rw [h2]
    rw [sum_add_distrib,← sum_mul]
    exact he.trans (add_le_add ih' (mul_le_mul_of_nonneg_right (hcap i hi) hn))

variable {p o N : ℕ} {A : Finset ℕ} {x : ℝ}

theorem Trim.nested (T : Trim p o N A x) (hx : 0 ≤ x)
    (S : Finset ι) (D U : ι → ℕ) (w : ι → ℝ)
    (hd : ∀ i ∈ S, D i ≤ N+o) (hw : ∀ i ∈ S, 0 ≤ w i)
    {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) (hmono : Monotone f) :
    (∑ z ∈ A, T.scale * f (loadAt S w (fun i => z ≡ U i [MOD p^D i]))) ≤
      (p:ℝ)^N * ∑ k ∈ range (N+1), clipped p x N k *
        f (loadAt S w (fun i => D i - o ≤ k)) := by
  rw [mul_sum]
  simp only [← mul_assoc]
  refine rearrange A (fun _ => T.scale) _ (fun k => (p:ℝ)^N * clipped p x N k)
    (fun _ _ => T.nn) ?_ (fun i z => z ≡ U i [MOD p^D i]) (fun i => D i-o) w hf hmono S hw ?_
  · rw [← mul_sum,sum_const,nsmul_eq_mul,T.total]
    have h := clipped_sum p x N 0 (Nat.zero_le _)
    simp only [Nat.zero_le,if_true,pow_zero,min_eq_left (sub_le_self _ hx)] at h
    rw [h,mul_comm]
  · intro i hi
    have hh : D i-o ≤ N := by have := hd i hi; omega
    have step := congrArg (fun a : ℝ => (p:ℝ)^N * a) (clipped_sum p x N _ hh)
    simp only [mul_sum,mul_ite,mul_zero] at step
    rw [step]
    dsimp only
    by_cases h : o ≤ D i
    · convert_to (∑ z ∈ A, if z ≡ U i [MOD p^D i] then T.scale else 0) ≤ _ using 1
      · refine sum_congr rfl fun z _ => ?_
        split_ifs <;> rfl
      rw [← sum_filter (s:=A) (p:=fun z => z ≡ U i [MOD p^D i]) (f:=fun _ => T.scale),sum_const,nsmul_eq_mul,mul_comm ((p:ℝ)^N)]
      have he := T.clip (D i-o) hh (U i)
      rw [Nat.sub_add_cancel h] at he
      exact he
    · rw [Nat.sub_eq_zero_of_le (lt_of_not_ge h).le,pow_zero,min_eq_left (sub_le_self _ hx)]
      apply le_trans (b := ∑ _z ∈ A, T.scale)
      · exact sum_le_sum fun z _ => by split;exact le_rfl;exact T.nn
      · rw [sum_const,nsmul_eq_mul,T.total,mul_comm]

end
end OddCoverShape
#print axioms OddCoverShape.rearrange
#print axioms OddCoverShape.Trim.nested
