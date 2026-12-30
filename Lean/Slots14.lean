import Prices14
/-! Slot indices in the recursive marginal calculation identify a unique
cofactor across all points, even though unavailable slots can alias. -/
namespace OddCoverShape
open Finset OddCoverLive OddCoverMixed OddCoverAnalytic
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000
variable {n : ℕ} {d t : Table n} {q : Axis (Fin n)}
  {qs : List (Axis (Fin n))} {b : Fin n → ℕ} {W : Point → Fin n → ℝ}

structure Slots (d t : Table n) (qs : List (Axis (Fin n)))
    (b : Fin n → ℕ) (W : Point → Fin n → ℝ) : Prop where
  anchored : ∀ p i, W p i = 1 → Anchor d t p.1 p.2 i
  separates : ∀ p u i l, W p i = 1 → W u l = 1 → b i = b l →
    (∀ q ∈ qs, q.d i = q.d l) → tail7 d i = tail7 d l

lemma radix {a b u v j : ℕ} (hu : u ≤ j) (hv : v ≤ j)
    (he : a*(j+1)+u = b*(j+1)+v) : a=b ∧ u=v := by
  have h : a=b := by
    rcases lt_trichotomy a b with h|h|h
    · have := Nat.mul_le_mul_right (j+1) h
      rw [Nat.succ_mul] at this
      omega
    · exact h
    · have := Nat.mul_le_mul_right (j+1) h
      rw [Nat.succ_mul] at this
      omega
  subst b
  exact ⟨rfl,Nat.add_left_cancel he⟩

lemma accepted {p : Point} {j : ℕ} {i : Fin n} (h : q.accept j (W p) i = 1) :
    q.d i ≤ j ∧ W p i = 1 := by
  unfold Axis.accept at h
  split at h
  · exact ⟨by assumption,h⟩
  · norm_num at h

theorem Slots.step (H : Slots d t (q::qs) b W) (j : ℕ) :
    Slots d t qs (extend q j b) (fun p => q.accept j (W p)) := by
  refine ⟨fun p i h => H.anchored p i (accepted h).2,?_⟩
  intro p u i l hp hu hb ht
  obtain ⟨hi,hp'⟩ := accepted hp
  obtain ⟨hl,hu'⟩ := accepted hu
  obtain ⟨he,hg⟩ := radix (a:=b i) (b:=b l) hi hl hb
  refine H.separates p u i l hp' hu' he ?_
  intro r hr
  rcases List.mem_cons.mp hr with rfl|hr
  · exact hg
  · exact ht r hr

theorem slots_seven (d t : Table n) (C : Config) (j : ℕ) :
    let q := (axis d 0 C 2).eraseTarget
    Slots d t (later7 d C) q.d (fun p => q.accept j (weights d t p.1 p.2)) := by
  let q := (axis d 0 C 2).eraseTarget
  have H : Slots d t (q::later7 d C) (fun _ => 0)
      (fun p => weights d t p.1 p.2) := by
    constructor
    · intro p i h
      by_contra e
      simp [weights,e] at h
    · intro p u i l _ _ _ ht
      funext k
      fin_cases k
      · exact ht q (by simp)
      · exact ht (axis d 0 C 3).eraseTarget (by simp [later7])
      · exact ht (axis d 0 C 4).eraseTarget (by simp [later7,after11])
      · exact ht (axis d 0 C 5).eraseTarget (by simp [later7,after11])
      · exact ht (axis d 0 C 6).eraseTarget (by simp [later7,after11])
      · exact ht (axis d 0 C 7).eraseTarget (by simp [later7,after11])
      · exact ht (axis d 0 C 8).eraseTarget (by simp [later7,after11])
  have e : extend q j (fun _ => 0) = q.d := by funext i; simp [extend]
  have k := H.step j
  rw [e] at k
  exact k

lemma endpoint_zero {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ endpoints q qs S)
    {r : Axis (Fin n)} (hr : r ∈ qs) : r.d i = 0 :=
  Nat.eq_zero_of_not_pos (fun h => (mem_filter.mp hi).2.2 ⟨r,hr,h⟩)

theorem Slots.unique (H : Slots d t (q::qs) b W) (S : Finset (Fin n)) (r j : ℕ) :
    ∃ w : Tail7, ∀ p i, i ∈ endpoints q qs S → q.d i = r+1 → b i = j →
      W p i = 1 → tail7 d i = w := by
  by_cases hit : ∃ p i, i ∈ endpoints q qs S ∧ q.d i = r+1 ∧ b i = j ∧ W p i = 1
  · obtain ⟨u,l,hl,hq,hb,hu⟩ := hit
    refine ⟨tail7 d l,fun p i hi hd he hp =>
      H.separates p u i l hp hu (he.trans hb.symm) ?_⟩
    intro k hk
    rcases List.mem_cons.mp hk with rfl|hk
    · exact hd.trans hq.symm
    · exact (endpoint_zero hi hk).trans (endpoint_zero hl hk).symm
  · exact ⟨0,fun p i hi hd he hp => False.elim (hit ⟨p,i,hi,hd,he,hp⟩)⟩

end
end OddCoverShape
#print axioms OddCoverShape.Slots.step
#print axioms OddCoverShape.slots_seven
#print axioms OddCoverShape.Slots.unique
