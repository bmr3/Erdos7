import Inc16
namespace OddCoverInteger
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverGroups OddCoverCoupling OddCoverFixed
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 6000

variable {F : Frame} {p : RealPrice} {P : Price} {D : ℕ}

def secondary (F : Frame) (P : Price) (q : Quad) (u v : ℕ) (y : Grid) (r : Places) :=
  let x := restLoad F q u v r
  let a := (u+1)*(v+1)-1
  value F P x + max (jump P x (1+a) y) (jump P x 1 y + gain F P x a)

lemma Major.two (h : Major F p P D) (x : Grid → ℕ) (a : ℕ) (y : Grid) (hy : y ∈ F.active) :
    D * (OddCoverFixed.val F.active p (fun z => x z) +
      max (p y (x y + (1+(a:ℝ))) - p y (x y))
        (p y (x y + (1:ℝ)) - p y (x y) + F.gain p (fun z => x z) a)) ≤
    ((value F P x + max (jump P x (1+a) y) (jump P x 1 y + gain F P x a) : ℕ) : ℝ) := by
  have hn := Nat.cast_nonneg (α:=ℝ) D
  have h1 := h.bump_le x hy (1+a)
  rw [Nat.cast_add 1 a,Nat.cast_one] at h1
  have hb : D * (OddCoverFixed.val F.active p (fun z => x z) +
      (p y (x y + (1+(a:ℝ))) - p y (x y))) ≤
      ((value F P x + max (jump P x (1+a) y) (jump P x 1 y + gain F P x a) : ℕ) : ℝ) :=
    h1.trans (Nat.cast_le.mpr (Nat.add_le_add_left (le_max_left _ _) _))
  rw [← max_add_add_left,mul_max_of_nonneg _ _ hn]
  refine max_le hb ?_
  obtain ⟨z,hz,he⟩ := exists_mem_eq_sup' F.inhabited_active
    (fun z => p z (x z + (a:ℝ)) - p z (x z))
  unfold Frame.gain
  rw [he]
  by_cases hzy : z = y
  · subst z
    exact le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (h.together y hy _ _)) hn) hb
  · have h2 := h.bump_le (bump x y 1) hz a
    have hv : bump x y 1 z = x z := by simp [bump,hzy]
    rw [bump_cast,add_site _ _ _ hy,Nat.cast_one,hv,add_assoc] at h2
    refine h2.trans (Nat.cast_le.mpr ?_)
    have hj : jump P (bump x y 1) a z = jump P x a z := by simp [jump,hv]
    rw [hj]
    refine le_trans (Nat.add_le_add_right (value_bump _ _ hy _) _) ?_
    rw [Nat.add_assoc]
    exact Nat.add_le_add_left ((Nat.add_le_add_left (le_sup (f:=jump P x a) hz) _).trans
      (le_max_right _ _)) _

lemma Major.secondary_le (h : Major F p P D) (q : Quad) (u v : ℕ)
    (y : Grid) (hy : y ∈ F.active) (r : Places) :
    D * F.secondary p q u v y r ≤ (secondary F P q u v y r : ℝ) := by
  simp only [Frame.secondary,secondary,rest_cast]
  exact h.two (restLoad F q u v r) ((u+1)*(v+1)-1) y hy

lemma sup_nat {ι : Type} {S : Finset ι} (hne : S.Nonempty)
    (g : ι → ℝ) (B : ι → ℕ) (h : ∀ i ∈ S, D * g i ≤ (B i : ℝ)) :
    D * S.sup' hne g ≤ ((S.sup B : ℕ) : ℝ) := by
  obtain ⟨i,hi,e⟩ := exists_mem_eq_sup' hne g
  rw [e]
  exact (h i hi).trans (Nat.cast_le.mpr (le_sup hi))

def refined (F : Frame) (P : Price) (q : Quad) (u v : ℕ) (y : Grid) :=
  univ.sup (secondary F P q u v y)

lemma Major.refined_le (h : Major F p P D) (q : Quad) (u v : ℕ)
    (y : Grid) (hy : y ∈ F.active) :
    D * F.refined p q u v y ≤ (refined F P q u v y : ℝ) :=
  sup_nat univ_nonempty _ _ (fun r _ => h.secondary_le q u v y hy r)

def joinN (n : ℕ) (g : Bool → ℕ) := g true + n*g false

lemma scaled_mix (n : ℕ) (g : Bool → ℝ) (B : Bool → ℕ)
    (h : ∀ t, D * g t ≤ (B t : ℝ)) :
    ((n+1)*D : ℕ) * OddCoverCoupling.mix n g ≤ (joinN n B : ℝ) := by
  simp only [OddCoverCoupling.mix,joinN,Nat.cast_add,Nat.cast_one,Nat.cast_mul]
  calc
    _ = D * g true + n * (D * g false) := by
      have hn : (n:ℝ) + 1 ≠ 0 := by positivity
      field_simp
    _ ≤ _ := add_le_add (h _) (mul_le_mul_of_nonneg_left (h _) (by positivity))

def coarse (F : Frame) (P : Price) (q : Quad) (u v : ℕ) :=
  joinN u fun a => joinN v fun b => joinN v fun c =>
    (allowedPlaces q a b c).sup (candidate F P q.1 u v)

lemma Major.coarse_le (h : Major F p P D) (q : Quad) (u v : ℕ) :
    ((u+1)*((v+1)*((v+1)*D)) : ℕ) * F.coarse p q u v ≤ (coarse F P q u v : ℝ) := by
  refine scaled_mix _ _ _ fun a => scaled_mix _ _ _ fun b => scaled_mix _ _ _ fun c => ?_
  exact sup_nat (allowed_nonempty q a b c) _ _ (fun r _ => h.candidate_le q.1 u v r)

end
end OddCoverInteger
#print axioms OddCoverInteger.Major.coarse_le
#print axioms OddCoverInteger.Major.refined_le
