import Primary15
/-! Round after charging a complete configuration. A comparison of levels
alone would not justify subtracting rounded prices from rounded prices. -/
namespace OddCoverInteger
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverGroups OddCoverCoupling OddCoverFixed
open scoped Classical
noncomputable section
set_option maxHeartbeats 300000
set_option maxRecDepth 6000
abbrev Price := Grid → ℕ → ℕ
abbrev RealPrice := Grid → ℝ → ℝ
variable {F : Frame} {p : RealPrice} {P : Price} {D : ℕ}

structure Major (F : Frame) (p : RealPrice) (P : Price) (D : ℕ) : Prop where
  level : ∀ z ∈ F.active, ∀ n : ℕ, D * p z n ≤ (P z n : ℝ)
  together : ∀ z ∈ F.active, ∀ n t : ℕ,
    p z (n + (1:ℝ)) - p z n + (p z (n + (t:ℝ)) - p z n) ≤
      p z (n + (1+(t:ℝ))) - p z n

def value (F : Frame) (P : Price) (x : Grid → ℕ) := ∑ z ∈ F.active, P z (x z)
def jump (P : Price) (x : Grid → ℕ) (t : ℕ) (z : Grid) := P z (x z+t) - P z (x z)
def gain (F : Frame) (P : Price) (x : Grid → ℕ) (t : ℕ) :=
  F.active.sup (jump P x t)

lemma Major.val_le (h : Major F p P D) (x : Grid → ℕ) :
    D * val F.active p (fun z => x z) ≤ (value F P x : ℝ) := by
  simp only [OddCoverFixed.val,value,mul_sum,Nat.cast_sum]
  exact sum_le_sum fun z hz => h.level z hz _
def bump (x : Grid → ℕ) (y : Grid) (t : ℕ) :=
  fun z => x z + if z = y then t else 0

lemma bump_cast (x : Grid → ℕ) (y : Grid) (t : ℕ) :
    (fun z => (bump x y t z : ℝ)) = put (fun z => x z) y t := by
  funext z
  simp [bump,put]

lemma value_bump (x : Grid → ℕ) (P : Price) {y : Grid} (hy : y ∈ F.active) (t : ℕ) :
    value F P (bump x y t) ≤ value F P x + jump P x t y := by
  have he : ∑ z ∈ F.active, (if z = y then jump P x t z else 0) = jump P x t y :=
    by simp [hy]
  unfold value
  rw [← he,← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  by_cases hz : z = y
  · subst z
    simp only [bump,ite_true,jump]
    omega
  · simp [bump,hz]

lemma Major.bump_le (h : Major F p P D) (x : Grid → ℕ) {y : Grid} (hy : y ∈ F.active)
    (t : ℕ) :
    D * (OddCoverFixed.val F.active p (fun z => x z) + (p y (x y + (t:ℝ)) - p y (x y))) ≤
      ((value F P x + jump P x t y : ℕ) : ℝ) := by
  have hh := h.val_le (bump x y t)
  rw [bump_cast,add_site _ _ _ hy] at hh
  exact hh.trans (Nat.cast_le.mpr (value_bump _ _ hy _))

lemma Major.gain_le (h : Major F p P D) (x : Grid → ℕ) (t : ℕ) :
    D * (OddCoverFixed.val F.active p (fun z => x z) + F.gain p (fun z => x z) t) ≤
      ((value F P x + gain F P x t : ℕ) : ℝ) := by
  obtain ⟨z,hz,he⟩ := exists_mem_eq_sup' F.inhabited_active
    (fun z => p z (x z + (t:ℝ)) - p z (x z))
  unfold Frame.gain
  rw [he]
  exact (h.bump_le x hz t).trans (Nat.cast_le.mpr
    (Nat.add_le_add_left (le_sup (f:=jump P x t) hz) _))


def base (F : Frame) (b : Fin 2) (u v : ℕ) (r : Places) (z : Grid) :=
  1 + (if b = branch z.1 then 1 else 0) + (if r.1 = z.1 then u+1 else 0) +
    (if r.2.1 = z.2 then v+1 else 0) + (if r.2.2 = F.block z then v+1 else 0)

def restLoad (F : Frame) (q : Quad) (u v : ℕ) (r : Places) (z : Grid) :=
  1 + q.score F z + (if r.1 = z.1 then u else 0) +
    (if r.2.1 = z.2 then v else 0) + (if r.2.2 = F.block z then v else 0)

lemma base_cast (F : Frame) (b : Fin 2) (u v : ℕ) (r : Places) :
    F.vector b u v r = fun z => (base F b u v r z : ℝ) := by
  funext z
  simp only [Frame.vector,Pi.add_apply,Pi.smul_apply,smul_eq_mul,spotBase,spotRow,
    spotCol,spotBlock,base,Nat.cast_add,Nat.cast_one,Nat.cast_ite,Nat.cast_zero,
    mul_ite,mul_one,mul_zero]

lemma rest_cast (F : Frame) (q : Quad) (u v : ℕ) (r : Places) :
    F.residualVector q u v r = fun z => (restLoad F q u v r z : ℝ) := by
  funext z
  simp only [Frame.residualVector,Pi.add_apply,Pi.smul_apply,smul_eq_mul,spotBase,
    spotRow,spotCol,spotBlock,restLoad,Quad.score,Nat.cast_add,Nat.cast_one,
    Nat.cast_ite,Nat.cast_zero,mul_ite,mul_one,mul_zero,add_assoc]

def candidate (F : Frame) (P : Price) (b : Fin 2) (u v : ℕ) (r : Places) :=
  let x := base F b u v r
  value F P x + gain F P x ((u+1)*(v+1))

lemma Major.candidate_le (h : Major F p P D) (b : Fin 2) (u v : ℕ) (r : Places) :
    D * F.candidate p b u v r ≤ (candidate F P b u v r : ℝ) := by
  simp only [Frame.candidate,candidate,base_cast]
  exact h.gain_le (base F b u v r) ((u+1)*(v+1))

end
end OddCoverInteger
#print axioms OddCoverInteger.Major.candidate_le
