import Groups15

/-! Two exact bounds on one cofactor. The coarse bound averages eight
possibilities according to which of the three leading placements is
retained. The refined bound keeps the position of 45n fixed. -/
namespace OddCoverShape
open Finset OddCoverLive OddCoverMixed OddCoverCoupling OddCoverFixed
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500

variable {n : ℕ} {F : Frame} {d t : Table n} {w : Tail7}

lemma Frame.inhabited_active (F : Frame) : F.active.Nonempty := by
  apply card_pos.mp
  rw [Frame.active,form_size _ _ _ F.form]
  split <;> decide

def Frame.gain (F : Frame) (p : Grid → ℝ → ℝ) (x : Grid → ℝ) (a : ℝ) : ℝ :=
  F.active.sup' F.inhabited_active fun z => p z (x z + a) - p z (x z)

lemma Frame.gain_le (F : Frame) (p : Grid → ℝ → ℝ) (x : Grid → ℝ) (a : ℝ)
    (z : Grid) (hz : z ∈ F.active) :
    p z (x z + a) - p z (x z) ≤ F.gain p x a :=
  le_sup' (fun z => p z (x z + a) - p z (x z)) hz

abbrev Places := Row × VertY

def Frame.vector (F : Frame) (b : Fin 2) (u v : ℕ) (r : Places) :=
  spotBase b + ((u+1 : ℕ) : ℝ) • spotRow r.1 + ((v+1 : ℕ) : ℝ) • spotCol r.2.1 +
    ((v+1 : ℕ) : ℝ) • spotBlock F r.2.2

def Frame.candidate (F : Frame) (p : Grid → ℝ → ℝ) (b : Fin 2)
    (u v : ℕ) (r : Places) :=
  let x := F.vector b u v r
  val F.active p x + F.gain p x (((u+1)*(v+1) : ℕ) : ℝ)

private lemma put_eq (x : Grid → ℝ) (a : ℝ) (y : Grid) :
    x + a • spotCell y = put x y a := by
  funext z
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,spotCell,put]
  by_cases h : y = z
  · simp [h]
  · simp [h,Ne.symm h]

lemma Frame.candidate_bound (F : Frame) (p : Grid → ℝ → ℝ) (b : Fin 2)
    (u v : ℕ) (r : Places) {y : Grid} (hy : y ∈ F.active) :
    val F.active p (F.vector b u v r + (((u+1)*(v+1) : ℕ) : ℝ) • spotCell y) ≤
      F.candidate p b u v r := by
  rw [put_eq,add_site F.active p _ hy]
  exact add_le_add le_rfl (F.gain_le p _ _ _ hy)

def allowedPlaces (q : Quad) (a b c : Bool) :=
  univ.filter fun r : Places =>
    (a = true → r.1 = q.2.1) ∧ (b = true → r.2.1 = q.2.2.1) ∧
    (c = true → r.2.2 = q.2.2.2)

lemma allowed_nonempty (q : Quad) (a b c : Bool) :
    (allowedPlaces q a b c).Nonempty :=
  ⟨q.2,mem_filter.mpr ⟨mem_univ _,fun _ => rfl, fun _ => rfl,fun _ => rfl⟩⟩

def Frame.coarse (F : Frame) (p : Grid → ℝ → ℝ) (q : Quad) (u v : ℕ) :=
  mix u fun a => mix v fun b => mix v fun c =>
    (allowedPlaces q a b c).sup' (allowed_nonempty q a b c) (F.candidate p q.1 u v)

theorem CofactorMarks.coarse_bound (A : CofactorMarks F d t w)
    (p : Grid → ℝ → ℝ) (hp : ∀ z ∈ F.active, ConvexOn ℝ Set.univ (p z)) (u v : ℕ) :
    val F.active p (A.load u v) ≤ F.coarse p A.quad u v := by
  rw [A.decompose]
  unfold Frame.coarse
  apply layer_bound (price_convex _ _ hp)
  intro i _ j _ k _ l _
  let r : Places := ((A.atDepth (i+2) 0).1,(A.atDepth 0 (j+1)).2,
    F.block (A.atDepth 1 (k+1)))
  have hr : r ∈ allowedPlaces A.quad (i == 0) (j == 0) (k == 0) := by
    refine mem_filter.mpr ⟨mem_univ _,?_,?_,?_⟩
    · intro h; rw [beq_iff_eq] at h; subst i; rfl
    · intro h; rw [beq_iff_eq] at h; subst j; rfl
    · intro h; rw [beq_iff_eq] at h; subst k; rfl
  refine le_trans ?_ (le_sup' (F.candidate p A.quad.1 u v) hr)
  exact F.candidate_bound p _ _ _ r (A.active (l/(v+1)+2) (l%(v+1)+1))

def Frame.residualVector (F : Frame) (q : Quad) (u v : ℕ) (r : Places) :=
  (spotBase q.1 + spotRow q.2.1 + spotCol q.2.2.1 + spotBlock F q.2.2.2) +
    (u:ℝ) • spotRow r.1 + (v:ℝ) • spotCol r.2.1 + (v:ℝ) • spotBlock F r.2.2

def Frame.secondary (F : Frame) (p : Grid → ℝ → ℝ) (q : Quad)
    (u v : ℕ) (y : Grid) (r : Places) :=
  let x := F.residualVector q u v r
  let a : ℝ := (((u+1)*(v+1)-1:ℕ):ℝ)
  val F.active p x + max (p y (x y + (1+a)) - p y (x y))
    (p y (x y + 1) - p y (x y) + F.gain p x a)

def Frame.refined (F : Frame) (p : Grid → ℝ → ℝ) (q : Quad) (u v : ℕ) (y : Grid) :=
  univ.sup' univ_nonempty (F.secondary p q u v y)

theorem CofactorMarks.refined_bound (A : CofactorMarks F d t w)
    (p : Grid → ℝ → ℝ) (hp : ∀ z ∈ F.active, ConvexOn ℝ Set.univ (p z)) (u v : ℕ) :
    val F.active p (A.load u v) ≤ F.refined p A.quad u v (A.atDepth 2 1) := by
  rw [A.decompose_fixed]
  apply residual (price_convex _ _ hp)
  intro i _ j _ k _ l _
  let r : Places := ((A.atDepth (i+1+2) 0).1,(A.atDepth 0 (j+1+1)).2,
    F.block (A.atDepth 1 (k+1+1)))
  let y := A.atDepth 2 1
  let z := A.atDepth ((l+1)/(v+1)+2) ((l+1)%(v+1)+1)
  let x := F.residualVector A.quad u v r
  let D := ((u+1)*(v+1)-1:ℕ)
  refine le_trans ?_ (le_sup' (F.secondary p A.quad u v y) (mem_univ r))
  have hz : z ∈ F.active := A.active _ _
  have hy : y ∈ F.active := A.active _ _
  have h := two_sites F.active p x hy hz (D:ℝ) _ (F.gain_le p x D)
  rw [← put_eq,← put_eq,one_smul] at h
  refine le_trans (le_of_eq ?_) h
  apply congrArg (val F.active p)
  dsimp only [x,Frame.residualVector,r,pick,rowsAt,colsAt,blocksAt,cellsAt,y,z,D]
  abel

end
end OddCoverShape
#print axioms OddCoverShape.CofactorMarks.coarse_bound
#print axioms OddCoverShape.CofactorMarks.refined_bound
