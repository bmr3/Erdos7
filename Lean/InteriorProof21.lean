import Interior21

/-! From the geometric controls to the rounded positive-positive bill.
The factors of two on the exceptional first ternary layer cancel before
the common integer ceiling is taken. -/
namespace OddCoverPrefix21
open Finset OddCoverLive OddCoverShape OddCoverGroups OddCoverAxes
  OddCoverInteger OddCoverCoarse OddCoverSummary
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
set_option Elab.async false

variable {F : Frame} {t : ℕ}

lemma coeff (h : good t F) (q : Quad) :
    read t q % 16 = intercept F q.1 q.2 ∧ read t q / 16 % 16 = xSlope F q.2 ∧
    read t q / 256 = ySlope F q.2 := by
  have hc := List.all_eq_true.mp h (quadCode q).val (List.mem_range.mpr (quadCode q).isLt)
  simp only [Nat.add_zero,quad_decode16,Bool.and_eq_true,beq_iff_eq] at hc
  exact ⟨hc.1.1,hc.1.2,hc.2⟩

lemma control (h : good t F) {q : Quad} {u v : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v)
    {x y z : Bool} {r : Cube} (hr : r ∈ allowedPlaces q x y z) :
    affine F q.1 u v r + (u+1)*(v+1) ≤ plane t q x y z u v := by
  let a := if u = 1 then 1 else 2
  let b := if v = 1 then 1 else 2
  have ha : a + (u-2) = u := by unfold a;split <;> omega
  have hb : b + (v-2) = v := by unfold b;split <;> omega
  have he (f : Field3) : f r ≤ filter3 f x y z q.2 := by
    rw [← allowed_eq q]
    exact le_sup hr
  have hl : lin t q.1 a b r = affine F q.1 a b r := by
    obtain ⟨h₀,h₁,h₂⟩ := coeff h (q.1,r)
    simp only at h₀ h₁ h₂
    simp only [lin,h₀,h₁,h₂,affine]
  have hx : xSlope F r ≤ filter3 (fun p => read t (q.1,p)/16%16) x y z q.2 :=
    (coeff h (q.1,r)).2.1.ge.trans (he (fun p => read t (q.1,p)/16%16))
  have hy : ySlope F r ≤ filter3 (fun p => read t (q.1,p)/256) x y z q.2 :=
    (coeff h (q.1,r)).2.2.ge.trans (he (fun p => read t (q.1,p)/256))
  have hh : affine F q.1 u v r =
      lin t q.1 a b r + (u-2)*xSlope F r + (v-2)*ySlope F r := by
    rw [hl,affine,affine]
    conv => lhs; rw [← ha,← hb]
    ring
  have hp : plane t q x y z u v =
      filter3 (lin t q.1 a b) x y z q.2 +
        (u-2)*filter3 (fun p => read t (q.1,p)/16%16) x y z q.2 +
        (v-2)*filter3 (fun p => read t (q.1,p)/256) x y z q.2 + (u+1)*(v+1) := by
    unfold plane a b
    split_ifs <;> rfl
  rw [hh,hp]
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (he (lin t q.1 a b))
    (Nat.mul_le_mul_left _ hx)) (Nat.mul_le_mul_left _ hy)) _

lemma total_bound (F : Frame) (f : Weight) :
    ∑ z ∈ F.active, f z ≤ total (cellsOf F) f := by
  have he : F.active = (cellsOf F).toFinset := by
    ext z
    obtain ⟨i,j⟩ := z
    simp only [Frame.active,cells,mem_filter,mem_univ,true_and,List.mem_toFinset,cellsOf,
      List.mem_filter,decide_eq_true_eq,List.mem_product,List.mem_finRange]
  rw [he]
  exact total_le _ _

lemma base_bound (F : Frame) (b : Fin 2) (u v : ℕ) (r : Cube) :
    ∑ z ∈ F.active, (base F b u v r z - 2) ≤ affine F b u v r := by
  have he (z : Grid) : base F b u v r z - 2 =
      (Quad.score (b,r) F z - 1) + u*onRow r.1 (fun _ => 1) z +
        v*onCol r.2.1 (fun _ => 1) z + v*onBlock F r.2.2 (fun _ => 1) z := by
    simpa only [hingeTwo,one_mul] using decompose_base F (fun _ => 1) b u v r z
  simp only [he,sum_add_distrib,← mul_sum,affine,ySlope,Nat.mul_add,← Nat.add_assoc]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (total_bound _ _)
    (Nat.mul_le_mul_left _ (total_bound _ _))) (Nat.mul_le_mul_left _ (total_bound _ _)))
    (Nat.mul_le_mul_left _ (total_bound _ _))

lemma candidate_bound {P : Price} {m : ℕ}
    (hp : ∀ z ∈ F.active, ∀ n, P z n = m * (n-2)) (b : Fin 2) (u v : ℕ) (r : Cube) :
    candidate F P b u v r ≤ m * (affine F b u v r + (u+1)*(v+1)) := by
  rw [Nat.mul_add]
  refine Nat.add_le_add ?_ ?_
  · refine le_trans ?_ (Nat.mul_le_mul_left m (base_bound F b u v r))
    rw [mul_sum]
    exact sum_le_sum fun z hz => (hp z hz _).le
  · refine Finset.sup_le fun z hz => ?_
    rw [jump,hp z hz,hp z hz,← Nat.mul_sub]
    exact Nat.mul_le_mul_left m (by omega)

lemma scale_join {f g : Bool → ℕ} {m : ℕ} (n : ℕ) (h : ∀ b, f b ≤ m*g b) :
    joinN n f ≤ m*joinN n g := by
  rw [joinN,joinN,Nat.mul_add,mul_left_comm m n]
  exact Nat.add_le_add (h _) (Nat.mul_le_mul_left n (h _))

lemma layer_bound (h : good t F) {P : Price} {rate : ℕ}
    (hp : ∀ z ∈ F.active, ∀ n, P z n = rate * (n-2)) (S : Site F)
    (p : Cube) (q : Quad) (i j : ℕ) :
    OddCoverInteger.first S 0 (vertexCode p) P q (i+1) (j+1) ≤
    up (8*rate*proj t q (i+1) (j+1)) ((i+2)*((j+2)*((j+2)*(3^(i+2)*5^(j+2))))) := by
  let d := if i = 0 then 2 else 1
  have hx (z : Grid) : numX (x6 S 0 z p.1) (i+1) = d*2 := by
    have hh := x6_small S z p.1
    unfold d
    cases i <;> simp [numX]
    omega
  have hd : denX (i+1) = d*3^(i+2) := by
    unfold d
    cases i <;> simp [denX]
  have hw (z : Grid) (hz : z ∈ F.active) (n : ℕ) :
      weighted S 0 (vertexCode p) P (i+1) (j+1) z n = d*(8*rate)*(n-2) := by
    rw [weighted,OddCoverInteger.scale,Equiv.symm_apply_apply,hx,numY,hp z hz]
    ring
  have hc : coarse F (weighted S 0 (vertexCode p) P (i+1) (j+1)) q (i+1) (j+1)
      ≤ d*(8*rate)*proj t q (i+1) (j+1) := by
    refine scale_join _ fun x => scale_join _ fun y => scale_join _ fun z => ?_
    refine Finset.sup_le fun r hr => (candidate_bound hw _ _ _ r).trans ?_
    exact Nat.mul_le_mul_left _ (control h (by omega) (by omega) hr)
  have pos : 0 < coarseDen (i+1) (j+1) := by
    unfold coarseDen
    exact Nat.mul_pos (by omega) (Nat.mul_pos (by omega)
      (Nat.mul_pos (by omega) (Nat.mul_pos (denX_pos _) (denY_pos _))))
  refine up_bound _ _ _ pos ?_
  apply hc.trans
  rw [coarseDen,hd,denY]
  have hu := up_le (8*rate*proj t q (i+1) (j+1))
    ((i+2)*((j+2)*((j+2)*(3^(i+2)*5^(j+2))))) (by positivity)
  rw [mul_assoc d]
  exact (Nat.mul_le_mul_left d hu).trans (le_of_eq (by ring))

def split (S : Site F) (P : Price) (q : Quad) :=
  cut 1 11 8 (coarseLayer (fixed S 0) P q)

theorem tail_bound (h : good t F) {P : Price} {rate : ℕ}
    (hp : ∀ z ∈ F.active, ∀ n, P z n = rate * (n-2)) (S : Site F) (q : Quad) :
    (split S P q).tail ≤ cost t q rate := by
  simp only [split,cut,coarseLayer,fixed,cost,sumN_eq,add_comm 1]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => layer_bound h hp S _ q i j

def edge (S : Site F) (P : Price) (q : Quad) (p : Cube) :=
  let B := split S P q
  B.corners p + B.rows p.1 + B.cols p.2

theorem first_eq (S : Site F) (P : Price) (q : Quad) (p : Cube) :
    firstSum S 0 12 9 (vertexCode p) P q =
    edge S P q p + (split S P q).tail := by
  have he : (split S P q).eval p = firstSum S 0 12 9 (vertexCode p) P q :=
    (coarse_indep (fixed S 0) P q).eval 11 8 p
  simp only [← he,Slices.eval,edge,add_assoc]

end
end OddCoverPrefix21
#print axioms OddCoverPrefix21.tail_bound
#print axioms OddCoverPrefix21.first_eq
