import LayerKeys17

/-! A layer bound that retains only the branch b. The three other marks
may change between layers. The projection weights sum to the factor that
we cancel in the denominator. This cancellation preserves ceiling rounding. -/
namespace OddCoverAxes
open Finset OddCoverShape OddCoverLive OddCoverGroups OddCoverCoarse OddCoverInteger
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 7000

lemma coarse_upper20 (F : Frame) (P : Price) (u v : ℕ) (q : Marks) {N : ℕ}
    (h : ∀ i, candidate F P q.1 u v i ≤ N) :
    coarse F P q u v ≤ (u+1)*((v+1)*((v+1)*N)) := by
  have H (x y z : Bool) :
      (allowedPlaces q x y z).sup (candidate F P q.1 u v) ≤ N :=
    Finset.sup_le fun r _ => h r
  have J {n b : ℕ} {g : Bool → ℕ} (hh : ∀ x, g x ≤ b) : joinN n g ≤ (n+1)*b := by
    rw [joinN,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (hh _)) (hh _)
  exact J fun x => J fun y => J fun z => H x y z

lemma up_ceiling20 {a b d : ℕ} (hd : 0 < d) (h : a ≤ d*b) : up a d ≤ b := by
  unfold up
  rw [Nat.div_le_iff_le_mul hd,Nat.mul_comm b d]
  omega

def freeLayer20 (F : Frame) (P : Price) (b : Fin 2) : LayerTable :=
  fun u v p =>
    up (univ.sup (candidate F (weighted (leadingSite F p) 0 (vertexCode p) P u v) b u v))
      (denX u * denY v)

theorem first_le_free20 (F : Frame) (P : Price) (q : Marks) (u v : ℕ) (p : Cube) :
    OddCoverInteger.first (leadingSite F p) 0 (vertexCode p) P q u v ≤
      freeLayer20 F P q.1 u v p := by
  have hx := denX_pos u
  have hy := denY_pos v
  let M := weighted (leadingSite F p) 0 (vertexCode p) P u v
  have he (i : Places) : candidate F M q.1 u v i ≤
      (denX u * denY v) * freeLayer20 F P q.1 u v p :=
    (Finset.le_sup (f:=candidate F M q.1 u v) (mem_univ i)).trans
      (up_le _ _ (Nat.mul_pos hx hy))
  refine up_ceiling20 (d:=coarseDen u v) (by unfold coarseDen; positivity) ?_
  simpa only [coarseDen,Nat.mul_assoc] using coarse_upper20 F M u v q he

lemma free_indep20 (F : Frame) (P : Price) (b : Fin 2) :
    Independent 1 (freeLayer20 F P b) := by
  intro u v p q hx hy
  have he := (early F).w_eq P u v p q hx hy
  simp only [early] at he
  simp only [freeLayer20,he]

def freePeak20 (F : Frame) (P : Price) (p : Cube) :=
  univ.sup (fun b : Fin 2 => (cut 1 11 8 (freeLayer20 F P b)).eval p)

theorem rawPeak_le_free20 (F : Frame) (P : Price) (p : Cube) :
    rawPeak F 12 9 P p ≤ freePeak20 F P p := by
  refine Finset.sup_le fun q _ => le_trans ?_
    (Finset.le_sup (f:=fun b => (cut 1 11 8 (freeLayer20 F P b)).eval p) (mem_univ q.1))
  dsimp only
  rw [(free_indep20 F P q.1).eval 11 8 p]
  exact sum_le_sum fun u _ => sum_le_sum fun v _ => first_le_free20 F P q u v p

end
end OddCoverAxes
#print axioms OddCoverAxes.rawPeak_le_free20
