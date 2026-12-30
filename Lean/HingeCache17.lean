import PeakBound17

/-! An exact formula for both central prices. The table is reused for
all layers with one common cell weight function. The penalty of one unit
in the gain applies precisely to cells with no marks. -/
namespace OddCoverAxes
open Finset OddCoverShape OddCoverLive OddCoverGroups OddCoverCoarse OddCoverInteger
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 7000

structure HingeTable where
  row : Row → ℕ
  col : Col → ℕ
  block : Block → ℕ
  intercept : Marks → ℕ
  touched : Marks → ℕ
  largest : ℕ

def HingeTable.atMark (H : HingeTable) (b : Fin 2) (u v : ℕ) (r : Cube) :=
  let t := (u+1)*(v+1)
  H.intercept (b,r) + u*H.row r.1 + v*H.col r.2.1 + v*H.block r.2.2 +
    max (H.largest*(t-1)) (H.touched (b,r)*t)

def touch (F : Frame) (w : Weight) (j : Quad) (z : Grid) :=
  if j.score F z = 0 then 0 else w z

def hingeTable (F : Frame) (w : Weight) : HingeTable where
  row i := ∑ z ∈ F.active, onRow i w z
  col i := ∑ z ∈ F.active, onCol i w z
  block i := ∑ z ∈ F.active, onBlock F i w z
  intercept j := ∑ z ∈ F.active, w z * (Quad.score j F z - 1)
  touched j := F.active.sup (touch F w j)
  largest := F.active.sup w

lemma decompose_base (F : Frame) (w : Weight) (b : Fin 2)
    (u v : ℕ) (r : Cube) (z : Grid) :
    hingeTwo w z (base F b u v r z) =
      w z * (Quad.score (b,r) F z - 1) +
      u * onRow r.1 w z + v * onCol r.2.1 w z + v * onBlock F r.2.2 w z := by
  have ha : base F b u v r z - 2 =
      (Quad.score (b,r) F z - 1) +
        (if r.1 = z.1 then u else 0) +
        (if r.2.1 = z.2 then v else 0) +
        (if r.2.2 = F.block z then v else 0) := by
    simp only [base,Quad.score]
    split_ifs <;> omega
  simp only [hingeTwo,ha,onRow,onCol,onBlock,Nat.mul_add,mul_ite,mul_zero]
  simp only [Nat.mul_comm (w z)]

lemma decompose_jump (F : Frame) (w : Weight) (b : Fin 2)
    (u v : ℕ) (r : Cube) (z : Grid) (t : ℕ) :
    jump (hingeTwo w) (base F b u v r) t z =
      max (w z * (t-1)) (touch F w (b,r) z * t) := by
  have h : base F b u v r z = 1 ↔ Quad.score (b,r) F z = 0 := by
    simp only [base,Quad.score]
    split_ifs <;> norm_num <;> omega
  rw [jump,hingeTwo,hingeTwo,← Nat.mul_sub,touch]
  have h1 : 1 ≤ base F b u v r z := by unfold base; omega
  split_ifs with hs
  · rw [h.mpr hs,zero_mul,max_eq_left (Nat.zero_le _)]
    exact congrArg (w z * ·) (by omega)
  · have hn := mt h.mp hs
    rw [max_eq_right (Nat.mul_le_mul_left _ (by omega))]
    exact congrArg (w z * ·) (by omega)

lemma supTimes (s : Finset Grid) (f g : Weight) (a b : ℕ) :
    s.sup (fun z => max (f z * a) (g z * b)) =
      max (s.sup f * a) (s.sup g * b) := by
  have aux (k : Weight) (t : ℕ) (m : ℕ) (hk : ∀ z ∈ s, k z * t ≤ m) :
      s.sup k * t ≤ m := by
    by_cases ht : t = 0
    · simp [ht]
    · exact (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero ht)).mp
        (Finset.sup_le (fun z hz => (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero ht)).mpr (hk z hz)))
  refine le_antisymm (Finset.sup_le fun z hz => max_le_max
    (Nat.mul_le_mul_right _ (le_sup hz)) (Nat.mul_le_mul_right _ (le_sup hz))) (max_le ?_ ?_)
  · apply aux
    exact fun z hz => (le_max_left _ _).trans (le_sup (f:=fun z => max (f z * a) (g z * b)) hz)
  · apply aux
    exact fun z hz => (le_max_right _ _).trans (le_sup (f:=fun z => max (f z * a) (g z * b)) hz)

theorem candidate_exact (F : Frame) (w : Weight) (b : Fin 2) (u v : ℕ) :
    candidate F (hingeTwo w) b u v = (hingeTable F w).atMark b u v := by
  funext r
  simp only [candidate,value,gain,decompose_base,
    sum_add_distrib,← mul_sum,HingeTable.atMark,hingeTable]
  refine congrArg₂ (· + ·) rfl ?_
  rw [← supTimes]
  exact sup_congr rfl (fun z _ => decompose_jump F w b u v r z _)

def reprX : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | _+2 => 2

def reprY : ℕ → ℕ
  | 0 => 0
  | _+1 => 1

lemma weightAt_repr (b : Fin 2) (w : Weight) (u v : ℕ) (p : Cube) :
    weightAt b w u v p = weightAt b w (reprX u) (reprY v) p := by
  rcases u with _|_|u <;> cases v <;> rfl

def hingeLayer (F : Frame) (w : Weight) (j : Marks) : LayerTable :=
  fun u v p =>
    let H := hingeTable F (weightAt F.b w (reprX u) (reprY v) p)
    up (project (H.atMark j.1 u v) u v j.2) (coarseDen u v)

theorem hingeLayer_eq (F : Frame) (w : Weight) (j : Marks) :
    coarseLayer (early F) (hingeTwo w) j = hingeLayer F w j := by
  funext u v p
  simp only [coarseLayer,early,first_projection,weightAt_eq,candidate_exact]
  rw [weightAt_repr]
  rfl

theorem hinge_short (F : Frame) (w : Weight) (j : Marks) (p : Cube) :
    rawShort F 12 9 (hingeTwo w) j p = (cut 1 11 8 (hingeLayer F w j)).eval p := by
  rw [rawShort_eq,hingeLayer_eq]

theorem hinge_peak (F : Frame) (w : Weight) (p : Cube) :
    rawPeak F 12 9 (hingeTwo w) p = cutMax 1 11 8 (hingeLayer F w) p := by
  rw [rawPeak_eq,show coarseLayer (early F) (hingeTwo w) = hingeLayer F w from
    funext (hingeLayer_eq F w)]

end
end OddCoverAxes
#print axioms OddCoverAxes.candidate_exact
#print axioms OddCoverAxes.hinge_short
#print axioms OddCoverAxes.hinge_peak
