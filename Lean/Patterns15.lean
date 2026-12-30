import Low14
import Fixed11

/-! An arbitrary cofactor can be completed to one consistent placement
for each pair of depths, without weakening the four observed positions. -/
namespace OddCoverShape
open Finset OddCoverLive OddCoverMixed OddCoverCoupling
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 6500

variable {n : ℕ} {F : Frame} {d t : Table n} {w : Tail7}

def liftLow (P : LowPositions n) : Table n := fun k j =>
  if j = 0 then (P k).1.val else if j = 1 then (P k).2.val else 0

theorem low_lift (P : LowPositions n) : low (liftLow P) = P := by
  funext i
  apply Prod.ext <;> apply Fin.ext
  · exact Nat.mod_eq_of_lt (P i).1.isLt
  · exact Nat.mod_eq_of_lt (P i).2.isLt

def spotRow (r : Row) (z : Grid) : ℝ := if r = z.1 then 1 else 0
def spotCol (c : Col) (z : Grid) : ℝ := if c = z.2 then 1 else 0
def spotBlock (F : Frame) (b : Block) (z : Grid) : ℝ := if b = F.block z then 1 else 0
def spotCell (g z : Grid) : ℝ := if g = z then 1 else 0
def spotBase (b : Fin 2) (z : Grid) : ℝ := 1 + if b = branch z.1 then 1 else 0

def footprint (F : Frame) (g : Grid) (i j : ℕ) (z : Grid) : ℝ :=
  if i = 0 then
    if j = 0 then 1 else spotCol g.2 z
  else if i = 1 then
    if j = 0 then (if branch g.1 = branch z.1 then 1 else 0) else spotBlock F (F.block g) z
  else
    if j = 0 then spotRow g.1 z else spotCell g z

lemma footprint_nn (F : Frame) (g : Grid) (i j : ℕ) (z : Grid) :
    0 ≤ footprint F g i j z := by
  unfold footprint spotCol spotBlock spotRow spotCell
  split_ifs <;> norm_num

lemma Agrees.footprint {g z : Grid} {i j : ℕ} (h : Agrees F i j g z) :
    OddCoverShape.footprint F g i j z = 1 := by
  unfold OddCoverShape.footprint spotCol spotBlock spotRow spotCell
  by_cases hi : i = 0
  · by_cases hj : j = 0
    · simp [hi,hj]
    · simp [hi,hj,h.col (by omega)]
  by_cases hi' : i = 1
  · by_cases hj : j = 0
    · simp [hi',hj,h.side (by omega)]
    · simp [hi',hj,h.block (by omega) (by omega)]
  by_cases hj : j = 0
  · simp [hi,hi',hj,h.row (by omega)]
  · simp [hi,hi',hj,h.cell (by omega) (by omega)]

def CofactorMarks.load (A : CofactorMarks F d t w) (u v : ℕ) (z : Grid) : ℝ :=
  ∑ i ∈ range (u+3), ∑ j ∈ range (v+2), footprint F (A.atDepth i j) i j z

theorem CofactorMarks.load_dom (A : CofactorMarks F d t w) (hi : Function.Injective d)
    (S : Finset (Fin n)) (ht : ∀ i ∈ S, tail7 d i = w) (u v : ℕ)
    {z : Grid} (hz : z ∈ F.active) :
    (∑ i ∈ S, layerMask d (low t) F z u v i) ≤ A.load u v z := by
  let P (i : Fin n) := possible d t F z i ∧ d i 0 - 2 ≤ u ∧ d i 1 - 1 ≤ v
  let T := S.filter P
  let g := fun i => (d i 0,d i 1)
  let f (ij : ℕ × ℕ) := footprint F (A.atDepth ij.1 ij.2) ij.1 ij.2 z
  have hinj : Set.InjOn g T := by
    intro i hi' j hj he
    have K : T ⊆ S := filter_subset _ _
    exact label_inj hi ((ht i (K hi')).trans (ht j (K hj)).symm)
      (congrArg Prod.fst he) (congrArg Prod.snd he)
  have hsub : T.image g ⊆ range (u+3) ×ˢ range (v+2) := by
    refine image_subset_iff.mpr fun i hi' => ?_
    obtain ⟨_,_,hx,hy⟩ := mem_filter.mp hi'
    exact mem_product.mpr ⟨mem_range.mpr (show d i 0 < u+3 by omega),
      mem_range.mpr (show d i 1 < v+2 by omega)⟩
  calc
    _ = ∑ i ∈ T, (1:ℝ) := by
      unfold T
      rw [← mask_eq,sum_filter]
      exact sum_congr rfl fun i _ => by simp only [nestedWeights]
    _ = ∑ ij ∈ T.image g, f ij := by
      rw [sum_image hinj]
      refine sum_congr rfl fun i hi' => ?_
      obtain ⟨hs,⟨x,y,hx,hy,ha⟩,_⟩ := mem_filter.mp hi'
      exact (A.agrees (d i 0) (d i 1) z hz ⟨i,x,y,ht i hs,rfl,rfl,hx,hy,ha⟩).footprint.symm
    _ ≤ ∑ ij ∈ range (u+3) ×ˢ range (v+2), f ij :=
      sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => footprint_nn _ _ _ _ _
    _ = _ := by rw [sum_product]; rfl

theorem CofactorMarks.load_low {P : LowPositions n} (A : CofactorMarks F d (liftLow P) w)
    (hi : Function.Injective d) (S : Finset (Fin n)) (ht : ∀ i ∈ S, tail7 d i = w)
    (u v : ℕ) {z : Grid} (hz : z ∈ F.active) :
    (∑ i ∈ S, layerMask d P F z u v i) ≤ A.load u v z := by
  simpa only [low_lift] using A.load_dom hi S ht u v hz

theorem CofactorMarks.primary_le (A : CofactorMarks F d t w) (u v : ℕ) (z : Grid) :
    1 + (A.quad.score F z : ℝ) ≤ A.load u v z := by
  have hu : range 3 ⊆ range (u+3) := range_mono (by omega)
  have hv : range 2 ⊆ range (v+2) := range_mono (by omega)
  have h0 : 1 + (A.quad.score F z : ℝ) ≤ A.load 0 0 z := by
    simp only [CofactorMarks.load,CofactorMarks.quad,Quad.score,Nat.zero_add,
      sum_range_succ,range_zero,sum_empty,footprint,spotCol,spotBlock,spotCell,spotRow]
    push_cast
    split_ifs <;> norm_num
  apply h0.trans
  unfold CofactorMarks.load
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ =>
    sum_nonneg fun _ _ => footprint_nn _ _ _ _ _))
  exact sum_le_sum fun _ _ => sum_le_sum_of_subset_of_nonneg hv fun _ _ _ => footprint_nn _ _ _ _ _

end
end OddCoverShape
#print axioms OddCoverShape.CofactorMarks.load_low
#print axioms OddCoverShape.CofactorMarks.primary_le
