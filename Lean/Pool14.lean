import Window14
import Cheap13

/-!
# Lift cell weights to the plane

The reserve of the lifted Mix is exactly the weighted combination of the
140 vertex reserves, with one common scaling depending on the height.
-/
namespace OddCoverShape
open Finset OddCoverMixed OddCoverLive
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 4500

variable {n : ℕ} {F : Frame} {d t : Table n} {a b : ℕ}

structure Rule where
  w : Grid → Fin 3 → ℝ
  nn : ∀ z i, 0 ≤ w z i
  le : ∀ z, ∑ i, w z i ≤ 1
  x : Grid → Fin 5
  y : Grid → Fin 5

def Rule.mass (W : Rule) (z : Grid) := ∑ i, W.w z i

def Frame.loc (F : Frame) (p : Point) : Grid :=
  Function.invFun (fun z : Grid => (F.row z.1,F.col z.2)) (p.1 % 9,p.2 % 5)

theorem Frame.loc_cell (F : Frame) (d t : Table n) (a b s : ℕ) (z : Grid)
    {p : Point} (hp : p ∈ X a s d t F z ×ˢ Y b s d t F z) : F.loc p = z := by
  obtain ⟨hx,hy⟩ := mem_product.mp hp
  have hi : Function.Injective (fun z : Grid => (F.row z.1,F.col z.2)) := by
    intro u v h
    exact Prod.ext (F.row_inj (congrArg Prod.fst h)) (F.col_inj (congrArg Prod.snd h))
  rw [Frame.loc,(mem_filter.mp hx).2.1,(mem_filter.mp hy).2.1]
  exact Function.leftInverse_invFun hi z

def Region.weight (R : Region F d t a b) (s : ℕ) (z : Grid) : ℝ :=
  if hz : z ∈ F.active then (R.tx s z hz).scale * (R.ty s z hz).scale else 0

lemma Region.weight_bounds (R : Region F d t a b) (s : ℕ) (z : Grid) :
    0 ≤ R.weight s z ∧ R.weight s z ≤ 1 := by
  unfold Region.weight
  split
  next hz =>
    let X := R.tx s z hz
    let Y := R.ty s z hz
    exact ⟨mul_nonneg X.nn Y.nn,mul_le_one₀ X.le Y.nn Y.le⟩
  · simp

def Region.mix (R : Region F d t a b) (s : ℕ) (W : Rule) : Mix where
  wt p i := R.weight s (F.loc p) * W.w (F.loc p) i
  off _ := 0
  x p := (W.x (F.loc p)).val
  y p := (W.y (F.loc p)).val
  hw p i := mul_nonneg (R.weight_bounds _ _).1 (W.nn _ _)
  hw' p := by
    rw [← mul_sum]
    exact (mul_le_of_le_one_right (R.weight_bounds _ _).1 (W.le _)).trans
      (R.weight_bounds _ _).2
  ho _ := zero_lt_one
  hx _ := Nat.cast_le.mpr (show (W.x _).val ≤ 4 by omega) |>.trans (by norm_num)
  hy _ := Nat.cast_le.mpr (show (W.y _).val ≤ 4 by omega) |>.trans (by norm_num)

def cellArea (a b : ℕ) : ℝ := (3:ℝ)^(a+1) * (5:ℝ)^(b+1)

lemma Region.cell_mass (R : Region F d t a b) (s : ℕ) (W : Rule)
    (z : Grid) (hz : z ∈ F.active) :
    ∑ p ∈ X a s d t F z ×ˢ Y b s d t F z, (R.mix s W).mass p =
    cellArea a b * ((1-R.dx s z)*(1-R.dy s z)*W.mass z) := by
  have he (p : Point) (hp : p ∈ X a s d t F z ×ˢ Y b s d t F z) :
      (R.mix s W).mass p = R.weight s z * W.mass z := by
    simp only [Mix.mass,Region.mix,F.loc_cell d t a b s z hp,← mul_sum,Rule.mass]
  rw [sum_congr rfl he,sum_const,card_product,nsmul_eq_mul,Nat.cast_mul,
    Region.weight,dif_pos hz]
  calc
    _ = (((X a s d t F z).card:ℝ) * (R.tx s z hz).scale) *
        (((Y b s d t F z).card:ℝ) * (R.ty s z hz).scale) * W.mass z := by ring
    _ = _ := by rw [(R.tx s z hz).total,(R.ty s z hz).total,cellArea]; norm_num; ring

theorem Region.window_mass (R : Region F d t a b) (s : ℕ) (W : Rule) :
    (∑ p ∈ window a b s d t F, (R.mix s W).mass p) =
      cellArea a b * ∑ z ∈ F.active, (1-R.dx s z)*(1-R.dy s z)*W.mass z := by
  rw [window,sum_biUnion,mul_sum]
  · exact sum_congr rfl (R.cell_mass s W)
  · intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro p hi hj
    exact hij ((F.loc_cell d t a b s i hi).symm.trans (F.loc_cell d t a b s j hj))

def Site.funds (S : Site F) (s : ℕ) (W : Rule) (i : Row) (j : VertY) :=
  (∑ z ∈ F.active, (1-S.vx s z i)*(1-S.vy s z j)*W.mass z) - (cost s:ℝ)/120

lemma Mixture.probability (D : Mixture F) : (∑ i, ∑ j, D.p i * D.q j) = 1 := by
  simp [← mul_sum,D.q_sum,D.p_sum]

theorem Region.reserve_eq (R : Region F d t a b) (s : ℕ) (W : Rule) :
    reserve a b s (window a b s d t F) (R.mix s W) =
      cellArea a b * ∑ i, ∑ j, (R.p i * R.q j) * R.funds s W i j := by
  rw [reserve, R.window_mass]
  have h (z : Grid) :
      (1-R.dx s z)*(1-R.dy s z)*W.mass z =
        ∑ i, ∑ j, R.p i * R.q j * ((1-R.vx s z i)*(1-R.vy s z j)*W.mass z) := by
    rw [R.interpolate_area s z]
    simp only [sum_mul,mul_assoc]
  simp only [Site.funds,mul_sub _ _ ((cost s:ℝ)/120),sum_sub_distrib,← sum_mul,R.probability,one_mul]
  simp_rw [h]
  simp only [mul_sum]
  rw [sum_comm (s:=F.active)]
  have ex (i : Row) : ∑ z ∈ F.active, ∑ j,
      cellArea a b * (R.p i * R.q j * ((1-R.vx s z i)*(1-R.vy s z j)*W.mass z)) =
      ∑ j, ∑ z ∈ F.active,
      cellArea a b * (R.p i * R.q j * ((1-R.vx s z i)*(1-R.vy s z j)*W.mass z)) :=
    sum_comm
  simp_rw [ex]
  congr 1
  rw [cellArea,pow_succ,pow_succ]
  ring
/-- Rows run in the outer loop, then columns, then blocks, as in Reserve13. -/
def vertexCode : Row × VertY ≃ Fin 140 :=
  (Equiv.prodCongr (Equiv.refl Row) (finProdFinEquiv (m:=4) (n:=7))).trans
    (finProdFinEquiv (m:=5) (n:=28))

lemma vertexCode_val (i : Row) (j : VertY) :
    (vertexCode (i,j)).val = 28 * i.val + 7 * j.1.val + j.2.val := by
  simp [vertexCode,finProdFinEquiv]; omega

def Region.coeff (R : Region F d t a b) (k : Fin 140) :=
  cellArea a b * (R.p (vertexCode.symm k).1 * R.q (vertexCode.symm k).2)

lemma Region.coeff_nn (R : Region F d t a b) (k : Fin 140) : 0 ≤ R.coeff k :=
  mul_nonneg (by unfold cellArea; positivity) (mul_nonneg (R.p_nn _) (R.q_nn _))

lemma Region.weighted (R : Region F d t a b) (f : Fin 140 → ℝ) :
    (∑ k, R.coeff k * f k) =
      cellArea a b * ∑ i, ∑ j, R.p i * R.q j * f (vertexCode (i,j)) := by
  rw [← Fintype.sum_prod_type (fun ij : Row × VertY =>
      R.p ij.1 * R.q ij.2 * f (vertexCode ij)),mul_sum]
  symm
  apply Fintype.sum_equiv vertexCode
  intro z
  simp [Region.coeff,mul_assoc]

theorem Region.lower (R : Region F d t a b) (s : ℕ) (W : Rule) (row : ℕ)
    (hf : ∀ i j, supportMass row (vertexCode (i,j)) ≤ R.funds s W i j) :
    (∑ k, R.coeff k * supportMass row k) ≤
      reserve a b s (window a b s d t F) (R.mix s W) := by
  rw [R.reserve_eq,R.weighted]
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum fun i _ => sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (hf i j) (mul_nonneg (R.p_nn i) (R.q_nn j)))
    (by unfold cellArea; positivity)

end
end OddCoverShape
#print axioms OddCoverShape.Region.reserve_eq
#print axioms OddCoverShape.Region.lower
