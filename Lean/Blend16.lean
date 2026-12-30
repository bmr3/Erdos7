import Primary15

/-! Stage zero is an interpolation of three independent pairs of
vertices. The numerator weights are 2 and 1 on rows and 4 and 1 on
each of columns and blocks. These identities are exact before taking
the spatial maxima. -/
namespace OddCoverCoarse
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverGroups OddCoverClip
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
variable {F : Frame} {ι : Type} [Fintype ι]

def line (t : ℝ) (a b i : ι) :=
  ((if a = i then t else 0) + (if b = i then 1 else 0))/(t+1)

lemma line_sum (t : ℝ) (a b : ι) (f : ι → ℝ) :
    ∑ i, line t a b i * f i = (t*f a + f b)/(t+1) := by
  simp only [line,div_mul_eq_mul_div,← sum_div,add_mul,sum_add_distrib,ite_mul,zero_mul,
    one_mul,sum_ite_eq,mem_univ,if_true]

def ylaw (D : Site F) (k j : VertY) :=
  line 4 D.col k.1 j.1 * line 4 D.bl k.2 j.2

lemma ylaw_sum (D : Site F) (k : VertY) (f : VertY → ℝ) :
    ∑ j, ylaw D k j * f j =
    (4*((4*f (D.col,D.bl)+f (D.col,k.2))/5) + ((4*f (k.1,D.bl)+f (k.1,k.2))/5))/5 := by
  rw [Fintype.sum_prod_type]
  simp only [ylaw,mul_assoc,← mul_sum]
  rw [line_sum 4 D.col k.1 (fun c => ∑ j, line 4 D.bl k.2 j * f (c,j)),
    line_sum 4 D.bl k.2 (fun j => f (D.col,j)),line_sum 4 D.bl k.2 (fun j => f (k.1,j))]
  norm_num

def weight (D : Site F) (w r : Places) :=
  line 2 D.row w.1 r.1 * ylaw D w.2 r.2

def avg (D : Site F) (w : Places) (f : Places → ℝ) := ∑ r, weight D w r * f r

lemma weight_nn (D : Site F) (w r : Places) : 0 ≤ weight D w r := by
  unfold weight ylaw line
  split_ifs <;> norm_num

lemma avg_prod (D : Site F) (w : Places) (f : Row → ℝ) (g : VertY → ℝ) :
    avg D w (fun r => f r.1 * g r.2) =
     (∑ i, line 2 D.row w.1 i * f i) * ∑ j, ylaw D w.2 j * g j := by
  unfold avg
  rw [Fintype.sum_prod_type,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [weight]
  ring

lemma weight_sum (D : Site F) (w : Places) : ∑ r, weight D w r = 1 := by
  have h := avg_prod D w (fun _ => 1) (fun _ => 1)
  rw [line_sum 2 D.row w.1 (fun _ => 1),ylaw_sum D w.2 (fun _ => 1)] at h
  norm_num [avg] at h
  exact h

def dx (z : Grid) (i : Row) := xInd z i / 2
def dy (F : Frame) (z : Grid) (j : VertY) := (cInd z j + bInd F z j) / 4

lemma dx_bounds (z : Grid) (i : Row) : 0 ≤ dx z i ∧ dx z i ≤ 1/2 := by
  unfold dx xInd
  split <;> norm_num

lemma dy_bounds (F : Frame) (z : Grid) (j : VertY) : 0 ≤ dy F z j ∧ dy F z j ≤ 1/2 := by
  unfold dy cInd bInd
  split_ifs <;> norm_num

lemma vx_aff (D : Site F) (z : Grid) (i : Row) :
    D.vx 0 z i = (2 * dx z D.row + dx z i)/3 := by
  simp only [Site.vx,Site.horizontal,OddCoverClip.horizontal,dx,xInd,decide_eq_true_eq,lt_self_iff_false,
    false_and,if_false]
  split_ifs <;> norm_num

lemma vy_aff (D : Site F) (z : Grid) (k : VertY) :
    D.vy 0 z k =
    (4*((4*dy F z (D.col,D.bl)+dy F z (D.col,k.2))/5) +
       ((4*dy F z (k.1,D.bl)+dy F z (k.1,k.2))/5))/5 := by
  simp only [Site.vy,Site.vertical,OddCoverClip.vertical,dy,cInd,bInd,decide_eq_true_eq,
    show ¬ (1 < (0:ℕ)) by decide,false_and,if_false]
  split_ifs <;> norm_num

lemma vx_bounds (D : Site F) (z : Grid) (i : Row) : 0 ≤ D.vx 0 z i ∧ D.vx 0 z i ≤ 1/2 := by
  rw [vx_aff]
  have := dx_bounds z D.row
  have := dx_bounds z i
  constructor <;> linarith

lemma vy_bounds (D : Site F) (z : Grid) (k : VertY) : 0 ≤ D.vy 0 z k ∧ D.vy 0 z k ≤ 1/2 := by
  rw [vy_aff]
  have a := dy_bounds F z (D.col,D.bl)
  have b := dy_bounds F z (D.col,k.2)
  have c := dy_bounds F z (k.1,D.bl)
  have d := dy_bounds F z (k.1,k.2)
  constructor <;> linarith

theorem blend_site (D : Site F) (w : Places) (z : Grid)
    (f g : ℝ → ℝ) (a b c d : ℝ)
    (hf : ∀ x, 0 ≤ x → x ≤ 1/2 → f x = a + b*x)
    (hg : ∀ x, 0 ≤ x → x ≤ 1/2 → g x = c + d*x) :
    f (D.vx 0 z w.1) * g (D.vy 0 z w.2) =
      avg D w (fun r => f (dx z r.1)*g (dy F z r.2)) := by
  rw [avg_prod D w (fun i => f (dx z i)) (fun j => g (dy F z j)),
    line_sum 2 D.row w.1 (fun i => f (dx z i)),ylaw_sum D w.2 (fun j => g (dy F z j))]
  have h1 (i : Row) := hf (dx z i) (dx_bounds z i).1 (dx_bounds z i).2
  have h2 (j : VertY) := hg (dy F z j) (dy_bounds F z j).1 (dy_bounds F z j).2
  rw [hf _ (vx_bounds D z w.1).1 (vx_bounds D z w.1).2,
      hg _ (vy_bounds D z w.2).1 (vy_bounds D z w.2).2,vx_aff,vy_aff]
  simp only [h1,h2]
  ring

lemma layer_aff (p : ℝ) (hp : 2 ≤ p) (u : ℕ) :
    ∃ a b : ℝ, ∀ x : ℝ, 0 ≤ x → x ≤ 1/2 → layer p x u = a + b*x := by
  have h : 0 ≤ 1/p := by apply div_nonneg zero_le_one;linarith
  have hu : 1/p ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hp
  have ht {x : ℝ} (hx : x ≤ 1/2) (n : ℕ) (hn : 1 ≤ n) :
      min (1-x) ((1/p)^n) = (1/p)^n :=
    tail h (by linarith) (by rw [pow_one];linarith) hn
  cases u with
  | zero =>
    refine ⟨1-1/p,-1,fun x hx hX => ?_⟩
    rw [layer,ht hX 1 le_rfl,pow_zero,pow_one,min_eq_left (by linarith)]
    ring
  | succ u =>
    refine ⟨(1/p)^(u+1)-(1/p)^(u+2),0,fun x _ hX => ?_⟩
    rw [layer,ht hX _ (by omega),ht hX _ (by omega),zero_mul,add_zero]

theorem blend_layer (D : Site F) (w : Places) (z : Grid) (u v : ℕ) :
    layer 3 (D.vx 0 z w.1) u * layer 5 (D.vy 0 z w.2) v =
    avg D w (fun r => layer 3 (dx z r.1) u * layer 5 (dy F z r.2) v) := by
  obtain ⟨a,b,hf⟩ := layer_aff 3 (by norm_num) u
  obtain ⟨c,d,hg⟩ := layer_aff 5 (by norm_num) v
  exact blend_site D w z (fun x => layer 3 x u) (fun x => layer 5 x v) a b c d hf hg

end
end OddCoverCoarse
#print axioms OddCoverCoarse.blend_layer
