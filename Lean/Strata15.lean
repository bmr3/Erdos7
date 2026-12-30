import TailPrice15

/-! Two conditional prices suffice for every value of the knob and all
observed scores. The second uses the law conditional on a positive digit. -/
namespace OddCoverSlots
open Finset OddCoverLive OddCoverAnalytic OddCoverGroups OddCoverTriple OddCoverShape OddCoverMixed
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

def part (v : Tail7) (a : Bool) (f : ℕ → ℝ) :=
  if a then collapse 7 7 (max 1 (v 0)) 1 (fun m => charge (tailDigits v) m (v 0) f)
  else if v 0 = 0 then charge (tailDigits v) 1 (v 0) f else 0

def factor7 (k : Fin 3) (x y : ℝ) (a : Bool) :=
  if a then cap7 (knob k)/7 else gamma7 (knob k) x y * (1-cap7 (knob k)/7)

def share (W : Rule) (z : Grid) (a : Bool) :=
  ∑ k, mix W z k * factor7 k (W.x z).val (W.y z).val a

lemma share_nn (W : Rule) (z : Grid) (a : Bool) : 0 ≤ share W z a := by
  refine sum_nonneg fun k _ => mul_nonneg (mix_nn W z k) ?_
  obtain ⟨hp,hu⟩ := cap7_bounds (knob_le k)
  have hx : ((W.x z).val : ℝ) ≤ 4 := by exact_mod_cast (show (W.x z).val ≤ 4 by omega)
  have hy : ((W.y z).val : ℝ) ≤ 4 := by exact_mod_cast (show (W.y z).val ≤ 4 by omega)
  unfold factor7
  split
  · positivity
  · exact mul_nonneg (gamma7_bounds (knob_le k) hx hy).1 (by linarith)

lemma split_first (r : ℕ) (c g : ℝ) (G : ℕ → ℝ) :
    firstCollapse 7 c g r G =
      g*(1-c/7)*(if r = 0 then G 1 else 0) +
      (c/7)*collapse 7 7 (max 1 r) 1 G := by
  have hh (t : ℕ) (ht : 0 < t) :
      collapse 7 c t 1 G = c/7*collapse 7 7 t 1 G := by
    unfold collapse
    rw [mul_add,mul_sum]
    refine congrArg₂ (· + ·) (sum_congr rfl fun j hj => ?_) ?_
    · have hj0 := (ht.trans_le (mem_Ico.mp hj).1).ne'
      simp only [density15,if_neg hj0]
      norm_num
      ring
    · have hv := (ht.trans_le (le_max_left t (15/1))).ne'
      simp only [survival,if_neg hv]
      norm_num
      ring
  by_cases hr : r = 0
  · subst r
    rw [firstCollapse,if_pos rfl,if_pos rfl,max_eq_left (Nat.zero_le 1),← hh 1 (by decide)]
    have hrange : Ico 0 (15/1) = insert 0 (Ico 1 (15/1)) := by
      ext j
      simp only [mem_Ico,mem_insert]
      omega
    unfold collapse
    rw [hrange,sum_insert (by simp)]
    norm_num [density15,survival]
    ring
  · rw [firstCollapse,if_neg hr,if_neg hr,max_eq_right (by omega : 1 ≤ r),hh r (by omega)]
    ring

theorem tailAfter_parts (v : Tail7) (W : Rule) (z : Grid) (f : ℕ → ℝ) :
    tailAfter v W z f = ∑ a : Bool, share W z a * part v a f := by
  unfold tailAfter tailLater share
  simp only [split_first,sum_mul]
  rw [sum_comm (s := (univ : Finset Bool))]
  refine sum_congr rfl fun k _ => ?_
  by_cases hv : v 0 = 0 <;> simp [factor7,part,hv]
  <;> ring

end
end OddCoverSlots
#print axioms OddCoverSlots.tailAfter_parts
#print axioms OddCoverSlots.share_nn
