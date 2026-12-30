import Moment13
import Realize13

/-!
# A direct low-point test with cofactor multiplicity three

No maximal height is fixed. We only need the zeroth atom and the first
moment of each nested law. The resulting estimate controls the actual
local price, independently of the exported rows.
-/
namespace OddCoverTriple
open OddCoverMixed OddCoverLive OddCoverAnalytic Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
variable {ι : Type*} [Fintype ι]

def sig (qs : List (Axis ι)) (i : ι) : List ℕ := qs.map (fun q => q.d i)

def Limited (qs : List (Axis ι)) (w : ι → ℝ) (M : ℕ) :=
  ∀ a : List ℕ, (∑ i, if sig qs i = a then w i else 0) ≤ 3*(M:ℝ)

lemma limited_step {q : Axis ι} {qs : List (Axis ι)} {w : ι → ℝ} {M : ℕ}
    (h : Limited (q::qs) w M) (j : ℕ) :
    Limited qs (q.accept j w) (M*(j+1)) := by
  intro a
  have bound := sum_le_sum (s := range (j+1)) fun e _ => h (e::a)
  rw [sum_comm] at bound
  have eq (i : ι) :
      (∑ e ∈ range (j+1), if sig (q::qs) i = e::a then w i else 0) =
        if sig qs i = a then q.accept j w i else 0 := by
    by_cases ha : sig qs i = a
    · simp [sig, ← show qs.map (fun p => p.d i) = a from ha,Axis.accept]
    · have hn : qs.map (fun p => p.d i) ≠ a := ha
      simp [sig, hn]
  simp only [eq, sum_const, card_range, nsmul_eq_mul] at bound
  exact bound.trans_eq (by push_cast;ring)

lemma endpoint_count {q : Axis ι} {qs : List (Axis ι)} {w : ι → ℝ} {M : ℕ}
    (h : Limited (q::qs) w M) (hw : ∀ i, 0 ≤ w i) (e : ℕ) :
    (∑ i ∈ endpoints q qs univ, if q.d i = e+1 then w i else 0) ≤ 3*(M:ℝ) := by
  refine le_trans ?_ (h ((e+1)::qs.map (fun _ => 0)))
  rw [endpoints, sum_filter]
  apply sum_le_sum
  intro i _
  have nn : 0 ≤ (if sig (q::qs) i = (e+1)::qs.map (fun _ => 0) then w i else 0) := by
    split <;> simp [hw i]
  split
  · next hh =>
    have he : sig qs i = qs.map (fun _ => 0) := by
      apply List.map_congr_left
      exact fun p hp => Nat.eq_zero_of_not_pos (fun he => hh.2 ⟨p,hp,he⟩)
    split
    · next hd => rw [if_pos (by simp [sig,hd,show qs.map (fun p => p.d i) = _ from he])]
    · exact nn
  · exact nn

lemma endpoint_budget {q : Axis ι} {qs : List (Axis ι)} {w : ι → ℝ} {M : ℕ}
    (h : Limited (q::qs) w M) (hw : ∀ i, 0 ≤ w i) (hp : q.pad = 0) :
    ((q.p:ℝ)-1)*q.budget (endpoints q qs univ) w ≤ 3*M := by
  let S := endpoints q qs univ
  have eq : ((q.p:ℝ)-1)*q.budget S w =
      ∑ a ∈ range q.H, geom q.p a * ∑ i ∈ S, if q.d i = a+1 then w i else 0 := by
    simp only [Axis.budget,hp,zero_add,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    have hpos : 0 < q.d i := (mem_filter.mp hi).2.1
    have htop := q.hd i
    rw [sum_eq_single_of_mem (q.d i - 1) (mem_range.mpr (by omega))]
    · rw [geom,Nat.sub_add_cancel hpos,if_pos rfl]
      ring
    · intro a _ hne
      rw [if_neg (by omega : q.d i ≠ a+1),mul_zero]
  rw [eq]
  refine (sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (endpoint_count h hw a)
    (geom_nonneg q a)).trans ?_
  rw [← sum_mul,geom_mass]
  exact mul_le_of_le_one_left (by positivity)
    (sub_le_self _ (div_nonneg zero_le_one (pow_nonneg q.pposR.le _)))

omit [Fintype ι] in
lemma mean_bound (q : Axis ι) :
    (∑ j ∈ q.levels, q.law 1 j * ((j:ℝ)+1)) ≤ 1+q.c/((q.p:ℝ)-1) := by
  rw [by_parts q (fun j => (j:ℝ)+1)]
  have h (j : ℕ) : q.c/(q.p:ℝ)^(j+1) * ((↑(j+1:ℕ)+1:ℝ)-(j+1)) =
      adj q j - adj q (j+1) := by rw [adj_diff]; push_cast; ring
  simp only [h,Nat.cast_zero,zero_add]
  rw [sum_range_sub']
  have he : adj q 0 = q.c/((q.p:ℝ)-1) := by simp [adj]
  rw [he]
  linarith [adj_nn q q.H]

structure Bound where
  slope : ℝ
  intercept : ℝ
  adjust : ℝ

def Bound.eval (B : Bound) (m : ℕ) : ℝ :=
  B.slope * m + B.intercept + if m = 1 then B.adjust else 0

def next (p c : ℝ) (B : Bound) : Bound :=
  ⟨B.slope*(1+c/(p-1)),B.intercept,(1-c/p)*B.adjust⟩

omit [Fintype ι] in
lemma future (q : Axis ι) (hH : 1 ≤ q.H) (B : Bound)
    (hb : 0 ≤ B.slope) {m : ℕ} (hm : 0 < m) :
    (∑ j ∈ q.levels, q.law 1 j * B.eval (m*(j+1))) ≤ (next q.p q.c B).eval m := by
  have point (j : ℕ) :
      q.law 1 j * B.eval (m*(j+1)) =
        (B.slope*m)*(q.law 1 j * ((j:ℝ)+1)) + q.law 1 j * B.intercept +
          if j = 0 then q.law 1 j * (if m = 1 then B.adjust else 0) else 0 := by
    by_cases h : j = 0
    · subst j; by_cases hc : m = 1 <;> simp [Bound.eval,hc] <;> ring
    · have hn : m*(j+1) ≠ 1 := by
        have := Nat.le_mul_of_pos_left (j+1) hm
        omega
      simp [Bound.eval,h,hn]
      ring
  have hz : 0 ∈ q.levels := mem_range.mpr (Nat.succ_pos _)
  have he : q.law 1 0 = 1 - q.c/q.p := by simp [Axis.law,Axis.tail,hH]
  simp only [point,sum_add_distrib,← mul_sum,← sum_mul,q.law_mass,sum_ite_eq',if_pos hz,he]
  have h := mul_le_mul_of_nonneg_left (mean_bound q)
    (mul_nonneg hb (Nat.cast_nonneg m))
  unfold next Bound.eval
  dsimp only
  split_ifs <;> linarith
end
end OddCoverTriple
