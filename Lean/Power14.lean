import Load14

/-! Pointwise use of the spatial marks for count7 and completed7.
Only labels beyond the six leading pairs remain in the residual term. -/
namespace OddCoverShape
open Finset OddCoverLive OddCoverMixed
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
variable {n : ℕ} {F : Frame} {d t : Table n} {w : Tail7}

def powerTail (e : ℕ) : Tail7 := ![e+1,0,0,0,0,0,0]

def hits (d t : Table n) (w : Tail7) (p : Point) :=
  univ.filter fun k => tail7 d k = w ∧ Anchor d t p.1 p.2 k

def residualHits (d t : Table n) (w : Tail7) (p : Point) :=
  (hits d t w p).filter fun k => 2 < d k 0 ∨ 1 < d k 1

lemma power_iff (d : Table n) (k : Fin n) (e : ℕ) :
    tail7 d k = powerTail e ↔ k ∈ ends7 d ∧ d k 2 = e+1 := by
  simp only [ends7,mem_filter,mem_univ,true_and]
  constructor
  · intro h
    have h0 : d k 2 = e+1 := congrFun h 0
    exact ⟨⟨by omega,congrFun h 1,congrFun h 2,congrFun h 3,congrFun h 4,
      congrFun h 5,congrFun h 6⟩,h0⟩
  · rintro ⟨⟨_,a,b,c,g,h,i⟩,f⟩
    funext j
    fin_cases j
    · exact f
    · exact a
    · exact b
    · exact c
    · exact g
    · exact h
    · exact i

lemma count7_eq (d t : Table n) (p : Point) (e : ℕ) :
    count7 d (weights d t p.1 p.2) e = ((hits d t (powerTail e) p).card:ℝ) := by
  have he : hits d t (powerTail e) p =
      (ends7 d).filter (fun k => d k 2 = e+1 ∧ Anchor d t p.1 p.2 k) := by
    ext k
    simp only [hits,mem_filter,mem_univ,true_and,power_iff,and_assoc]
  rw [he,count7,← sum_boole]
  apply sum_congr rfl
  intro k _
  simp only [weights,ite_and]

theorem CofactorMarks.all_hits (A : CofactorMarks F d t w) (hi : Function.Injective d)
    {z : Grid} (hz : z ∈ F.active) {p : Point} (hu : p.1 % 9 = F.row z.1)
    (hv : p.2 % 5 = F.col z.2) :
    (hits d t w p).card ≤
      1 + A.quad.score F z + (if A.atDepth 2 1 = z then 1 else 0) +
        (residualHits d t w p).card := by
  have hs : hits d t w p ⊆ leadingHits d t w p ∪ residualHits d t w p := by
    intro k hk
    by_cases h : d k 0 ≤ 2 ∧ d k 1 ≤ 1
    · obtain ⟨ht,ha⟩ := (mem_filter.mp hk).2
      exact mem_union.mpr (.inl (mem_filter.mpr ⟨mem_univ _,ht,ha,h⟩))
    · exact mem_union.mpr (.inr (mem_filter.mpr ⟨hk,by omega⟩))
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (A.load_bound hi hz hu hv) _))

theorem CofactorMarks.completed_bound {e : ℕ} (A : CofactorMarks F d t (powerTail e))
    (hi : Function.Injective d) {z : Grid} (hz : z ∈ F.active) {p : Point}
    (hu : p.1 % 9 = F.row z.1) (hv : p.2 % 5 = F.col z.2)
    {x y : ℝ} (hm : mark7 x y e ≤ (A.quad.score F z : ℝ)) :
    completed7 d (weights d t p.1 p.2) x y e ≤
      1 + (A.quad.score F z : ℝ) + (if A.atDepth 2 1 = z then 1 else 0) +
        (residualHits d t (powerTail e) p).card := by
  rw [completed7,count7_eq]
  refine max_le ?_ ?_
  · exact_mod_cast A.all_hits hi hz hu hv
  · exact (add_le_add le_rfl hm).trans ((le_add_of_nonneg_right
      (by split <;> norm_num)).trans (le_add_of_nonneg_right (by positivity)))

def discount (F : Frame) (i : Fin 280) (z : Grid) : Fin 5 :=
  ⟨(quadCode.symm i).score F z,Nat.lt_succ_of_le (Quad.score_le _ _ _)⟩

/-- A single choice of the codes of 7 and 49, hence of two discrete
discounts per cell, suffices for the completed costs at all exponents. -/
theorem power_marks (F : Frame) (d t : Table n) (hi : Function.Injective d) :
    ∃ A : ∀ e, CofactorMarks F d t (powerTail e),
      ∀ (z : Grid), z ∈ F.active → ∀ (p : Point),
      p.1 % 9 = F.row z.1 → p.2 % 5 = F.col z.2 → ∀ e : ℕ,
      completed7 d (weights d t p.1 p.2)
        (discount F (A 0).code z).val (discount F (A 1).code z).val e ≤
      1 + ((A e).quad.score F z : ℝ) + (if (A e).atDepth 2 1 = z then 1 else 0) +
        (residualHits d t (powerTail e) p).card := by
  let A := fun e => Classical.choice (cofactor_marks F d t hi (powerTail e))
  refine ⟨A,?_⟩
  intro z hz p hu hv e
  apply (A e).completed_bound hi hz hu hv
  simp only [discount,CofactorMarks.code,Equiv.symm_apply_apply,mark7]
  by_cases h : e = 0
  · subst e; simp
  by_cases h' : e = 1
  · subst e; simp
  simp [h,h']

end
end OddCoverShape
#print axioms OddCoverShape.CofactorMarks.completed_bound
#print axioms OddCoverShape.power_marks
