import Marginals17

/-! A reflected upper bound for any second hinge with possibly different
coefficients in the active cells. The price factor stays inside every
ceiling. Only the raw, unconditioned vertices enter this test. -/
namespace OddCoverAxes
open Finset OddCoverShape OddCoverLive OddCoverGroups OddCoverCoarse OddCoverInteger
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000
variable {F : Frame}

lemma total_le (s : List Grid) (f : Weight) : ∑ z ∈ s.toFinset, f z ≤ total s f := by
  induction s with
  | nil => simp [total]
  | cons x l ih =>
    rw [List.toFinset_cons]
    change _ ≤ f x + total l f
    by_cases hx : x ∈ l.toFinset
    · rw [insert_eq_of_mem hx]
      exact ih.trans (Nat.le_add_left _ _)
    · rw [sum_insert hx]
      exact Nat.add_le_add_left ih _

lemma marg_bounds (l : List Grid) (h : F.active ⊆ l.toFinset) (w : Weight) :
    Bounds F w (marg F.b l w) := by
  have hh (f : Weight) : ∑ z ∈ F.active, f z ≤ total l f :=
    (sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Nat.zero_le _)).trans (total_le l f)
  refine ⟨fun i => (hh _).trans ?_,fun i => (hh _).trans ?_,
    fun i => (hh _).trans ?_,fun z hz => ?_⟩
  · exact line_le.mp (le_refl (marg F.b l w).row) i
  · exact line_le.mp (le_refl (marg F.b l w).col) i
  · exact line_le.mp (le_refl (marg F.b l w).block) i
  · exact tableMax_le.mp (le_refl (marg F.b l w).cell) z (List.mem_toFinset.mp (h hz))

lemma row_eq (F : Frame) (p : Cube) (z : Grid) :
    x6 (leadingSite F p) 0 z p.1 = rowUnit p z := by
  simp only [x6,leadingSite,rowUnit,lt_self_iff_false,false_and,if_false]
  split <;> decide

lemma col_eq (F : Frame) (p : Cube) (z : Grid) :
    y20 (leadingSite F p) 0 z p.2 = colUnit F.b p z := by
  simp only [y20,leadingSite,colUnit,Frame.block,not_lt_of_ge (show 0 ≤ 1 by decide),false_and,if_false]
  split_ifs <;> decide

lemma topX_eq (p : Cube) (z : Grid) (u : ℕ) : numX (rowUnit p z) u = topX (rowUnit p z) u := by
  rcases u with _|_|u
  · rfl
  · unfold rowUnit; split <;> decide
  · rfl

lemma topY_eq (y v : ℕ) : numY y v = topY y v := by cases v <;> rfl

lemma integerDen_eq (u v : ℕ) : coarseDen u v = integerDen u v := by
  rcases u with _|_|u <;> cases v <;> rfl

lemma weightAt_eq (F : Frame) (p : Cube) (w : Weight) (u v : ℕ) :
    weighted (leadingSite F p) 0 (vertexCode p) (hingeTwo w) u v =
      hingeTwo (weightAt F.b w u v p) := by
  funext z n
  simp only [weighted,Equiv.symm_apply_apply,scale,hingeTwo,weightAt,row_eq,col_eq,topX_eq,topY_eq,
    Nat.mul_assoc]

lemma limitLayer_independent (b : Fin 2) (l : List Grid) (w : Weight) :
    Independent 1 (limitLayer b l w) := by
  intro u v p q hx hy
  have he : weightAt b w u v p = weightAt b w u v q := by
    funext z
    have he1 : topX (rowUnit p z) u = topX (rowUnit q z) u := by
      rcases u with _|_|u
      · simp only [rowUnit,hx (by decide)]
      · unfold rowUnit; split_ifs <;> decide
      · rfl
    have he2 : topY (colUnit b p z) v = topY (colUnit b q z) v := by
      cases v with
      | zero => simp only [colUnit,hy rfl]
      | succ v => rfl
    rw [weightAt,weightAt,he1,he2]
  rw [limitLayer,limitLayer,he]

def limitPeak (b : Fin 2) (l : List Grid) (w : Weight) :=
  (cut 1 11 8 (limitLayer b l w)).eval

theorem rawPeak_le (l : List Grid) (h : F.active ⊆ l.toFinset)
    (w : Weight) (p : Cube) :
    rawPeak F 12 9 (hingeTwo w) p ≤ limitPeak F.b l w p := by
  rw [limitPeak,(limitLayer_independent _ _ _).eval,uncached,rawPeak]
  refine Finset.sup_le fun j _ => sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
  rw [OddCoverInteger.first,weightAt_eq,limitLayer,up,rounded,integerDen_eq]
  exact Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right
    ((marg_bounds l h _).coarse u v j) _) _)

end
end OddCoverAxes
#print axioms OddCoverAxes.rawPeak_le
