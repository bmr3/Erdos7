import Margin13

/-!
# From one finite strict margin to arbitrary heights

The hypothesis FiniteTest refers only to bounded exponent vectors,
residues and a table of 75 choices at each point in a finite rectangle.
This file proves the reduction, not the finite hypothesis.
-/
namespace OddCoverMargin
open OddCoverLive OddCoverMixed OddCoverTriple OddCoverAnalytic OddCoverBridge Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
variable {n m : ℕ}

lemma patch_weight (d : Table n) (i : Fin n) :
    weight (seven d::rest d) i / (3^d i 0 * 5^d i 1) =
    ∏ j, factor j (d i j) := by
  have ht (j : Fin 9) :
      (axis d 0 cfg j).eraseTarget.tail 1 ((axis d 0 cfg j).eraseTarget.d i) =
      factor j (d i j) := by
    rw [Axis.tail, if_pos ((axis d 0 cfg j).eraseTarget.hd i)]
    rfl
  have h0 : factor 0 (d i 0) = 1 / 3^d i 0 := by
    unfold factor
    split
    · next h => simp [h]
    · change 1 / (↑(3:ℕ):ℝ)^d i 0 = _
      norm_num
  have h1 : factor 1 (d i 1) = 1 / 5^d i 1 := by
    unfold factor
    split
    · next h => simp [h]
    · change 1 / (↑(5:ℕ):ℝ)^d i 1 = _
      norm_num
  have nine (f : Fin 9 → ℝ) : ∏ j, f j =
      f 0*(f 1*(f 2*(f 3*(f 4*(f 5*(f 6*(f 7*(f 8*1)))))))) := by
    simp only [Fin.prod_univ_succ,Fin.prod_univ_zero]
    rfl
  rw [nine]
  simp only [OddCoverTriple.seven,rest,later7,after11,List.map_cons,List.map_nil,weight,ht,h0,h1]
  ring

theorem loss_total (H : Height) (d t : Table n) (hi : Function.Injective d) (a b : ℕ)
    (ha : ∀ i, d i 0 ≤ a) (hb : ∀ i, d i 1 ≤ b) :
    (∑ z ∈ box a b, loss H d t z) ≤ size a b * tailCost H := by
  have h := integrated_loss H d t a b ha hb
  simp only [patch_weight] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by unfold size; positivity))
  have ee : omitted H d = univ.filter (fun i => ¬ ∀ j, d i j ≤ H j) := by
    ext i; simp only [omitted,mem_filter,small]
  rw [ee]
  exact discarded_le d hi H

theorem transfer_margin (H : Height) (d t : Table n) (f : Fin m → Fin n)
    (hf : Function.Injective f) (hr : ∀ i, small H d i ↔ i ∈ Set.range f)
    (hc : ¬ Cheap d t) (z : Point) (c : Choice) :
    margin (d ∘ f) (residue d t ∘ f) (foldPoint H z) c ≤ loss H d t z := by
  have nn := loss_nn H d t z
  unfold margin
  split
  next hs =>
    by_cases h : free d t z.1 z.2
    · apply le_trans (min_le_right _ _)
      refine max_le nn ?_
      let w := weights d t z.1 z.2
      let v := fun i => if small H d i then w i else 0
      let u := fun i => if small H d i then 0 else w i
      have he : w = v+u := by
        funext i
        simp only [Pi.add_apply,v,u]
        split <;> simp
      have hu : ∀ i, 0 ≤ u i := by
        intro i
        unfold u
        split
        · exact le_rfl
        · exact weights_nn _ _ _ _ _
      have hv : ∀ i, i ∉ Set.range f → v i = 0 := by
        intro i hh
        simp [v,hr i,hh]
      have shrunk : v ∘ f = weights (d ∘ f) (residue d t ∘ f) (foldPoint H z).1 (foldPoint H z).2 := by
        funext j
        have hj := (hr (f j)).mpr ⟨j,rfl⟩
        change v (f j) = if Anchor d (residue d t) (foldPoint H z).1 (foldPoint H z).2 (f j) then 1 else 0
        simp [v,hj,w,weights,anchor_fold hj z]
      have hx : (c.2.1.val:ℝ) ≤ 4 := by exact_mod_cast (by omega : c.2.1.val ≤ 4)
      have hy : (c.2.2.val:ℝ) ≤ 4 := by exact_mod_cast (by omega : c.2.2.val ≤ 4)
      have ht := transfer d v u hu c.1 hx hy
      rw [← he,explicit7_restrict d v f hf hv,shrunk] at ht
      have hl : 1 ≤ localPrice d t c.1 c.2.1.val c.2.2.val z :=
        le_of_not_gt (fun e => hc ⟨z,h,c.1,_,_,hx,hy,e⟩)
      have hex : extra (seven d::rest d) u ≤ loss H d t z := by
        rw [extra,loss,omitted,sum_filter]
        apply sum_le_sum
        intro i _
        by_cases hi : small H d i
        · simp [u,hi]
        · simp only [u,hi,not_false_eq_true,if_true,if_false]
          split
          · exact le_rfl
          · exact mul_nonneg (weight_nn _ _) (weights_nn _ _ _ _ _)
      rw [sub_le_iff_le_add,add_comm]
      exact (hl.trans ht).trans (add_le_add le_rfl hex)
    · exact (min_le_left _ _).trans (lost_free z hr hs h)
  · exact nn

def testAt (H : Height) (d t : Table n) (ε : ℝ) : Prop :=
  ∃ C : Point → Choice,
    size (H 0) (H 1) * ε < ∑ z ∈ box (H 0) (H 1), margin d t z (C z)

theorem lift_test {H : Height} {d t : Table n} (hi : Function.Injective d)
    (f : Fin m → Fin n) (hf : Function.Injective f)
    (hr : ∀ i, small H d i ↔ i ∈ Set.range f)
    (ht : testAt H (d ∘ f) (residue d t ∘ f) (tailCost H)) : Cheap d t := by
  obtain ⟨C,hC⟩ := ht
  let F := fun z => margin (d ∘ f) (residue d t ∘ f) z (C z)
  let a := univ.sup fun i => d i 0
  let b := univ.sup fun i => d i 1
  have ha : ∀ i, d i 0 ≤ H 0 + a := fun i =>
    (le_sup (f := fun k => d k 0) (mem_univ i)).trans (Nat.le_add_left _ _)
  have hb : ∀ i, d i 1 ≤ H 1 + b := fun i =>
    (le_sup (f := fun k => d k 1) (mem_univ i)).trans (Nat.le_add_left _ _)
  by_contra hc
  have upper := loss_total H d t hi _ _ ha hb
  have he : (∑ z ∈ box (H 0+a) (H 1+b), F (foldPoint H z)) ≤
      size (H 0+a) (H 1+b) * tailCost H :=
    (sum_le_sum (fun z _ => transfer_margin H d t f hf hr hc z (C (foldPoint H z)))).trans upper
  rw [fold_sum,show size (H 0+a) (H 1+b) = size a b * size (H 0) (H 1) by
    unfold size;rw [pow_add,pow_add];ring, mul_assoc] at he
  exact (not_le_of_gt (mul_lt_mul_of_pos_left hC (by unfold size; positivity : 0 < size a b))) he

def FiniteTest (H : Height) (ε : ℝ) : Prop :=
  ∀ (n : ℕ), n ≤ Fintype.card ((j : Fin 9) → Fin (H j + 1)) →
    ∀ d t : Table n, Function.Injective d → (∀ i, d i ≠ 0) → (∀ i, small H d i) →
      residue d t = t → testAt H d t ε

lemma bounded_count (H : Height) (d : Table n) (hi : Function.Injective d) (hs : ∀ i, small H d i) :
    n ≤ Fintype.card ((j : Fin 9) → Fin (H j + 1)) := by
  let v : Fin n → ((j : Fin 9) → Fin (H j+1)) := fun i j => ⟨d i j,Nat.lt_succ_of_le (hs i j)⟩
  have hv : Function.Injective v := by
    intro i k e
    exact hi (funext fun j => congrArg Fin.val (congrFun e j))
  simpa using Fintype.card_le_of_injective v hv

theorem to_low {H : Height} {ε : ℝ} (hb : tailCost H ≤ ε)
    (test : FiniteTest H ε) : LowPointPrinciple := by
  intro n d t hi hn
  let S := univ.filter (small H d)
  let e := Fintype.equivFin S
  let f : Fin (Fintype.card S) → Fin n := fun i => (e.symm i).val
  have hf : Function.Injective f := Subtype.val_injective.comp e.symm.injective
  have hr : ∀ i, small H d i ↔ i ∈ Set.range f := by
    intro i
    constructor
    · intro h
      let u : S := ⟨i,mem_filter.mpr ⟨mem_univ i,h⟩⟩
      exact ⟨e u,by simp [f,u]⟩
    · rintro ⟨j,rfl⟩
      exact (mem_filter.mp (e.symm j).property).2
  have hs : ∀ j, small H (d ∘ f) j := fun j => (hr (f j)).mpr ⟨j,rfl⟩
  have hr' : residue (d ∘ f) (residue d t ∘ f) = residue d t ∘ f := by
    funext i j
    simp only [residue,Function.comp_apply]
    split_ifs <;> simp
  obtain ⟨C,hC⟩ := test _ (bounded_count _ _ (hi.comp hf) hs) _ _ (hi.comp hf)
    (fun i => hn (f i)) hs hr'
  exact lift_test hi f hf hr ⟨C,lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left hb (by unfold size; positivity)) hC⟩

theorem covers_of_finite {H : Height} {ε : ℝ} (hb : tailCost H ≤ ε)
    (test : FiniteTest H ε) : CoversLayouts OddCoverAudit.rows :=
  OddCoverCheckpoint.exact_layouts.mpr (to_low hb test)

theorem rank_ten_of_finite {H : Height} {ε : ℝ} (hb : tailCost H ≤ ε)
    (test : FiniteTest H ε) {L : ℕ} {a : Fin L → ℤ} {m : Fin L → ℕ} (c : Cover a m) :
    10 ≤ (univ.lcm m).primeFactors.card :=
  OddCoverAudit.rank_ten_of_realization (covers_of_finite hb test) c

end
end OddCoverMargin
#print axioms OddCoverMargin.patch_weight
#print axioms OddCoverMargin.transfer_margin
#print axioms OddCoverMargin.lift_test
#print axioms OddCoverMargin.covers_of_finite
#print axioms OddCoverMargin.rank_ten_of_finite
