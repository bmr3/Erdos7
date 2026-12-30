import Bridge14
/-! Quantitative lifting for two different windows. The upper window
needs to be larger only on the first two axes. -/
namespace OddCoverMargin
open OddCoverLive OddCoverMixed OddCoverTriple OddCoverAnalytic OddCoverBridge Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
variable {n m : ℕ}
theorem folded_loss (H : Height) (d t : Table n) (f : Fin m → Fin n)
    (hf : Function.Injective f) (hr : ∀ i, small H d i ↔ i ∈ Set.range f)
    (z : Point) (c : Choice) :
    margin (d ∘ f) (residue d t ∘ f) (foldPoint H z) c ≤ best d t z + loss H d t z := by
  have nn := loss_nn H d t z
  have hn := OddCoverQuantitative.best_nn d t z
  have less : loss H d t z ≤ best d t z + loss H d t z := le_add_of_nonneg_left hn
  unfold margin
  split
  next hs =>
    by_cases h : free d t z.1 z.2
    · apply le_trans (min_le_right _ _)
      refine max_le (add_nonneg hn nn) ?_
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
      have hl : 1-localPrice d t c.1 c.2.1.val c.2.2.val z ≤ best d t z := by
        refine le_trans ?_ (le_sup' (margin d t z) (mem_univ c))
        rw [margin,if_pos h]
        exact le_min (sub_le_self _ (OddCoverQuantitative.price_nn d t z c.1 hx hy))
          (le_max_right _ _)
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
      unfold localPrice at hl ⊢
      change explicit7 d (weights d t z.1 z.2) (knob c.1) (knob_le c.1)
        c.2.1.val c.2.2.val ≤ _ at ht
      linarith only [hl,ht,hex]
    · exact (min_le_left _ _).trans ((lost_free z hr hs h).trans less)
  · exact add_nonneg hn nn

theorem enlarge {H G : Height} (ha : H 0 ≤ G 0) (hb : H 1 ≤ G 1)
    {δ ε : ℝ} (h : ε + tailCost H ≤ δ) (hsml : FullTest H δ) : FullTest G ε := by
  intro P
  let d := depths G
  let t := anchors G P
  have hi : Function.Injective d := inj_depths G
  have hn : ∀ i, d i ≠ 0 := nonzero G
  obtain ⟨m,f,hf,hr⟩ := restrict_labels H d
  have test := full_iff.mp hsml
  have hs : ∀ j, small H (d ∘ f) j := fun j => (hr (f j)).mpr ⟨j,rfl⟩
  have hr' : residue (d ∘ f) (residue d t ∘ f) = residue d t ∘ f := by
    funext i j
    simp only [residue,Function.comp_apply]
    split_ifs <;> simp
  obtain ⟨C,hC⟩ := test _ (bounded_count _ _ (hi.comp hf) hs) _ _ (hi.comp hf)
    (fun i => hn (f i)) hs hr'

  let F := fun z => margin (d ∘ f) (residue d t ∘ f) z (C z)
  have hc := sum_le_sum (s:=box (G 0) (G 1)) fun z _ =>
    folded_loss H d t f hf hr z (C (foldPoint H z))
  rw [sum_add_distrib] at hc
  have he : (∑ z ∈ box (G 0) (G 1), F (foldPoint H z)) ≤
      OddCoverMargin.score G P + size (G 0) (G 1) * tailCost H :=
    hc.trans (add_le_add le_rfl (loss_total H d t hi _ _
      (fun i => bounded G i 0) (fun i => bounded G i 1)))
  have hlow : size (G 0) (G 1) * (ε + tailCost H) <
      ∑ z ∈ box (G 0) (G 1), F (foldPoint H z) := by
    obtain ⟨a,ea⟩ := Nat.exists_eq_add_of_le ha
    obtain ⟨b,eb⟩ := Nat.exists_eq_add_of_le hb
    rw [ea,eb,fold_sum,show size (H 0+a) (H 1+b) = size a b * size (H 0) (H 1) by
      unfold size;rw [pow_add,pow_add];ring, mul_assoc]
    exact mul_lt_mul_of_pos_left
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_left h (by unfold size; positivity)) hC)
      (by unfold size; positivity)
  rw [mul_add] at hlow
  exact lt_of_add_lt_add_right (hlow.trans_le he)

end
end OddCoverMargin
#print axioms OddCoverMargin.folded_loss
#print axioms OddCoverMargin.enlarge
