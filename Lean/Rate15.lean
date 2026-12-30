import Direct14

/-! Increasing differences of the full unrounded marginal price, without
expanding the cofactor recursion into a numerical table. -/
namespace OddCoverShape
open Finset OddCoverLive OddCoverMixed OddCoverAnalytic OddCoverSplit OddCoverHinge
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6800
variable {n : ℕ}

def Inc (f : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ (x y d : Fin n → ℝ), x ≤ y → 0 ≤ d →
  (∀ i, x i = 0 ∨ x i = 1) → (∀ i, y i = 0 ∨ y i = 1) →
  (∀ i, (x+d) i = 0 ∨ (x+d) i = 1) → (∀ i, (y+d) i = 0 ∨ (y+d) i = 1) →
  f (x+d) - f x ≤ f (y+d) - f y

variable {f g : (Fin n → ℝ) → ℝ}

lemma Inc.zero : Inc (n:=n) (fun _ => 0) := fun _ _ _ _ _ _ _ _ _ => le_rfl

lemma Inc.add (hf : Inc f) (hg : Inc g) : Inc (fun w => f w + g w) := by
  intro x y d h hd hx hy hxd hyd
  linarith only [hf x y d h hd hx hy hxd hyd,hg x y d h hd hx hy hxd hyd]

lemma Inc.mul {c : ℝ} (hc : 0 ≤ c) (hf : Inc f) : Inc (fun w => c * f w) := by
  intro x y d h hd hx hy hxd hyd
  simp only [← mul_sub]
  exact mul_le_mul_of_nonneg_left (hf x y d h hd hx hy hxd hyd) hc

lemma Inc.div {c : ℝ} (hc : 0 ≤ c) (hf : Inc f) : Inc (fun w => f w / c) := by
  simpa only [div_eq_inv_mul] using Inc.mul (inv_nonneg.mpr hc) hf

lemma Inc.sum {α : Type*} (S : Finset α) {u : α → (Fin n → ℝ) → ℝ} (h : ∀ i ∈ S, Inc (u i)) :
    Inc (fun w => ∑ i ∈ S, u i w) := by
  intro x y d hxy hd hx hy hxd hyd
  simp only [← sum_sub_distrib]
  exact sum_le_sum fun i hi => h i hi _ _ _ hxy hd hx hy hxd hyd

lemma Inc.convex (T : Finset (Fin n)) {g : ℝ → ℝ} (hg : ConvexOn ℝ Set.univ g)
    (he : ∀ w, (∀ i, w i = 0 ∨ w i = 1) → f w = g (∑ i ∈ T, w i)) : Inc f := by
  intro x y d h hd hx hy hxd hyd
  rw [he x hx, he y hy, he _ hxd, he _ hyd]
  simp only [Pi.add_apply,sum_add_distrib]
  exact OddCoverNested.inc_mono hg (sum_le_sum fun i _ => h i) (sum_nonneg fun i _ => hd i)

lemma slot_inc (q : Axis (Fin n)) (L : Finset (Fin n)) (slot : Fin n → ℕ)
    (M : Finset (Fin n)) (r j c : ℕ) :
    Inc (fun w => hinge c (padded q L slot (mask M w) r j)) :=
  Inc.convex (slotSet q L slot M r j) (slotHinge_convex c)
    (fun _ hw => slot_hinge_eq q L slot M r j c hw)

lemma first_inc (d : Table n) (e : ℕ) (x y c : ℝ) :
    Inc (fun w => max (completed7 d w x y e - c) 0) := by
  have hid : ConvexOn ℝ Set.univ (fun t : ℝ => t) := convexOn_id convex_univ
  have hl : ConvexOn ℝ Set.univ (fun t : ℝ => max t (1 + mark7 x y e)) :=
    hid.sup (convexOn_const _ convex_univ)
  have hf : ConvexOn ℝ Set.univ (fun t : ℝ => max (max t (1 + mark7 x y e) - c) 0) := by
    simpa only [sub_eq_add_neg] using (hl.add_const (-c)).sup (convexOn_const 0 convex_univ)
  apply Inc.convex ((ends7 d).filter fun i => d i 2 = e+1) hf
  intro w _
  simp only [completed7,count7,sum_filter]

lemma entry_inc (q : Axis (Fin n)) (L : Finset (Fin n)) (slot : Fin n → ℕ)
    (M : Finset (Fin n)) (r k m : ℕ) (hm : 0 < m) :
    Inc (fun w => variableEntry k m (padded q L slot (mask M w) r)) := by
  have h := slot_inc q L slot M r
  by_cases hkm : m < k
  · simp only [variableEntry,if_pos hkm,blended12]
    refine (h 0 _).add (Inc.sum _ (fun j _ => ?_))
    have hf := frac12_bounds k hm
    exact (Inc.mul (sub_nonneg.mpr hf.2) (h j _)).add (Inc.mul hf.1 (h j _))
  · simp only [variableEntry,if_neg hkm]
    exact Inc.sum _ fun j _ => h j 1

lemma marginal_inc (S : Finset (Fin n)) (qs : List (Axis (Fin n)))
    (hc : ∀ q ∈ qs, Correct q (threshold q.p))
    (slot : Fin n → ℕ) (M : Finset (Fin n)) (m : ℕ) (hm : 0 < m) :
    Inc (fun w => marginal S qs m slot (mask M w)) := by
  induction qs generalizing slot M m with
  | nil => exact Inc.zero
  | cons q qs ih =>
    simp only [marginal,variableStage,accept_mask]
    refine Inc.add (Inc.div (hc q (List.mem_cons_self ..)).2.1.le ?_) ?_
    · refine Inc.sum _ fun r _ => Inc.mul (geom_nonneg q r) ?_
      exact entry_inc q _ slot M r _ m hm
    · refine Inc.sum _ fun j hj => Inc.mul (q.law_nonneg q.total j hj) ?_
      exact ih (fun r hr => hc r (List.mem_cons_of_mem _ hr)) _ _ _ (Nat.mul_pos hm (Nat.succ_pos _))

lemma price_inc (d : Table n) {k x y : ℝ} (hk : k ≤ 3) (hx : x ≤ 4) (hy : y ≤ 4) :
    Inc (fun w => marginal7 d w k hk x y) := by
  let C := plan7 k hk 0
  let q := (axis d 0 C 2).eraseTarget
  have hc : ∀ q ∈ later7 d C, Correct q (threshold q.p) := correct_later7 d 0 hk 0 0
  simp only [fixed_eq,fixedPrice,mask_all]
  refine Inc.add (Inc.div (by linarith : 0 ≤ 6-k) ?_) ?_
  · refine Inc.sum _ fun e _ => Inc.mul (by unfold geom7; positivity) ?_
    exact first_inc d e x y k
  · refine Inc.sum _ fun j hj => Inc.mul (mul_nonneg ?_ (q.law_nonneg q.total j hj)) ?_
    · split
      · exact (gamma7_bounds hk hx hy).1
      · exact zero_le_one
    · exact marginal_inc univ _ hc _ _ _ (Nat.succ_pos _)

theorem Rule.rate_inc (W : Rule) (z : Grid) (d : Table n) : Inc (W.rate z d) := by
  unfold Rule.rate
  refine Inc.sum _ fun i _ => Inc.mul (W.nn z i) (Inc.div (sub_nonneg.mpr (universal_small i).le) ?_)
  exact price_inc d (knob_le i)
    (by exact_mod_cast (show (W.x z).val ≤ 4 by omega))
    (by exact_mod_cast (show (W.y z).val ≤ 4 by omega))

end
end OddCoverShape
#print axioms OddCoverShape.Rule.rate_inc
