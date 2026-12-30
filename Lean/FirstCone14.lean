import Cone14

/-!
# Valuation at the prime 7 inside one cell

For a fixed exponent, both the completion floor and the threshold are
scalars. The resulting loss is an increasing convex function of the
anchor count on a fixed subset of labels. Hence it uses the same
nested weights and layer law as the later valuations.
-/
namespace OddCoverShape
open Finset OddCoverLive OddCoverMixed
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 6000
variable {n a b : ℕ} {F : Frame} {d t : Table n}

private lemma convex_cut (r c : ℝ) :
    ConvexOn ℝ Set.univ (fun u : ℝ => max (max u r - c) 0) := by
  have hid : ConvexOn ℝ Set.univ (fun x : ℝ => x) := convexOn_id convex_univ
  have hl : ConvexOn ℝ Set.univ (fun u : ℝ => max u r) :=
    hid.sup (convexOn_const r convex_univ)
  simpa only [sub_eq_add_neg] using (hl.add_const (-c)).sup (convexOn_const 0 convex_univ)

private lemma mono_cut (r c : ℝ) :
    Monotone (fun u : ℝ => max (max u r - c) 0) :=
  fun _ _ h => max_le_max (sub_le_sub (max_le_max h le_rfl) le_rfl) le_rfl

theorem first_dom (R : Region F d t a b) (ha : 1 ≤ a) (s : ℕ)
    {z : Grid} (hz : z ∈ F.active)
    (hd : ∀ i, d i 0 ≤ a+3) (he : ∀ i, d i 1 ≤ b+2)
    (e : ℕ) (x y c : ℝ) :
    Dom R s z
      (fun p => max (completed7 d (weights d t p.1 p.2) x y e - c) 0)
      (fun u v => max (completed7 d (nestedWeights d t F z u v) x y e - c) 0) := by
  have h := anchor_dom R ha s hz hd he
    ((ends7 d).filter fun i => d i 2 = e+1)
    (convex_cut (1 + mark7 x y e) c) (mono_cut _ _)
  simpa only [completed7,count7,sum_filter] using h

end
end OddCoverShape
#print axioms OddCoverShape.first_dom
