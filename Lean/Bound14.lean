import Cell14

/-! Apply the two-dimensional inequality to an entire cofactor. The charge
at 7 uses the marks selected for 7 and 49. The other cofactors may use any
monotone convex price of their incidence count. -/
namespace OddCoverShape
open Finset OddCoverLive OddCoverMixed
open scoped Classical
noncomputable section
set_option maxHeartbeats 380000
set_option maxRecDepth 7000
variable {n a b : ℕ} {F : Frame} {d t : Table n} {w : Tail7}

def CofactorMarks.remainders (A : CofactorMarks F d t w) (z : Grid) :=
  univ.filter fun k => tail7 d k = w ∧ (2 < d k 0 ∨ 1 < d k 1) ∧
    Agrees F (d k 0) (d k 1) (A.atDepth (d k 0) (d k 1)) z

theorem CofactorMarks.residual_eq (A : CofactorMarks F d t w) {z : Grid} (hz : z ∈ F.active)
    {p : Point} (hu : p.1 % 9 = F.row z.1) (hv : p.2 % 5 = F.col z.2) :
    ((residualHits d t w p).card : ℝ) =
      loadAt (A.remainders z) (fun _ => 1) (Anchor d t p.1 p.2) := by
  have he : residualHits d t w p = (A.remainders z).filter (Anchor d t p.1 p.2) := by
    ext k
    simp only [residualHits,hits,CofactorMarks.remainders,mem_filter,mem_univ,true_and]
    exact ⟨fun ⟨⟨h,hk⟩,hb⟩ => ⟨⟨h,hb,A.agrees _ _ z hz ⟨k,_,_,h,rfl,rfl,hu,hv,hk⟩⟩,hk⟩,
      fun ⟨⟨h,hb,_⟩,hk⟩ => ⟨⟨h,hk⟩,hb⟩⟩
  rw [he,loadAt,← sum_boole]

def CofactorMarks.fixed (A : CofactorMarks F d t w) (z : Grid) : ℝ :=
  1 + (A.quad.score F z:ℝ) + if A.atDepth 2 1 = z then 1 else 0

def CofactorMarks.envelope (A : CofactorMarks F d t w) (z : Grid) (u v : ℕ) : ℝ :=
  A.fixed z + layerLoad d (A.remainders z) (fun _ => 1) u v

lemma Region.cost_mono (R : Region F d t a b) (s : ℕ) (z : Grid) {f g : Point → ℝ}
    (h : ∀ p : Point, p.1 % 9 = F.row z.1 → p.2 % 5 = F.col z.2 → f p ≤ g p) :
    R.cellCost s z f ≤ R.cellCost s z g := by
  unfold Region.cellCost
  refine sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_ (R.weight_bounds _ _).1
  exact h p (mem_filter.mp (mem_product.mp hp).1).2.1 (mem_filter.mp (mem_product.mp hp).2).2.1

private lemma shift_convex {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) (c : ℝ) :
    ConvexOn ℝ Set.univ (fun x => f (c+x)) := by
  refine ⟨convex_univ,fun x _ y _ u v hu hv huv => ?_⟩
  have H := hf.2 (Set.mem_univ (c+x)) (Set.mem_univ (c+y)) hu hv huv
  simp only [smul_eq_mul] at H ⊢
  rwa [show c + (u*x+v*y) = u*(c+x)+v*(c+y) by linear_combination -c * huv]

theorem Region.cofactor_bound (R : Region F d t a b) (ha : 1 ≤ a)
    (s : ℕ) {z : Grid} (hz : z ∈ F.active)
    (hd : ∀ i, d i 0 ≤ a+3) (he : ∀ i, d i 1 ≤ b+2)
    (A : CofactorMarks F d t w) (g : Point → ℝ)
    (hg : ∀ p : Point, p.1 % 9 = F.row z.1 → p.2 % 5 = F.col z.2 →
      g p ≤ A.fixed z + (residualHits d t w p).card)
    {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) (hmono : Monotone f) :
    R.cellCost s z (fun p => f (g p)) ≤
      ∑ k, R.coeff k * layerCharge R.toSite s z a b
        (fun u v => f (A.envelope z u v)) k := by
  unfold CofactorMarks.envelope
  have step := R.cell_bound ha s hz (A.remainders z) (fun _ => 1)
    (fun i _ => hd i) (fun i _ => he i) (fun _ _ => zero_le_one)
    (shift_convex hf (A.fixed z)) (fun _ _ h => hmono (add_le_add le_rfl h))
  apply le_trans _ step
  apply R.cost_mono
  intro p hx hy
  apply hmono
  have h := hg p hx hy
  rw [A.residual_eq (p:=p) hz hx hy] at h
  exact h

theorem Region.seven_hinge (R : Region F d t a b) (ha : 1 ≤ a)
    (hi : Function.Injective d) (hd : ∀ i, d i 0 ≤ a+3) (he : ∀ i, d i 1 ≤ b+2) :
    ∃ A : ∀ e, CofactorMarks F d t (powerTail e), ∀ s z, z ∈ F.active → ∀ e (c : ℝ),
    R.cellCost s z (fun p => max (completed7 d (weights d t p.1 p.2)
      (discount F (A 0).code z).val (discount F (A 1).code z).val e - c) 0) ≤
      ∑ k, R.coeff k * layerCharge R.toSite s z a b
        (fun u v => max ((A e).envelope z u v - c) 0) k := by
  obtain ⟨A,hA⟩ := power_marks F d t hi
  refine ⟨A,fun s z hz e c => ?_⟩
  have hconv : ConvexOn ℝ Set.univ (fun x : ℝ => max (x-c) 0) := by
    have hid : ConvexOn ℝ Set.univ (fun x : ℝ => x) := convexOn_id convex_univ
    simpa only [sub_eq_add_neg] using (hid.add_const (-c)).sup (convexOn_const 0 convex_univ)
  exact R.cofactor_bound ha s hz hd he (A e) (fun p => completed7 d (weights d t p.1 p.2) (discount F (A 0).code z).val (discount F (A 1).code z).val e) (fun p hx hy => hA z hz p hx hy e)
    hconv (fun _ _ h => max_le_max (sub_le_sub h le_rfl) le_rfl)

end
end OddCoverShape
#print axioms OddCoverShape.CofactorMarks.residual_eq
#print axioms OddCoverShape.Region.cofactor_bound
#print axioms OddCoverShape.Region.seven_hinge
