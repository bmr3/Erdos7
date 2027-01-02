import SpatialPrice27
namespace Spatial27
open OddCoverShape OddCoverGroups OddCoverLater25 OddCoverTotals25 OddCoverPacked
open OddCoverTail26 OddCoverTail26.OddCoverReserve OddCoverBridge26
open OddCoverInteger OddCoverSymmetry25 Finset
open High27 (C load rest increment price run run_bound rangeSum table layer refineRow auxVal row_bound retrieve coarse refined range_le)
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 50000
set_option Elab.async false
attribute [local irreducible] frame16 first OddCoverTail26.index
theorem simple (e : Entry) (T : Curve) (i : ℕ) (q : Quad) :
    markedBill (560*e.shape) (weigh e i T) q ≤ rangeSum (coarse q (cells (cache T) e i) Local25.marks) := by
  apply range_le
  intro u hu v hv
  have hx : FastMark27.dx u = denX u := by rcases u with _|_|u <;> rfl
  have hy : FastMark27.dy v = denY v := by cases v <;> rfl
  unfold commonAt OddCoverInteger.up coarseDen High27.coarse
  rw [hx,hy]
  apply Nat.div_le_div_right
  apply Nat.sub_le_sub_right
  apply Nat.add_le_add_right
  unfold OddCoverInteger.coarse
  refine FastMark27.join_le _ (fun a => FastMark27.join_le _ fun b => FastMark27.join_le _ fun c => ?_)
  apply Finset.sup_le
  intro s hs
  obtain ⟨_,h₁,h₂,h₃⟩ := Finset.mem_filter.mp hs
  have ht := bounds (u:=u) (v:=v) (d:=(u+1)*(v+1)) e T i (base_eq e T i q u v s)
    (by intro z; unfold base; split_ifs <;> omega) (Nat.mul_le_mul hu hv)
  apply (Nat.add_le_add ht.1 ht.2).trans
  refine (FastMark27.upper_ok q.2 a b c _ 0).2 (s,_)
    (List.mem_map.mpr ⟨s,Local25.marks_full s,rfl⟩) ?_
  cases a <;> cases b <;> cases c <;> simp [FastMark27.fits] at h₁ h₂ h₃ ⊢ <;> simp_all

lemma translated (e : Entry) (T : Curve) (i : ℕ) (q : Quad)
    {u v : ℕ} (hu : u < 12) (hv : v < 9) (s : Places) (y : Grid) :
    secondary (F e) (P e T i u v) q u v y s ≤
    auxVal q u v (make (cache T) e i y) (s,run (rest q s u v) u v ((u+1)*(v+1)-1) (cells (cache T) e i) 0 0) := by
  have hd : (u+1)*(v+1) ≤ 12*9 := Nat.mul_le_mul hu hv
  have hl (z : Grid) : restLoad (F e) q u v s z ≤ 32 := by
    have hq : q.score (F e) z ≤ 4 := by
      unfold Quad.score
      split_ifs <;> omega
    unfold restLoad
    split_ifs <;> omega
  have ht := bounds (u:=u) (v:=v) (d:=(u+1)*(v+1)-1) e T i (rest_eq e T i q u v s)
    hl (by omega)
  have eq (d : ℕ) (hd' : d ≤ 108) :
      increment (make (cache T) e i y) u v (rest q s u v (make (cache T) e i y)) d =
      jump (P e T i u v) (restLoad (F e) q u v s) d y := by
    have := hl y
    rw [increment,rest_eq e T,price_eq e T _ _ _ _ _ (by omega),price_eq e T _ _ _ _ _ (by omega)]
    rfl
  dsimp only [OddCoverInteger.secondary,auxVal]
  rw [eq _ (by omega),eq 1 (by decide)]
  exact Nat.add_le_add ht.1 (max_le_max (le_refl _) (Nat.add_le_add_left ht.2 _))

lemma refined_le (e : Entry) (T : Curve) (i : ℕ) (q : Quad) (y : Grid) :
    singletonBill (560*e.shape) (weigh e i T) q y ≤
    rangeSum (refined q (table q (cells (cache T) e i) Local25.marks) (make (cache T) e i y)) := by
  apply range_le
  intro u hu v hv
  have hx : FastMark27.dx u = denX u := by rcases u with _|_|u <;> rfl
  have hy : FastMark27.dy v = denY v := by cases v <;> rfl
  dsimp only [OddCoverInteger.up,High27.refined]
  rw [hx,hy,retrieve _ _ _ hu hv]
  apply Nat.div_le_div_right
  apply Nat.sub_le_sub_right
  apply Nat.add_le_add_right
  apply Finset.sup_le
  intro s _
  apply (translated e T i q hu hv s y).trans
  exact (row_bound _ _ _ _ _ _).2 _ (List.mem_map.mpr ⟨s,Local25.marks_full s,rfl⟩)

theorem correct (e : Entry) (T : Curve) (i : ℕ) (q : Quad) {d : ℕ}
    (hw : under (cells (cache T) e i) q d = true) :
    bestBill (560*e.shape) (weigh e i T) q ≤ d := by
  simp only [under,Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true] at hw
  rcases hw with hc|hr
  · exact le_trans (min_le_left _ _) ((simple e T i q).trans hc)
  · apply le_trans (min_le_right _ _)
    apply Finset.sup_le
    intro y hy
    have hm : y ∈ Local25.cells25 (560*e.shape) :=
      List.mem_toFinset.mp (by rw [Local25.cells_set];exact hy)
    apply (refined_le e T i q y).trans
    exact hr (make (cache T) e i y) (List.mem_map.mpr ⟨y,hm,rfl⟩)
end
end Spatial27
#print axioms Spatial27.correct
