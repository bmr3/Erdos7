import HighMax27
namespace High27
open OddCoverShape OddCoverGroups OddCoverLater25 OddCoverTotals25 OddCoverPacked
open OddCoverTail26 OddCoverTail26.OddCoverReserve OddCoverBridge26
open OddCoverInteger OddCoverSymmetry25 Finset
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 50000
set_option Elab.async false
attribute [local irreducible] frame16 first OddCoverTail26.index
lemma translated {e : Entry} (he : e.shape = 2) (i : ℕ) (q : Quad)
    {u v : ℕ} (hu : u < 12) (hv : v < 9) (s : Places) (y : Grid) :
    secondary F (P e i u v) q u v y s ≤
    auxVal q u v (make e i y) (s,run (rest q s u v) u v ((u+1)*(v+1)-1) (cells e i) 0 0) := by
  have hd : (u+1)*(v+1) ≤ 12*9 := Nat.mul_le_mul hu hv
  have hl (z : Grid) : restLoad F q u v s z ≤ 32 := by
    have hq : q.score F z ≤ 4 := by
      unfold Quad.score
      split_ifs <;> omega
    unfold restLoad
    split_ifs <;> omega
  have ht := bounds (u:=u) (v:=v) (d:=(u+1)*(v+1)-1) he i (rest_eq he i q u v s)
    hl (by omega)
  have eq (d : ℕ) (hd' : d ≤ 108) :
      increment (make e i y) u v (rest q s u v (make e i y)) d =
      jump (P e i u v) (restLoad F q u v s) d y := by
    have := hl y
    rw [increment,rest_eq he,price_eq he _ _ _ _ _ (by omega),price_eq he _ _ _ _ _ (by omega)]
    rfl
  dsimp only [OddCoverInteger.secondary,auxVal]
  rw [eq _ (by omega),eq 1 (by decide)]
  exact Nat.add_le_add ht.1 (max_le_max (le_refl _) (Nat.add_le_add_left ht.2 _))

lemma refined_le {e : Entry} (he : e.shape = 2) (i : ℕ) (q : Quad) (y : Grid) :
    singletonBill 1120 (site e i).highT q y ≤
    rangeSum (refined q (table q (cells e i) Local25.marks) (make e i y)) := by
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
  apply (translated he i q hu hv s y).trans
  exact (row_bound _ _ _ _ _ _).2 _ (List.mem_map.mpr ⟨s,Local25.marks_full s,rfl⟩)

theorem valid {e : Entry} (he : e.shape = 2) (i : ℕ) (q : Quad) {a h l : ℕ}
    (hw : passes q (cells e i) Local25.marks a h l = true) :
    7*a + h + 6 * bestBill 1120 (site e i).highT q ≤ 7*l := by
  simp only [passes,Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true] at hw
  rcases hw with hc|hr
  · have hh := le_trans (min_le_left _ (refinedBill 1120 (site e i).highT q)) (simple he i q)
    unfold bestBill
    omega
  · let d := (7*l-(7*a+h))/6
    have hb (y : Grid) (hy : y ∈ F.active) :
        7*a + h + 6 * singletonBill 1120 (site e i).highT q y ≤ 7*l := by
      have hmem : y ∈ Local25.cells25 1120 :=
        List.mem_toFinset.mp (by rw [Local25.cells_set];exact hy)
      specialize hr (make e i y) (List.mem_map.mpr ⟨y,hmem,rfl⟩)
      have := refined_le he i q y
      omega
    have hi : refinedBill 1120 (site e i).highT q ≤ d := by
      apply Finset.sup_le
      intro y hy
      have := hb y hy
      unfold d
      omega
    have h0 : 7*a+h ≤ 7*l := by
      have hy : ((0,1) : Grid) ∈ F.active := by
        change ((0,1) : Grid) ∈ (frame16 (1120/560)).active
        rw [← Local25.cells_set,List.mem_toFinset]
        decide +kernel
      have := hb (0,1) hy
      omega
    unfold d at hi
    unfold bestBill
    omega
end
end High27
#print axioms High27.valid
