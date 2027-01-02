import HighPrice27
namespace High27
open OddCoverShape OddCoverGroups OddCoverLater25 OddCoverTotals25 OddCoverPacked
open OddCoverTail26 OddCoverTail26.OddCoverReserve OddCoverBridge26
open OddCoverInteger OddCoverSymmetry25 Finset
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 50000
set_option Elab.async false
attribute [local irreducible] frame16 first OddCoverTail26.index
lemma range_le {f g : ℕ → ℕ → ℕ}
    (h : ∀ u < 12, ∀ v < 9, f u v ≤ g u v) : overLayers f ≤ rangeSum g := by
  unfold overLayers rangeSum
  simp only [FastMark27.sum_eq]
  exact sum_le_sum fun u hu => sum_le_sum fun v hv => h u (mem_range.mp hu) v (mem_range.mp hv)

theorem simple {e : Entry} (he : e.shape = 2) (i : ℕ) (q : Quad) :
    markedBill 1120 (site e i).highT q ≤ rangeSum (coarse q (cells e i) Local25.marks) := by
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
  have ht := bounds (u:=u) (v:=v) (d:=(u+1)*(v+1)) he i (base_eq he i q u v s)
    (by intro z; unfold base; split_ifs <;> omega) (Nat.mul_le_mul hu hv)
  apply (Nat.add_le_add ht.1 ht.2).trans
  refine (FastMark27.upper_ok q.2 a b c _ 0).2 (s,_)
    (List.mem_map.mpr ⟨s,Local25.marks_full s,rfl⟩) ?_
  cases a <;> cases b <;> cases c <;> simp [FastMark27.fits] at h₁ h₂ h₃ ⊢ <;> simp_all

def auxVal (q : Point) (u v : ℕ) (y : C) (t : High27.Row) :=
  let n := rest q t.1 u v y
  let a := (u+1)*(v+1)-1
  t.2.1 + max (increment y u v n (1+a)) (increment y u v n 1 + t.2.2)

lemma row_bound (q : Point) (u v : ℕ) (y : C) (xs : List High27.Row) (n : ℕ) :
    n ≤ refineRow q u v y xs n ∧
    ∀ t ∈ xs, auxVal q u v y t ≤ refineRow q u v y xs n := by
  induction xs generalizing n with
  | nil => simp [refineRow]
  | cons z zs ih =>
    rw [refineRow]
    obtain ⟨ha,hb⟩ := ih (max n (auxVal q u v y z))
    refine ⟨le_trans (le_max_left _ _) ha,?_⟩
    rintro t ht
    rcases List.mem_cons.mp ht with rfl|hh
    · exact le_trans (le_max_right _ _) ha
    · exact hb t hh

lemma retrieve (q : Point) (xs : List C) (ms : List FastMark27.Loc)
    {u v : ℕ} (hu : u < 12) (hv : v < 9) :
    ((table q xs ms)[u*9+v]?).getD [] = layer q xs ms u v := by
  unfold table
  rw [Array.getElem?_eq_getElem (by simp;omega),List.getElem_toArray,List.getElem_map,
      List.getElem_range,Option.getD_some,show (u*9+v)/9=u by omega,show (u*9+v)%9=v by omega]
end
end High27
