import BaseInteger16

/-! Row elimination without a convexity hypothesis on rounded prices.
For every column keep both the charge without an extra placement and
the charge with the best extra placement in that pair of cells.
The same row substitution must work in every layer of a peak. -/
namespace OddCoverRows18
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverGroups OddCoverInteger OddCoverCoarse
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 10000

abbrev Array2 := Grid → ℕ

def onGrid (F : Frame) (A : Array2) : Array2 :=
  fun z => if z ∈ F.active then A z else 0

def val (F : Frame) (P : Price) (x : Array2) :=
  onGrid F fun z => P z (x z)

def bonus (F : Frame) (P : Price) (x : Array2) (D : ℕ) :=
  onGrid F (jump P x D)

def pair (A : Array2) (i j : Row) (c : Col) := A (i,c) + A (j,c)
def best (A : Array2) (i j : Row) (c : Col) := max (A (i,c)) (A (j,c))

structure Test (A B C D : Array2) (i j : Row) : Prop where
  normal : ∀ c, pair A i j c ≤ pair C i j c
  extra : ∀ c, pair A i j c + best B i j c ≤ pair C i j c + best D i j c

lemma split_grid (A : Array2) {i j : Row} (hne : i ≠ j) :
    (∑ z, A z) = (∑ c, pair A i j c) +
      ∑ r ∈ ((univ : Finset Row).erase i).erase j, ∑ c, A (r,c) := by
  rw [Fintype.sum_prod_type]
  have hj : j ∈ (univ : Finset Row).erase i := mem_erase.mpr ⟨hne.symm,mem_univ _⟩
  let f := fun r : Row => ∑ c, A (r,c)
  have h1 := sum_erase_add _ f (mem_univ i)
  have h2 := sum_erase_add _ f hj
  simp only [pair,sum_add_distrib]
  unfold f at h1 h2
  omega

lemma total_grid (F : Frame) (P : Price) (x : Array2) :
    value F P x = ∑ z, val F P x z := by
  simp only [value,val,onGrid,← Finset.sum_filter,filter_mem_eq_inter,univ_inter]

lemma bonus_le (F : Frame) (P : Price) (x : Array2) (D : ℕ) (z : Grid) :
    bonus F P x D z ≤ gain F P x D := by
  unfold bonus onGrid
  split
  · exact le_sup (by assumption)
  · exact Nat.zero_le _

theorem exchange (F : Frame) (P : Price) {x y : Array2} (D : ℕ)
    {i j : Row} (hne : i ≠ j) (hxy : ∀ z : Grid, z.1 ≠ i → z.1 ≠ j → x z = y z)
    (h : Test (val F P x) (bonus F P x D) (val F P y) (bonus F P y D) i j) :
    value F P x + gain F P x D ≤ value F P y + gain F P y D := by
  have he : (∑ r ∈ ((univ : Finset Row).erase i).erase j, ∑ c, val F P x (r,c)) =
      ∑ r ∈ ((univ : Finset Row).erase i).erase j, ∑ c, val F P y (r,c) := by
    refine sum_congr rfl fun r hr => sum_congr rfl fun c _ => ?_
    obtain ⟨hj,hi⟩ := mem_erase.mp hr
    simp only [val,onGrid,hxy (r,c) (mem_erase.mp hi).1 hj]
  rw [total_grid,total_grid,split_grid _ hne,split_grid (val F P y) hne,he]
  obtain ⟨⟨r,c⟩,hz,hm⟩ := Finset.exists_mem_eq_sup F.active F.inhabited_active (jump P x D)
  have hm' : gain F P x D = bonus F P x D (r,c) := by
    simp only [gain,bonus,onGrid,hz,if_true,hm]
  by_cases hr : r = i ∨ r = j
  · have hu : gain F P x D ≤ best (bonus F P x D) i j c := by
      rw [hm',best]
      rcases hr with rfl|rfl
      · exact le_max_left _ _
      · exact le_max_right _ _
    have hv : best (bonus F P y D) i j c ≤ gain F P y D :=
      max_le (bonus_le ..) (bonus_le ..)
    have hc := h.extra c
    have hg := sum_le_sum (s:=((univ : Finset Col).erase c)) fun t _ => h.normal t
    have hx := sum_erase_add _ (pair (val F P x) i j) (mem_univ c)
    have hy := sum_erase_add _ (pair (val F P y) i j) (mem_univ c)
    omega
  · have hv : gain F P x D ≤ gain F P y D := by
      rw [hm',show bonus F P x D (r,c) = bonus F P y D (r,c) by
        simp only [bonus,onGrid,jump,hxy (r,c) (not_or.mp hr).1 (not_or.mp hr).2]]
      exact bonus_le ..
    exact Nat.add_le_add (Nat.add_le_add (sum_le_sum fun c _ => h.normal c) le_rfl) hv

def Move (F : Frame) (P : Price) (u v : ℕ) (i j : Row) :=
  ∀ (b : Fin 2) (k : VertY),
    let x := base F b u v (i,k)
    let y := base F b u v (j,k)
    let t := (u+1)*(v+1)
    Test (val F P x) (bonus F P x t) (val F P y) (bonus F P y t) i j

lemma replace_row {F : Frame} {P : Price} {u v : ℕ} {i j : Row}
    (h : Move F P u v i j) (b : Fin 2) (k : VertY) :
    candidate F P b u v (i,k) ≤ candidate F P b u v (j,k) := by
  by_cases he : i = j
  · rw [he]
  refine exchange F P _ he ?_ (h b k)
  intro z hi hj
  simp only [base,if_neg hi.symm,if_neg hj.symm]


theorem coarse_move {F : Frame} {P : Price} {u v : ℕ} {i j : Row}
    (h : Move F P u v i j) (b : Fin 2) (k : VertY) :
    coarse F P (b,i,k) u v ≤ coarse F P (b,j,k) u v := by
  have mono {n : ℕ} {f g : Bool → ℕ} (hh : ∀ x, f x ≤ g x) : joinN n f ≤ joinN n g :=
    Nat.add_le_add (hh true) (Nat.mul_le_mul_left _ (hh false))
  refine mono fun a => mono fun c => mono fun d => Finset.sup_le ?_
  rintro ⟨r,y⟩ hr
  obtain ⟨ha,hc,hd⟩ := (mem_filter.mp hr).2
  cases a with
  | false =>
    exact le_sup (f:=candidate F P b u v)
      (mem_filter.mpr ⟨mem_univ _,by simp,hc,hd⟩ : (r,y) ∈ allowedPlaces (b,j,k) false c d)
  | true =>
    have he : r = i := ha rfl
    subst r
    exact (replace_row h b y).trans (le_sup (f:=candidate F P b u v)
      (mem_filter.mpr ⟨mem_univ _,fun _ => rfl,hc,hd⟩ :
        (j,y) ∈ allowedPlaces (b,j,k) true c d))

def CoversRows (F : Frame) (P : Price) (U V : ℕ) (t : Places) (S : Finset Row) :=
  ∀ i : Row, i ∉ S → ∃ j ∈ S, ∀ u < U, ∀ v < V,
    Move F (weighted (leadingSite F t) 0 (vertexCode t) P u v) u v i j

theorem prune {F : Frame} {P : Price} {U V : ℕ} {t : Places} {S : Finset Row}
    (h : CoversRows F P U V t S) :
    rawPeak F U V P t =
      (univ.filter fun q : Quad => q.2.1 ∈ S).sup (fun q => rawShort F U V P q t) := by
  apply le_antisymm
  · apply Finset.sup_le
    rintro ⟨b,i,k⟩ _
    by_cases hi : i ∈ S
    · exact le_sup (f:=fun q => rawShort F U V P q t) (mem_filter.mpr ⟨mem_univ _,hi⟩)
    obtain ⟨j,hj,hm⟩ := h i hi
    refine le_trans ?_ (le_sup (f:=fun q => rawShort F U V P q t)
      (mem_filter.mpr ⟨mem_univ (b,j,k),hj⟩))
    apply sum_le_sum
    intro u hu
    apply sum_le_sum
    intro v hv
    exact Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right
      (coarse_move (hm u (mem_range.mp hu) v (mem_range.mp hv)) b k) _) _)
  · exact Finset.sup_le fun q _ => le_sup (f:=fun r => rawShort F U V P r t) (mem_univ q)

end
end OddCoverRows18
#print axioms OddCoverRows18.exchange
#print axioms OddCoverRows18.prune
