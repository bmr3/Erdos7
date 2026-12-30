import Area13
import Clip12

/-!
# One mixture for all the cells of a frame

At each depth, complete the actual hits by assigning a fictitious location
when no surviving cell is affected. The leading locations, for 27, 25, 75,
are retained. Assign the geometric tails and one rounding unit to locations.
The resulting probability laws are shared by every cell and all layer indices.
-/

namespace OddCoverShape
open OddCoverMixed OddCoverLive Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 4500

abbrev Block := Fin 7

/-- Number the seven surviving branch-column pairs, skipping (b,0). -/
def blockNumber (b : Fin 2) (v : Fin 2 × Col) : Block :=
  let i := 4*v.1.val + v.2.val
  ⟨if i < 4*b.val then i else i-1, by dsimp [i]; split <;> omega⟩

def Frame.block (F : Frame) (z : Grid) := blockNumber F.b (branch z.1,z.2)

theorem blockNumber_inj : ∀ (b : Fin 2) (v w : Fin 2 × Col),
    v ≠ (b,0) → w ≠ (b,0) → blockNumber b v = blockNumber b w → v = w :=
  by decide +kernel

private theorem selectTag {I L : Type} [Inhabited L]
    (key : I → L) (tag : I → ℕ → Prop)
    (hu : ∀ i j k, tag i k → tag j k → key i = key j) :
    ∃ g : ℕ → L, ∀ z i, tag z i → g i = key z := by
  refine ⟨fun i => if h : ∃ z, tag z i then key h.choose else default, ?_⟩
  intro z i hz
  have h : ∃ z, tag z i := ⟨z,hz⟩
  simp only [dif_pos h]
  exact hu _ _ i h.choose_spec hz

private theorem selectCell (F : Frame) (m : Point) :
    ∃ c ∈ F.active, ∀ z ∈ F.active, hitCell F m z → c = z := by
  by_cases h : ∃ z ∈ F.active, hitCell F m z
  · obtain ⟨z,hz,hh⟩ := h
    exact ⟨z,hz,fun _ _ h' => hitCell_unique hh h'⟩
  have hpos : 0 < F.active.card := by
    rw [Frame.active,form_size _ _ _ F.form]
    split <;> decide
  obtain ⟨z,hz⟩ := card_pos.mp hpos
  exact ⟨z,hz,fun y hy hh => False.elim (h ⟨y,hy,hh⟩)⟩

section Tickets
variable {L : Type} [Fintype L] [Inhabited L] [DecidableEq L]

private def tickets (q a : ℕ) (g : ℕ → L) (r : L) : ℕ :=
  (∑ i ∈ range a, if g i = r then (q+1)^i else 0) * q + if default = r then 1 else 0

private theorem tickets_sum (q a : ℕ) (g : ℕ → L) :
    ∑ r, tickets q a g r = (q+1)^a := by
  unfold tickets
  rw [sum_add_distrib, ← sum_mul, sum_comm]
  simpa using geom_sum_mul_add q a

private def law (q a : ℕ) (g : ℕ → L) (r : L) : ℝ :=
  (tickets q a g r : ℝ) / (q+1:ℝ)^a

private theorem law_sum (q a : ℕ) (g : ℕ → L) :
    ∑ r, law q a g r = 1 := by
  unfold law
  rw [← sum_div, ← Nat.cast_sum, tickets_sum]
  push_cast
  exact div_self (by positivity)

omit [Fintype L] in
private theorem law_nn (q a : ℕ) (g : ℕ → L) (r : L) :
    0 ≤ law q a g r := by unfold law; positivity

omit [Fintype L] in
private theorem tickets_cover (q a : ℕ) (g : ℕ → L) (r : L) (tag : ℕ → Prop)
    (h : ∀ i, tag i → g i = r) :
    charge (q+1) a tag * q ≤ tickets q a g r +
      (if g a = r then q else 0) * (q+1)^a := by
  unfold charge tickets
  rw [sum_filter, sum_range_succ, add_mul]
  apply add_le_add
  · refine le_trans (Nat.mul_le_mul_right q (sum_le_sum ?_)) (Nat.le_add_right _ _)
    intro i _
    by_cases hi : tag i
    · simp [hi,h i hi]
    · simp [hi]
  · by_cases ha : tag a
    · simp [ha,h a ha,mul_comm]
    · simp [ha]

omit [Fintype L] in
private theorem law_cover (q a : ℕ) (g : ℕ → L) (r : L) (tag : ℕ → Prop)
    (h : ∀ i, tag i → g i = r) :
    (charge (q+1) a tag : ℝ) * q ≤
      (law q a g r + if decide (g a = r) then (q:ℝ) else 0) * (q+1:ℝ)^a := by
  unfold law
  rw [add_mul,div_mul_cancel₀ _ (by positivity)]
  simp only [decide_eq_true_eq]
  exact_mod_cast tickets_cover q a g r tag h

end Tickets

abbrev VertY := Col × Block

/-- The discrete locations common to the entire window. -/
structure Site (F : Frame) where
  row : Row
  col : Col
  bl : Block
  cutX : Grid
  cutY : Grid
  inX : cutX ∈ F.active
  inY : cutY ∈ F.active

/-- The two mixing laws do not depend on the cell or on the depth of a layer. -/
structure Mixture (F : Frame) extends Site F where
  p : Row → ℝ
  q : VertY → ℝ
  p_sum : ∑ i, p i = 1
  q_sum : ∑ j, q j = 1
  p_nn : ∀ i, 0 ≤ p i
  q_nn : ∀ j, 0 ≤ q j

variable {F : Frame}
open OddCoverClip (ave layer)

def xInd (z : Grid) (i : Row) : ℝ := if i = z.1 then 1 else 0
def cInd (z : Grid) (j : VertY) : ℝ := if j.1 = z.2 then 1 else 0
def bInd (F : Frame) (z : Grid) (j : VertY) : ℝ := if j.2 = F.block z then 1 else 0

lemma xInd_bounds (z : Grid) (i : Row) : 0 ≤ xInd z i ∧ xInd z i ≤ 1 := by
  unfold xInd; split <;> simp
lemma cInd_bounds (z : Grid) (j : VertY) : 0 ≤ cInd z j ∧ cInd z j ≤ 1 := by
  unfold cInd; split <;> simp
lemma bInd_bounds (F : Frame) (z : Grid) (j : VertY) : 0 ≤ bInd F z j ∧ bInd F z j ≤ 1 := by
  unfold bInd; split <;> simp

def Site.horizontal (S : Site F) (s : ℕ) (z : Grid) (t : ℝ) : ℝ :=
  OddCoverClip.horizontal (decide (S.row = z.1)) (decide (0 < s ∧ S.cutX = z)) t

def Site.vertical (S : Site F) (s : ℕ) (z : Grid) (f g : ℝ) : ℝ :=
  OddCoverClip.vertical (decide (S.col = z.2)) (decide (S.bl = F.block z))
    (decide (1 < s ∧ S.cutY = z)) f g

/-- Fractional deletions from a normalized cell. -/
def Mixture.dx (D : Mixture F) (s : ℕ) (z : Grid) :=
  D.horizontal s z (ave D.p (xInd z))
def Mixture.dy (D : Mixture F) (s : ℕ) (z : Grid) :=
  D.vertical s z (ave D.q (cInd z)) (ave D.q (bInd F z))

def Site.vx (S : Site F) (s : ℕ) (z : Grid) (i : Row) := S.horizontal s z (xInd z i)
def Site.vy (S : Site F) (s : ℕ) (z : Grid) (j : VertY) :=
  S.vertical s z (cInd z j) (bInd F z j)

theorem Mixture.interpolate (D : Mixture F) (s : ℕ) (z : Grid) (u v : ℕ) :
    layer 3 (D.dx s z) u * layer 5 (D.dy s z) v =
      ∑ i, ∑ j, (D.p i * D.q j) *
        (layer 3 (D.vx s z i) u * layer 5 (D.vy s z j) v) :=
  OddCoverClip.interpolate D.p_sum D.p_nn D.q_sum D.q_nn
    (xInd_bounds z) (cInd_bounds z) (bInd_bounds F z) _ _ _ _ _ u v

theorem Mixture.dx_bounds (D : Mixture F) (s : ℕ) (z : Grid) :
    0 ≤ D.dx s z ∧ D.dx s z ≤ 5/6 := by
  have ht := OddCoverClip.ave_bounds D.p_sum D.p_nn (xInd_bounds z)
  have h := OddCoverClip.horizontal_bounds (decide (D.row = z.1))
    (decide (0 < s ∧ D.cutX = z)) ht.1 ht.2
  exact ⟨h.1,h.2.1⟩

theorem Mixture.dy_bounds (D : Mixture F) (s : ℕ) (z : Grid) :
    0 ≤ D.dy s z ∧ D.dy s z ≤ 7/10 := by
  have hf := OddCoverClip.ave_bounds D.q_sum D.q_nn (cInd_bounds z)
  have hg := OddCoverClip.ave_bounds D.q_sum D.q_nn (bInd_bounds F z)
  exact OddCoverClip.vertical_bounds _ _ _ hf.1 hf.2 hg.1 hg.2

private lemma x_mean (p : Row → ℝ) (z : Grid) : ave p (xInd z) = p z.1 := by
  simp [ave,xInd]

private lemma c_mean (q : Col → ℝ) (r : Block → ℝ) (hr : ∑ j, r j = 1) (z : Grid) :
    ave (fun j : VertY => q j.1 * r j.2) (cInd z) = q z.2 := by
  rw [ave,Fintype.sum_prod_type]
  simp [cInd, ← mul_sum, hr, sum_ite_irrel]

private lemma b_mean (q : Col → ℝ) (r : Block → ℝ) (hq : ∑ i, q i = 1) (z : Grid) :
    ave (fun j : VertY => q j.1 * r j.2) (bInd F z) = r (F.block z) := by
  rw [ave,Fintype.sum_prod_type]
  simp [bInd, ← sum_mul, hq]

private lemma extra_cover (P : Prop) [Decidable P] (h : Bool) (hh : P → h = true) (m d : ℕ) :
    ((if P then m else 0 : ℕ) : ℝ) * d ≤ (if h then (d:ℝ) else 0) * m := by
  by_cases hp : P
  · simp [hp,hh hp,mul_comm]
  · cases h <;> simp [hp]; positivity

private theorem x_bound (a x c : ℕ) (P : Prop) [Decidable P] (r h : Bool) (t : ℝ)
    (hc : 3^(a+1) ≤ x + c + if P then 3^a else 0)
    (ht : (c:ℝ) * 2 ≤ (t + if r then 2 else 0) * (3:ℝ)^a)
    (hh : P → h = true) :
    (1 - OddCoverClip.horizontal r h t) * (3:ℝ)^(a+1) ≤ x := by
  have hm := extra_cover P h hh (3^a) 2
  have hn := Nat.cast_le (α:=ℝ) |>.mpr hc
  simp only [Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat] at hm hn
  rw [pow_succ] at hn
  rw [pow_succ,OddCoverClip.horizontal]
  linarith only [hm,hn,ht]

private theorem y_bound (b y c d : ℕ) (P : Prop) [Decidable P] (u v h : Bool) (f g : ℝ)
    (hc : 5^(b+1) ≤ y + c + d + if P then 5^b else 0)
    (hf : (c:ℝ) * 4 ≤ (f + if u then 4 else 0) * (5:ℝ)^b)
    (hg : (d:ℝ) * 4 ≤ (g + if v then 4 else 0) * (5:ℝ)^b)
    (hh : P → h = true) :
    (1 - OddCoverClip.vertical u v h f g) * (5:ℝ)^(b+1) ≤ y := by
  have hm := extra_cover P h hh (5^b) 4
  have hn := Nat.cast_le (α:=ℝ) |>.mpr hc
  simp only [Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat] at hm hn
  rw [pow_succ] at hn
  rw [pow_succ,OddCoverClip.vertical]
  linarith only [hm,hn,hf,hg]

variable {n : ℕ}

/-- A simultaneous lower bound for both surviving lengths in each active cell.
The same mixture works for every stage s, including the two marked cuts. -/
theorem mixture_exists (F : Frame) (d t : Table n) (a b : ℕ)
    (hi : Function.Injective d) (ha : ∀ k, d k 0 ≤ a+3) (hb : ∀ k, d k 1 ≤ b+2) :
    ∃ D : Mixture F, ∀ s z, z ∈ F.active →
      (1 - D.dx s z) * (3:ℝ)^(a+1) ≤ (X a s d t F z).card ∧
      (1 - D.dy s z) * (5:ℝ)^(b+1) ≤ (Y b s d t F z).card := by
  obtain ⟨M,hM⟩ := mark_table d t hi
  obtain ⟨R,hR⟩ := selectTag id (hit3 F M a) (fun _ _ _ h h' => F.row_inj (h.symm.trans h'))
  obtain ⟨C,hC⟩ := selectTag id (hit5 F M b) (fun _ _ _ h h' => F.col_inj (h.symm.trans h'))
  obtain ⟨B,hB⟩ := selectTag F.block (hit15 F M b)
    (fun _ _ _ h h' => congrArg (blockNumber F.b) (hit15_unique h h'))
  obtain ⟨x,hx,hX⟩ := selectCell F (M 3 1)
  obtain ⟨y,hy,hY⟩ := selectCell F (M 2 2)
  let S : Site F := ⟨R a,C b,B b,x,y,hx,hy⟩
  let D : Mixture F := {
    toSite := S
    p := law 2 a R
    q := fun j => law 4 b C j.1 * law 4 b B j.2
    p_sum := law_sum _ _ _
    q_sum := by
      rw [Fintype.sum_prod_type]
      simp [← mul_sum,law_sum]
    p_nn := law_nn _ _ _
    q_nn := fun _ => mul_nonneg (law_nn _ _ _ _) (law_nn _ _ _ _) }
  refine ⟨D,?_⟩
  intro s z hz
  constructor
  · rw [Mixture.dx,x_mean]
    refine x_bound _ _ _ _ _ _ _ (X_card F M a s z (d:=d) (t:=t) hM ha) ?_ ?_
    · have h := law_cover 2 a R z.1 _ (hR z.1)
      norm_num at h ⊢
      exact h
    · intro h
      exact decide_eq_true ⟨h.1,hX z hz h.2⟩
  · have e₁ : ave D.q (cInd z) = law 4 b C z.2 :=
      c_mean _ _ (law_sum 4 b B) _
    have e₂ : ave D.q (bInd F z) = law 4 b B (F.block z) :=
      b_mean _ _ (law_sum 4 b C) _
    rw [Mixture.dy,e₁,e₂]
    refine y_bound _ _ _ _ _ _ _ _ _ _ (Y_card F M b s z (d:=d) (t:=t) hM hb) ?_ ?_ ?_
    · have h := law_cover 4 b C z.2 _ (hC z.2)
      norm_num at h ⊢
      exact h
    · have h := law_cover 4 b B (F.block z) _ (hB z)
      norm_num at h ⊢
      exact h
    · intro h
      exact decide_eq_true ⟨h.1,hY z hz h.2⟩

end
end OddCoverShape
#print axioms OddCoverShape.mixture_exists
#print axioms OddCoverShape.Mixture.interpolate
