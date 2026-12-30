import Forms13

/-!
# Geometric charges for the two directions

A removed prefix consumes at most its own length, assigned to its actual
row, column, block, or marked cell. No disjointness is needed.
-/
namespace OddCoverShape
open Finset OddCoverMixed OddCoverLive
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000

def stripe (p N e T : ℕ) : Finset ℕ :=
  (range (p^N)).filter fun u => u ≡ T [MOD p^e]

lemma stripe_card {p N e : ℕ} (hp : 0 < p) (he : e ≤ N) (T : ℕ) :
    (stripe p N e T).card = p^(N-e) := by
  let m := p^e
  have hm : 0 < m := pow_pos hp _
  have heq : p^N = m * p^(N-e) := by rw [show m = p^e from rfl,← pow_add,Nat.add_sub_of_le he]
  rw [← card_range (p^(N-e))]
  symm
  apply card_bij (fun i _ => T % m + m*i)
  · intro i hi
    apply mem_filter.mpr
    constructor
    · apply mem_range.mpr
      rw [heq]
      have hlt := Nat.mul_le_mul_left m (show i+1 ≤ p^(N-e) from mem_range.mp hi)
      rw [Nat.mul_succ] at hlt
      have h := Nat.mod_lt T hm
      omega
    · change (T % m + m*i) % m = T % m
      simp
  · intro i _ j _ h
    exact Nat.eq_of_mul_eq_mul_left hm (Nat.add_left_cancel h)
  · intro i hi
    obtain ⟨hr,hm'⟩ := mem_filter.mp hi
    change i % m = T % m at hm'
    refine ⟨i / m,mem_range.mpr ?_,?_⟩
    · rw [Nat.div_lt_iff_lt_mul hm, mul_comm, ← heq]
      exact mem_range.mp hr
    · rw [← hm',Nat.mod_add_div]

def strips (p o a : ℕ) (M : ℕ → ℕ) (active : ℕ → Prop) : Finset ℕ :=
  ((range (a+1)).filter active).biUnion fun i =>
      stripe p (a+o) (a+o-i) (M i)

def charge (p a : ℕ) (active : ℕ → Prop) : ℕ :=
  ∑ i ∈ (range (a+1)).filter active, p^i

lemma strips_card {p : ℕ} (hp : 0 < p) (o a : ℕ) (M : ℕ → ℕ) (active : ℕ → Prop) :
    (strips p o a M active).card ≤ charge p a active := by
  unfold strips charge
  refine le_trans card_biUnion_le (sum_le_sum ?_)
  intro i hi
  have : i < a+1 := mem_range.mp (mem_filter.mp hi).1
  rw [stripe_card hp (by omega), Nat.sub_sub_self (by omega)]

lemma charge_max {p a : ℕ} (active : ℕ → Prop) :
    charge p a active ≤ ∑ i ∈ range (a+1), p^i :=
  sum_le_sum_of_subset (filter_subset _ _)

lemma charge_sum {ι : Type} [Fintype ι] (p a : ℕ) (tag : ι → ℕ → Prop)
    (h : ∀ i j k, tag i k → tag j k → i = j) :
    (∑ i, charge p a (tag i)) ≤ ∑ j ∈ range (a+1), p^j := by
  unfold charge
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun j _ => ?_
  by_cases hex : ∃ i, tag i j
  · obtain ⟨i,hi⟩ := hex
    rw [sum_eq_single_of_mem i (mem_univ _), if_pos hi]
    intro k _ hki
    exact if_neg fun hk => hki (h k i j hk hi)
  · push_neg at hex
    simp [hex]

abbrev Marks := ℕ → ℕ → Point

def hit3 (F : Frame) (M : Marks) (a : ℕ) (r : Row) (i : ℕ) : Prop :=
  (M (a+3-i) 0).1 % 9 = F.row r
def hit5 (F : Frame) (M : Marks) (b : ℕ) (c : Col) (i : ℕ) : Prop :=
  (M 0 (b+2-i)).2 % 5 = F.col c
def hit15 (F : Frame) (M : Marks) (b : ℕ) (z : Grid) (i : ℕ) : Prop :=
  (M 1 (b+2-i)).1 % 3 = F.row z.1 % 3 ∧ (M 1 (b+2-i)).2 % 5 = F.col z.2
def hitCell (F : Frame) (m : Point) (z : Grid) : Prop :=
  m.1 % 9 = F.row z.1 ∧ m.2 % 5 = F.col z.2
def h135 (F : Frame) (M : Marks) (s : ℕ) (z : Grid) :=
  0 < s ∧ hitCell F (M 3 1) z
def h225 (F : Frame) (M : Marks) (s : ℕ) (z : Grid) :=
  1 < s ∧ hitCell F (M 2 2) z

lemma hitCell_unique {F : Frame} {m : Point} {z z' : Grid}
    (h : hitCell F m z) (h' : hitCell F m z') : z = z' :=
  Prod.ext (F.row_inj (h.1.symm.trans h'.1)) (F.col_inj (h.2.symm.trans h'.2))

lemma hit15_unique {F : Frame} {M : Marks} {b i : ℕ} {z z' : Grid}
    (h : hit15 F M b z i) (h' : hit15 F M b z' i) :
    (branch z.1,z.2) = (branch z'.1,z'.2) :=
  Prod.ext ((F.branches _ _).mp (h.1.symm.trans h'.1)) (F.col_inj (h.2.symm.trans h'.2))

theorem rows_charge (F : Frame) (M : Marks) (a : ℕ) :
    2 * (∑ r, charge 3 a (hit3 F M a r)) < 3^(a+1) := by
  have h := charge_sum 3 a (hit3 F M a) fun _ _ _ hi hj => F.row_inj (hi.symm.trans hj)
  have hh : (∑ i ∈ range (a+1), 3^i) * 2 + 1 = 3^(a+1) := geom_sum_mul_add (2:ℕ) (a+1)
  omega

theorem cols_charge (F : Frame) (M : Marks) (b : ℕ) :
    4 * (∑ c, charge 5 b (hit5 F M b c)) < 5^(b+1) := by
  have h := charge_sum 5 b (hit5 F M b) fun _ _ _ hi hj => F.col_inj (hi.symm.trans hj)
  have hh : (∑ i ∈ range (b+1), 5^i) * 4 + 1 = 5^(b+1) := geom_sum_mul_add (4:ℕ) (b+1)
  omega

theorem blocks_charge (F : Frame) (M : Marks) (b : ℕ)
    {ι : Type} [Fintype ι] (Z : ι → Grid)
    (hi : Function.Injective (fun i => (branch (Z i).1,(Z i).2))) :
    4 * (∑ i, charge 5 b (hit15 F M b (Z i))) < 5^(b+1) := by
  have h := charge_sum 5 b (fun i => hit15 F M b (Z i))
    fun _ _ _ hx hy => hi (hit15_unique hx hy)
  have hh : (∑ i ∈ range (b+1), 5^i) * 4 + 1 = 5^(b+1) := geom_sum_mul_add (4:ℕ) (b+1)
  dsimp only at h
  omega

variable {n : ℕ} {d t : Table n}
def Actual (d t : Table n) (M : Marks) : Prop :=
  ∀ k, Pure d k → M (d k 0) (d k 1) = (t k 0,t k 1)

theorem X_card (F : Frame) (M : Marks) (a s : ℕ) (z : Grid)
    (hm : Actual d t M) (ha : ∀ k, d k 0 ≤ a+3) :
    3^(a+1) ≤ (X a s d t F z).card + charge 3 a (hit3 F M a z.1)
      + if h135 F M s z then 3^a else 0 := by
  let A := stripe 3 (a+3) 2 (F.row z.1)
  let B := strips 3 3 a (fun i => (M (a+3-i) 0).1) (hit3 F M a z.1)
  let C := if h135 F M s z then stripe 3 (a+3) 3 (M 3 1).1 else ∅
  have sub : A ⊆ X a s d t F z ∪ B ∪ C := by
    intro u hu
    obtain ⟨hu,hx⟩ := mem_filter.mp hu
    change u % 9 = F.row z.1 % 9 at hx
    rw [Nat.mod_eq_of_lt (F.row_lt _)] at hx
    by_cases h : u ∈ X a s d t F z
    · exact mem_union_left _ (mem_union_left _ h)
    obtain ⟨k,hp,hk,hA⟩ : ∃ k, Pure d k ∧ horizontal s (d k 0) (d k 1) ∧
        Anchor d t u (F.col z.2) k := by
      by_contra! h'
      exact h (mem_filter.mpr ⟨hu,hx,h'⟩)
    obtain ⟨hl,ho⟩ := hk
    have ht := hm k hp
    have hx' : t k 0 % 9 = F.row z.1 :=
      (show u % 9 = t k 0 % 9 from Nat.ModEq.of_dvd (pow_dvd_pow 3 (show 2 ≤ d k 0 by omega)) hA.1).symm.trans hx
    rcases ho with h0|⟨hs,h3,h1⟩
    · apply mem_union_left
      apply mem_union_right
      rw [h0] at ht
      refine mem_biUnion.mpr ⟨a+3-d k 0,?_,?_⟩
      · apply mem_filter.mpr
        refine ⟨mem_range.mpr (by omega),?_⟩
        unfold hit3
        rw [Nat.sub_sub_self (ha k), ht]
        exact hx'
      · simp only [Nat.sub_sub_self (ha k), ht]
        exact mem_filter.mpr ⟨hu,hA.1⟩
    · apply mem_union_right
      have hv := hA.2
      rw [h1] at hv
      change F.col z.2 % 5 = t k 1 % 5 at hv
      rw [Nat.mod_eq_of_lt (F.col_lt _)] at hv
      rw [h3,h1] at ht
      have hit : h135 F M s z := ⟨hs, by rw [ht]; exact ⟨hx',hv.symm⟩⟩
      dsimp only [C]
      rw [if_pos hit,ht]
      have hh := hA.1
      rw [h3] at hh
      exact mem_filter.mpr ⟨hu,hh⟩
  have hA : A.card = 3^(a+1) := stripe_card (by decide) (by omega) _
  have hB : B.card ≤ charge 3 a (hit3 F M a z.1) := strips_card (by decide) _ _ _ _
  have hC : C.card = if h135 F M s z then 3^a else 0 := by
    dsimp only [C]
    split
    · exact stripe_card (by decide) (by omega) _
    · simp
  rw [← hA,← hC]
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add_left hB _)) _))

theorem Y_card (F : Frame) (M : Marks) (b s : ℕ) (z : Grid)
    (hm : Actual d t M) (hb : ∀ k, d k 1 ≤ b+2) :
    5^(b+1) ≤ (Y b s d t F z).card + charge 5 b (hit5 F M b z.2)
      + charge 5 b (hit15 F M b z) + if h225 F M s z then 5^b else 0 := by
  let A := stripe 5 (b+2) 1 (F.col z.2)
  let B := strips 5 2 b (fun i => (M 0 (b+2-i)).2) (hit5 F M b z.2)
  let C := strips 5 2 b (fun i => (M 1 (b+2-i)).2) (hit15 F M b z)
  let D := if h225 F M s z then stripe 5 (b+2) 2 (M 2 2).2 else ∅
  have sub : A ⊆ Y b s d t F z ∪ B ∪ C ∪ D := by
    intro v hv
    obtain ⟨hv,hy⟩ := mem_filter.mp hv
    change v % 5 = F.col z.2 % 5 at hy
    rw [Nat.mod_eq_of_lt (F.col_lt _)] at hy
    by_cases h : v ∈ Y b s d t F z
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ h))
    obtain ⟨k,hp,hk,hA⟩ : ∃ k, Pure d k ∧ vertical s (d k 0) (d k 1) ∧
        Anchor d t (F.row z.1) v k := by
      by_contra! h'
      exact h (mem_filter.mpr ⟨hv,hy,h'⟩)
    obtain ⟨hl,ho⟩ := hk
    have ht := hm k hp
    have hy' : t k 1 % 5 = F.col z.2 :=
      (show v % 5 = t k 1 % 5 from Nat.ModEq.of_dvd (pow_dvd_pow 5 (show 1 ≤ d k 1 by omega)) hA.2).symm.trans hy
    rcases ho with h01|⟨hs,h2,h2'⟩
    · apply mem_union_left
      rcases (show d k 0 = 0 ∨ d k 0 = 1 by omega) with h0|h1
      · apply mem_union_left
        apply mem_union_right
        rw [h0] at ht
        refine mem_biUnion.mpr ⟨b+2-d k 1,?_,?_⟩
        · refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩
          unfold hit5
          rw [Nat.sub_sub_self (hb k),ht]
          exact hy'
        · simp only [Nat.sub_sub_self (hb k),ht]
          exact mem_filter.mpr ⟨hv,hA.2⟩
      · apply mem_union_right
        have hx := hA.1
        rw [h1] at ht hx
        refine mem_biUnion.mpr ⟨b+2-d k 1,?_,?_⟩
        · refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩
          unfold hit15
          rw [Nat.sub_sub_self (hb k),ht]
          exact ⟨hx.symm,hy'⟩
        · simp only [Nat.sub_sub_self (hb k),ht]
          exact mem_filter.mpr ⟨hv,hA.2⟩
    · apply mem_union_right
      have hx := hA.1
      rw [h2] at hx
      change F.row z.1 % 9 = t k 0 % 9 at hx
      rw [Nat.mod_eq_of_lt (F.row_lt _)] at hx
      rw [h2,h2'] at ht
      have hit : h225 F M s z := ⟨hs, by rw [ht]; exact ⟨hx.symm,hy'⟩⟩
      dsimp only [D]
      rw [if_pos hit,ht]
      have hh := hA.2
      rw [h2'] at hh
      exact mem_filter.mpr ⟨hv,hh⟩
  have hA : A.card = 5^(b+1) := stripe_card (by decide) (by omega) _
  have hB : B.card ≤ charge 5 b (hit5 F M b z.2) := strips_card (by decide) _ _ _ _
  have hC : C.card ≤ charge 5 b (hit15 F M b z) := strips_card (by decide) _ _ _ _
  have hD : D.card = if h225 F M s z then 5^b else 0 := by
    dsimp only [D]
    split
    · exact stripe_card (by decide) (by omega) _
    · simp
  rw [← hA,← hD]
  have h1 := card_le_card sub
  have h2 := card_union_le (Y b s d t F z ∪ B ∪ C) D
  have h3 := card_union_le (Y b s d t F z ∪ B) C
  have h4 := card_union_le (Y b s d t F z) B
  omega
end
end OddCoverShape
#print axioms OddCoverShape.X_card
#print axioms OddCoverShape.Y_card
