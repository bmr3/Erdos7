import Area13

/-!
# A quarter of the plane survives
Take the product of the surviving coordinates before subtracting
two-coordinate patches. This recovers their unavoidable intersections.
-/
namespace OddCoverShape
open OddCoverMixed OddCoverLive Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
variable {n : ℕ}

private def good (p A : ℕ) (u : ℕ → ℕ) :=
  range (p^A) \ (range A).biUnion fun i => stripe p A (A-i) (u (A-i))

private lemma good_size (p A : ℕ) (hp : 0 < p) (u : ℕ → ℕ) :
    p^A ≤ (good p A u).card + ∑ i ∈ range A, p^i := by
  let V := (range A).biUnion fun i => stripe p A (A-i) (u (A-i))
  have h : V.card ≤ ∑ i ∈ range A, p^i := by
    refine le_trans card_biUnion_le (sum_le_sum ?_)
    intro i hi
    rw [stripe_card hp (Nat.sub_le _ _), Nat.sub_sub_self (mem_range.mp hi).le]
  unfold good
  rw [card_sdiff]
  have := card_le_card (inter_subset_left : V ∩ range (p^A) ⊆ V)
  rw [card_range]
  change p^A ≤ p^A - (V ∩ range (p^A)).card + _
  omega

private lemma good_exclude {p A e v : ℕ} {u : ℕ → ℕ} (hv : v ∈ good p A u)
    (h : 0 < e) (he : e ≤ A) (hit : v ≡ u e [MOD p^e]) : False := by
  obtain ⟨hr,ht⟩ := mem_sdiff.mp hv
  apply ht
  apply mem_biUnion.mpr
  exact ⟨A-e,mem_range.mpr (by omega),by
    rw [Nat.sub_sub_self he]
    exact mem_filter.mpr ⟨hr,hit⟩⟩

private def patches (A B : ℕ) (M : Marks) :=
  (range A ×ˢ range B).biUnion fun q =>
    let r := M (A-q.1) (B-q.2)
    stripe 3 A (A-q.1) r.1 ×ˢ stripe 5 B (B-q.2) r.2

private lemma patches_size (A B : ℕ) (M : Marks) :
    (patches A B M).card ≤ (∑ i ∈ range A, 3^i) * ∑ j ∈ range B, 5^j := by
  have he : (∑ i ∈ range A, 3^i)*(∑ j ∈ range B, 5^j) =
      ∑ q ∈ range A ×ˢ range B, (3:ℕ)^q.1 * 5^q.2 := by
    simp only [sum_product,sum_mul,mul_sum]
    exact sum_comm
  rw [he]
  refine le_trans card_biUnion_le (sum_le_sum ?_)
  intro q hq
  obtain ⟨hi,hj⟩ := mem_product.mp hq
  dsimp only
  rw [card_product,stripe_card (by decide) (Nat.sub_le _ _),stripe_card (by decide) (Nat.sub_le _ _),
    Nat.sub_sub_self (mem_range.mp hi).le,Nat.sub_sub_self (mem_range.mp hj).le]

theorem quarter (a b : ℕ) (d t : Table n) (hi : Function.Injective d) (hn : ∀ k, d k ≠ 0)
    (ha : ∀ k, d k 0 ≤ a+3) (hb : ∀ k, d k 1 ≤ b+2) :
    3^(a+3)*5^(b+2) + 3^(a+3) + 2*5^(b+2) ≤ 4 * (cleared a b d t).card := by
  obtain ⟨M,hM⟩ := mark_table d t hi
  let A := a+3
  let B := b+2
  let x := fun e => (M e 0).1
  let y := fun e => (M 0 e).2
  have hsub : good 3 A x ×ˢ good 5 B y ⊆ cleared a b d t ∪ patches A B M := by
    intro z hz
    obtain ⟨hx,hy⟩ := mem_product.mp hz
    have h1 := (mem_sdiff.mp hx).1
    have h2 := (mem_sdiff.mp hy).1
    apply mem_union.mpr
    by_cases h : free d t z.1 z.2
    · exact Or.inl (mem_cleared.mpr ⟨mem_product.mpr ⟨h1,h2⟩,h⟩)
    right
    unfold free at h
    push_neg at h
    obtain ⟨k,hh,he⟩ := h
    have hp : Pure d k := fun j hj => Nat.eq_zero_of_le_zero (he j hj)
    have hm := hM k hp
    have hA : d k 0 ≤ A := ha k
    have hB : d k 1 ≤ B := hb k
    by_cases e : d k 0 = 0
    · have e' : 0 < d k 1 := by
        by_contra! hc
        apply hn k
        funext j
        change d k j = 0
        rcases (show j = 0 ∨ j = 1 ∨ 2 ≤ j.val by omega) with rfl|rfl|h
        · exact e
        · omega
        · exact hp j h
      rw [e] at hm
      exact (good_exclude hy e' hB (by unfold y;rw [hm];exact hh.2)).elim
    by_cases e' : d k 1 = 0
    · rw [e'] at hm
      exact (good_exclude hx (Nat.pos_of_ne_zero e) hA (by unfold x;rw [hm];exact hh.1)).elim
    apply mem_biUnion.mpr
    refine ⟨(A-d k 0,B-d k 1),mem_product.mpr ⟨mem_range.mpr (by simp only;omega),
      mem_range.mpr (by simp only;omega)⟩,?_⟩
    simp only [Nat.sub_sub_self hA,Nat.sub_sub_self hB,hm]
    exact mem_product.mpr ⟨mem_filter.mpr ⟨h1,hh.1⟩,mem_filter.mpr ⟨h2,hh.2⟩⟩
  have hxy := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_product] at hxy
  have h3 := good_size 3 A (by decide) x
  have h5 := good_size 5 B (by decide) y
  have g3 : (∑ i ∈ range A, 3^i)*2 + 1 = 3^A := geom_sum_mul_add 2 A
  have g5 : (∑ i ∈ range B, 5^i)*4 + 1 = 5^B := geom_sum_mul_add 4 B
  have hu := Nat.mul_le_mul (show 3^A + 1 ≤ 2 * (good 3 A x).card by omega)
    (show 3*5^B + 1 ≤ 4 * (good 5 B y).card by omega)
  have hm := patches_size A B M
  change 3^A*5^B + 3^A + 2*5^B ≤ 4 * (cleared a b d t).card
  rw [← g3,← g5] at hu ⊢
  linarith only [hu,hxy,hm]

end
end OddCoverShape
#print axioms OddCoverShape.quarter
