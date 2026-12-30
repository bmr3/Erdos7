import Plane12

/-!
# The actual free part of the two-coordinate plane

The available region is a concrete finite set, uniform in the number of
observed extra marks. Its area exceeds one eighth of the full plane. No
hypothesis of coverage, bound on the number of moduli, or upper ceiling
on the allowed exponents is required.
-/
namespace OddCoverMixed
open Finset OddCoverLive
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000
variable {n : ℕ} {d t : Table n} {a b : ℕ} {z : Point}

/-- Every point at which no class supported on 3 and 5 alone is active. -/
def cleared (a b : ℕ) (d t : Table n) : Finset Point :=
  (plane a b).filter fun z => free d t z.1 z.2

theorem mem_cleared :
    z ∈ cleared a b d t ↔ z ∈ plane a b ∧ free d t z.1 z.2 :=
  mem_filter

theorem prepared_cleared (a b s : ℕ) (d t : Table n) :
    Prepared d t a b s (cleared a b d t) := by
  refine ⟨fun _ hz => (mem_cleared.mp hz).1, ?_⟩
  intro z hz k hp hk
  obtain ⟨i,hi,hpos⟩ := (mem_cleared.mp hz).2 k hk
  exact False.elim ((Nat.ne_of_gt hpos) (hp i hi))

private def strip13 (p r e t : ℕ) : Finset ℕ :=
  (range (p^r)).filter fun u => u ≡ t [MOD p^e]

private lemma strip13_card {p r e t : ℕ} (hp : 0 < p) (he : e ≤ r) :
    (strip13 p r e t).card ≤ p^(r-e) := by
  rw [← card_range (p^(r-e))]
  apply card_le_card_of_injOn (fun u => u / p^e)
  · intro u hu
    apply mem_range.mpr
    rw [Nat.div_lt_iff_lt_mul (pow_pos hp _), ← pow_add, Nat.sub_add_cancel he]
    exact mem_range.mp (mem_filter.mp hu).1
  · intro u hu v hv h
    change u ∈ strip13 p r e t at hu
    change v ∈ strip13 p r e t at hv
    have e1 : u % p^e = v % p^e :=
      (mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm
    change u / p^e = v / p^e at h
    exact (Nat.div_add_mod u (p^e)).symm.trans
      ((congrArg₂ (· + ·) (congrArg ((p^e) * ·) h) e1).trans (Nat.div_add_mod _ _))

private lemma geometric13 (A B : ℕ) :
    8 * ((∑ i ∈ range (A+1), 3^i) * (∑ j ∈ range (B+1), 5^j)) < 15 * (3^A * 5^B) := by
  let X := ∑ i ∈ range (A+1), 3^i
  let Y := ∑ i ∈ range (B+1), 5^i
  have hX : X*2 < 3^A*3 := by
    have h : X * 2 + 1 = 3^(A+1) := geom_sum_mul_add (2:ℕ) (A+1)
    rw [pow_succ] at h
    omega
  have hY : Y*4 < 5^B*5 := by
    have h : Y * 4 + 1 = 5^(B+1) := geom_sum_mul_add (4:ℕ) (B+1)
    rw [pow_succ] at h
    omega
  calc
    8 * (X * Y) = X*2*(Y*4) := by ring
    _ < 3^A*3*(5^B*5) := Nat.mul_lt_mul_of_lt_of_lt hX hY
    _ = 15 * (3^A * 5^B) := by ring

private lemma covered13 (A B : ℕ) (d t : Table n) (hi : Function.Injective d)
    (hn : ∀ k, d k ≠ 0) (ha : ∀ k, d k 0 ≤ A) (hb : ∀ k, d k 1 ≤ B) :
    8 * ((range (3^A) ×ˢ range (5^B)).filter
      (fun z => ¬free d t z.1 z.2)).card < 7 * (3^A * 5^B) := by
  let S := univ.filter (Pure d)
  let F := fun k => strip13 3 A (d k 0) (t k 0) ×ˢ strip13 5 B (d k 1) (t k 1)
  let y := fun k => (A - d k 0,B - d k 1)
  let w := fun x : Point => 3^x.1 * 5^x.2
  have cases (i : Fin 9) : i = 0 ∨ i = 1 ∨ 2 ≤ i.val := by omega
  have hy : Set.InjOn y ↑S := by
    intro k hk l hl he
    change k ∈ S at hk
    change l ∈ S at hl
    obtain ⟨e0,e1⟩ := Prod.mk.inj he
    apply hi
    funext i
    rcases cases i with rfl|rfl|h
    · have := ha k; have := ha l; omega
    · have := hb k; have := hb l; omega
    · exact ((mem_filter.mp hk).2 i h).trans ((mem_filter.mp hl).2 i h).symm
  have hmem : (A,B) ∉ S.image y := by
    intro h
    obtain ⟨k, hk, he⟩ := mem_image.mp h
    obtain ⟨e0,e1⟩ := Prod.mk.inj he
    apply hn k
    funext i
    change d k i = 0
    rcases cases i with rfl|rfl|h
    · have := ha k; omega
    · have := hb k; omega
    · exact (mem_filter.mp hk).2 i h
  have sub : insert (A,B) (S.image y) ⊆ range (A+1) ×ˢ range (B+1) := by
    intro x hx
    rcases mem_insert.mp hx with rfl|h
    · simp
    · obtain ⟨k,_,rfl⟩ := mem_image.mp h
      simp only [y,mem_product,mem_range]
      omega
  have bound : (S.biUnion F).card + 3^A*5^B ≤
      (∑ i ∈ range (A+1), 3^i) * (∑ j ∈ range (B+1), 5^j) := by
    calc
      _ ≤ (∑ k ∈ S, (F k).card) + w (A,B) := Nat.add_le_add_right card_biUnion_le _
      _ ≤ (∑ k ∈ S, w (y k)) + w (A,B) := by
        apply Nat.add_le_add_right
        apply sum_le_sum
        intro k _
        rw [show (F k).card = _ from card_product _ _]
        exact Nat.mul_le_mul (strip13_card (by decide) (ha k)) (strip13_card (by decide) (hb k))
      _ = ∑ x ∈ insert (A,B) (S.image y), w x := by rw [sum_insert hmem,sum_image hy,add_comm]
      _ ≤ ∑ x ∈ range (A+1) ×ˢ range (B+1), w x := sum_le_sum_of_subset sub
      _ = _ := by
        simp only [sum_product, w, sum_mul, mul_sum]
        exact sum_comm
  have upper := lt_of_le_of_lt (Nat.mul_le_mul_left 8 bound) (geometric13 A B)
  have hsub : ((range (3^A) ×ˢ range (5^B)).filter (fun z => ¬free d t z.1 z.2))
      ⊆ S.biUnion F := by
    intro z hz
    obtain ⟨hz,ht⟩ := mem_filter.mp hz
    unfold free at ht
    push_neg at ht
    obtain ⟨k,hk,hn'⟩ := ht
    refine mem_biUnion.mpr ⟨k, mem_filter.mpr ⟨mem_univ _,fun i hi' => ?_⟩, ?_⟩
    · exact Nat.eq_zero_of_le_zero (hn' i hi')
    · exact mem_product.mpr ⟨mem_filter.mpr ⟨(mem_product.mp hz).1,hk.1⟩,
        mem_filter.mpr ⟨(mem_product.mp hz).2,hk.2⟩⟩
  have hh := card_le_card hsub
  omega

/-- Uniform positive area for every injective table with no depth-zero row. -/
theorem cleared_card (a b : ℕ) (d t : Table n) (hi : Function.Injective d)
    (hn : ∀ k, d k ≠ 0) (ha : ∀ k, d k 0 ≤ a+3) (hb : ∀ k, d k 1 ≤ b+2) :
    675 * (3^a * 5^b) < 8 * (cleared a b d t).card := by
  have bound := covered13 (a+3) (b+2) d t hi hn ha hb
  have hs := card_filter_add_card_filter_not (s:=plane a b) (fun z => free d t z.1 z.2)
  have hp : (plane a b).card = 3^(a+3) * 5^(b+2) := by
    rw [plane,card_product,card_range,card_range]
  have he : 3^(a+3) * 5^(b+2) = 675 * (3^a * 5^b) := by rw [pow_add,pow_add]; ring
  rw [hp] at hs
  change (cleared a b d t).card + ((range (3^(a+3)) ×ˢ range (5^(b+2))).filter
    (fun z => ¬free d t z.1 z.2)).card = 3^(a+3) * 5^(b+2) at hs
  omega
end
end OddCoverMixed
#print axioms OddCoverMixed.prepared_cleared
#print axioms OddCoverMixed.cleared_card
