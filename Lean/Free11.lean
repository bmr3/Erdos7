import Bridge11
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring

namespace OddCoverBridge
open Finset
set_option maxHeartbeats 600000

private def fibre (p a e t : ℕ) : Finset ℕ :=
  (range (p^a)).filter (fun u => u ≡ t [MOD p^e])

private theorem fibre_size {p a e t : ℕ} (hp : 0 < p) (he : e ≤ a) :
    (fibre p a e t).card ≤ p^(a-e) := by
  rw [← card_range (p^(a-e))]
  apply card_le_card_of_injOn (fun u => u / p^e)
  · intro u hu
    apply mem_range.mpr
    rw [Nat.div_lt_iff_lt_mul (pow_pos hp _), ← pow_add, Nat.sub_add_cancel he]
    exact mem_range.mp (mem_filter.mp hu).1
  · intro u hu v hv h
    change u ∈ fibre p a e t at hu
    change v ∈ fibre p a e t at hv
    unfold fibre at hu hv
    have eq := (mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm
    change u % p^e = v % p^e at eq
    change u / p^e = v / p^e at h
    exact (Nat.div_add_mod u (p^e)).symm.trans
      ((congrArg₂ (· + ·) (congrArg ((p^e) * ·) h) eq).trans (Nat.div_add_mod _ _))

private lemma geom_pair (a b : ℕ) :
    (∑ i ∈ range (a+1), 3^i) * (∑ j ∈ range (b+1), 5^j) < 2 * (3^a * 5^b) := by
  let A := ∑ i ∈ range (a+1), 3^i
  let B := ∑ j ∈ range (b+1), 5^j
  have hA : A*2 < 3^a*3 := by
    have h : A * 2 + 1 = 3^(a+1) := geom_sum_mul_add (2:ℕ) (a+1)
    rw [pow_succ] at h
    omega
  have hB : B*4 < 5^b*5 := by
    have h : B * 4 + 1 = 5^(b+1) := geom_sum_mul_add (4:ℕ) (b+1)
    rw [pow_succ] at h
    omega
  apply Nat.lt_of_mul_lt_mul_left (a := 8)
  calc
    8 * (A*B) = A*2*(B*4) := by ring
    _ < 3^a*3*(5^b*5) := Nat.mul_lt_mul_of_lt_of_lt hA hB
    _ = 15*(3^a*5^b) := by ring
    _ ≤ 16*(3^a*5^b) := Nat.mul_le_mul_right _ (by decide)
    _ = 8*(2*(3^a*5^b)) := by ring

/-- La unión de etiquetas apoyadas solo en las coordenadas 3 y 5
no cubre ninguna caja completa de todos los residuos. -/
theorem free_pair {L : ℕ} (d t : Fin L → Fin 9 → ℕ)
    (hi : Function.Injective d) (hn : ∀ k, d k ≠ 0) :
    ∃ u v : ℕ, ∀ k, u ≡ t k 0 [MOD 3^d k 0] → v ≡ t k 1 [MOD 5^d k 1] →
      ∃ i : Fin 9, 2 ≤ i.val ∧ 0 < d k i := by
  classical
  let a := univ.sup (fun k => d k 0)
  let b := univ.sup (fun k => d k 1)
  have ha (k) : d k 0 ≤ a := le_sup (f := fun l => d l 0) (mem_univ k)
  have hb (k) : d k 1 ≤ b := le_sup (f := fun l => d l 1) (mem_univ k)
  let S := univ.filter (fun k => ∀ i : Fin 9, 2 ≤ i.val → d k i = 0)
  let F := fun k => fibre 3 a (d k 0) (t k 0) ×ˢ fibre 5 b (d k 1) (t k 1)
  let y := fun k => (a - d k 0,b - d k 1)
  let w := fun x : ℕ × ℕ => 3^x.1 * 5^x.2
  have cases (i : Fin 9) : i = 0 ∨ i = 1 ∨ 2 ≤ i.val := by omega
  have hy : Set.InjOn y ↑S := by
    intro k hk l hl he
    change k ∈ S at hk
    change l ∈ S at hl
    obtain ⟨he0, he1⟩ := Prod.mk.inj he
    apply hi
    funext i
    rcases cases i with rfl|rfl|h
    · have := ha k; have := ha l; omega
    · have := hb k; have := hb l; omega
    · exact ((mem_filter.mp hk).2 i h).trans ((mem_filter.mp hl).2 i h).symm
  have hmem : (a,b) ∉ S.image y := by
    intro h
    obtain ⟨k, hk, he⟩ := mem_image.mp h
    obtain ⟨he0, he1⟩ := Prod.mk.inj he
    apply hn k
    funext i
    change d k i = 0
    rcases cases i with rfl|rfl|h
    · have := ha k; omega
    · have := hb k; omega
    · exact (mem_filter.mp hk).2 i h
  have sub : insert (a,b) (S.image y) ⊆ range (a+1) ×ˢ range (b+1) := by
    intro x hx
    rcases mem_insert.mp hx with rfl|h
    · simp
    · obtain ⟨k,_,rfl⟩ := mem_image.mp h
      simp only [y,mem_product,mem_range]
      omega
  have bound : (S.biUnion F).card + 3^a*5^b < 2*(3^a*5^b) := by
    calc
      _ ≤ (∑ k ∈ S, (F k).card) + w (a,b) := Nat.add_le_add_right card_biUnion_le _
      _ ≤ (∑ k ∈ S, w (y k)) + w (a,b) := by
        apply Nat.add_le_add_right
        apply sum_le_sum
        intro k _
        rw [show (F k).card = _ from card_product _ _]
        exact Nat.mul_le_mul (fibre_size (by decide) (ha k)) (fibre_size (by decide) (hb k))
      _ = ∑ x ∈ insert (a,b) (S.image y), w x := by rw [sum_insert hmem,sum_image hy,add_comm]
      _ ≤ ∑ x ∈ range (a+1) ×ˢ range (b+1), w x := sum_le_sum_of_subset sub
      _ = (∑ i ∈ range (a+1), 3^i) * (∑ j ∈ range (b+1), 5^j) := by
        simp only [sum_product, w, sum_mul, mul_sum]
        exact sum_comm
      _ < _ := geom_pair a b
  have hsub : ¬(range (3^a) ×ˢ range (5^b)) ⊆ S.biUnion F := by
    intro h
    have h' := card_le_card h
    rw [card_product,card_range,card_range] at h'
    omega
  obtain ⟨⟨u,v⟩, hmem, hout⟩ := not_subset.mp hsub
  refine ⟨u,v,fun k hu hv => ?_⟩
  by_contra! h
  apply hout
  refine mem_biUnion.mpr ⟨k, mem_filter.mpr ⟨mem_univ _,fun i hi => ?_⟩, ?_⟩
  · exact Nat.eq_zero_of_le_zero (h i hi)
  · exact mem_product.mpr ⟨mem_filter.mpr ⟨(mem_product.mp hmem).1,hu⟩,
      mem_filter.mpr ⟨(mem_product.mp hmem).2,hv⟩⟩

#print axioms OddCoverBridge.free_pair
end OddCoverBridge
