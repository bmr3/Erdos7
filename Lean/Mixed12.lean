import Necessary11
import Mathlib.Tactic.Linarith

namespace OddCoverMixed
open Finset OddCoverLive
set_option maxHeartbeats 800000
variable {n : ℕ}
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

def cost (s : ℕ) := if s = 0 then 105 else if s = 1 then 65 else 41

def allowed (s i j : ℕ) : Prop :=
  2 ≤ i ∧ 1 ≤ j ∧ (i,j) ≠ (2,1) ∧
  (0 < s → (i,j) ≠ (3,1)) ∧ (1 < s → (i,j) ≠ (2,2))

def Pure (d : Table n) (k : Fin n) := ∀ i : Fin 9, 2 ≤ i.val → d k i = 0

open scoped Classical in
noncomputable def other (d : Table n) (s : ℕ) :=
  univ.filter (fun k => Pure d k ∧ allowed s (d k 0) (d k 1))

def plane (a b : ℕ) := range (3^(a+3)) ×ˢ range (5^(b+2))

def patch (a b : ℕ) (d t : Table n) (k : Fin n) :=
  fibre 3 (a+3) (d k 0) (t k 0) ×ˢ fibre 5 (b+2) (d k 1) (t k 1)

noncomputable def deleted (a b s : ℕ) (d t : Table n) :=
  (other d s).biUnion (patch a b d t)

private def w (x : ℕ × ℕ) : ℕ := 3^x.1 * 5^x.2

private lemma geom (a b : ℕ) :
    8*(∑ x ∈ range (a+2) ×ˢ range (b+2), w x) < 225*(3^a*5^b) := by
  let A := ∑ i ∈ range (a+2), 3^i
  let B := ∑ j ∈ range (b+2), 5^j
  have hA : A*2 < 3^a*9 := by
    have h : A * 2 + 1 = 3^(a+2) := geom_sum_mul_add (2:ℕ) (a+2)
    rw [pow_add] at h
    omega
  have hB : B*4 < 5^b*25 := by
    have h : B * 4 + 1 = 5^(b+2) := geom_sum_mul_add (4:ℕ) (b+2)
    rw [pow_add] at h
    omega
  have eq : (∑ x ∈ range (a+2) ×ˢ range (b+2), w x) = A*B := by
    simp only [sum_product, w, A, B, sum_mul, mul_sum]
    exact sum_comm
  rw [eq, show 8*(A*B) = A*2*(B*4) by ring,
    show 225*(3^a*5^b) = 3^a*9*(5^b*25) by ring]
  exact Nat.mul_lt_mul_of_lt_of_lt hA hB
private lemma deduct (a b s : ℕ) (S : Finset (ℕ × ℕ))
    (sub : S ⊆ range (a+2) ×ˢ range (b+2))
    (h0 : (a+1,b+1) ∉ S) (h1 : 0 < s → (a,b+1) ∉ S)
    (h2 : 1 < s → (a+1,b) ∉ S) :
    8*(∑ x ∈ S, w x) < cost s * (3^a*5^b) := by
  have step (T : Finset (ℕ × ℕ)) (h : T ⊆ range (a+2) ×ˢ range (b+2)) :
      8*(∑ x ∈ T, w x) < 225*(3^a*5^b) :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (sum_le_sum_of_subset h)) (geom a b)
  have e0 : w (a+1,b+1) = 15*(3^a*5^b) := by simp [w,pow_succ]; ring
  have e1 : w (a,b+1) = 5*(3^a*5^b) := by simp [w,pow_succ]; ring
  have e2 : w (a+1,b) = 3*(3^a*5^b) := by simp [w,pow_succ]; ring
  have b0 : insert (a+1,b+1) S ⊆ range (a+2) ×ˢ range (b+2) :=
    insert_subset (by simp) sub
  by_cases hs : s = 0
  · have t := step _ b0
    rw [sum_insert h0,e0] at t
    rw [cost,if_pos hs]
    omega
  have b1 : insert (a,b+1) (insert (a+1,b+1) S) ⊆ range (a+2) ×ˢ range (b+2) :=
    insert_subset (by simp) b0
  have ne1 : (a,b+1) ∉ insert (a+1,b+1) S := by simp [h1 (by omega)]
  by_cases h : s = 1
  · have t := step _ b1
    rw [sum_insert ne1,sum_insert h0,e0,e1] at t
    rw [cost,if_neg hs,if_pos h]
    omega
  have ne2 : (a+1,b) ∉ insert (a,b+1) (insert (a+1,b+1) S) := by simp [h2 (by omega)]
  have t := step (insert (a+1,b) _) (insert_subset (by simp) b1)
  rw [sum_insert ne2,sum_insert ne1,sum_insert h0,e0,e1,e2] at t
  rw [cost,if_neg hs,if_neg h]
  omega

/-- All heights. Omit 45, then 135, then 225 from the mixed budget. -/
theorem budget (a b s : ℕ) (d t : Table n) (hi : Function.Injective d)
    (ha : ∀ k, d k 0 ≤ a+3) (hb : ∀ k, d k 1 ≤ b+2) :
    8*(deleted a b s d t).card < cost s * (3^a*5^b) := by
  classical
  let y := fun k => (a+3-d k 0,b+2-d k 1)
  let S := other d s
  have hs (k) (hk : k ∈ S) := (mem_filter.mp hk).2
  have hy : Set.InjOn y ↑S := by
    intro k hk l hl he
    obtain ⟨e0,e1⟩ := Prod.mk.inj he
    apply hi
    funext i
    rcases (show i=0 ∨ i=1 ∨ 2 ≤ i.val by omega) with rfl|rfl|h
    · have := ha k; have := ha l; omega
    · have := hb k; have := hb l; omega
    · exact ((hs k hk).1 i h).trans ((hs l hl).1 i h).symm
  have up : (deleted a b s d t).card ≤ ∑ x ∈ S.image y, w x := by
    rw [sum_image hy]
    refine le_trans (show (S.biUnion (patch a b d t)).card ≤ ∑ k ∈ S, (patch a b d t k).card from card_biUnion_le) ?_
    apply sum_le_sum
    intro k _
    rw [patch,card_product]
    exact Nat.mul_le_mul (fibre_size (by decide) (ha k)) (fibre_size (by decide) (hb k))
  refine lt_of_le_of_lt (Nat.mul_le_mul_left 8 up) (deduct a b s _ ?_ ?_ ?_ ?_)
  · intro x hx
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
    have h := (hs k hk).2
    simp only [y,mem_product,mem_range]
    unfold allowed at h
    omega
  · intro hm
    obtain ⟨k,hk,e⟩ := mem_image.mp hm
    obtain ⟨e0,e1⟩ := Prod.mk.inj e
    have ha1 := ha k; have hb1 := hb k
    apply (hs k hk).2.2.2.1
    exact Prod.ext (by dsimp; omega) (by dsimp; omega)
  · intro h hm
    obtain ⟨k,hk,e⟩ := mem_image.mp hm
    obtain ⟨e0,e1⟩ := Prod.mk.inj e
    have ha1 := ha k; have hb1 := hb k
    apply (hs k hk).2.2.2.2.1 h
    exact Prod.ext (by dsimp; omega) (by dsimp; omega)
  · intro h hm
    obtain ⟨k,hk,e⟩ := mem_image.mp hm
    obtain ⟨e0,e1⟩ := Prod.mk.inj e
    have ha1 := ha k; have hb1 := hb k
    apply (hs k hk).2.2.2.2.2 h
    exact Prod.ext (by dsimp; omega) (by dsimp; omega)
end OddCoverMixed
#print axioms OddCoverMixed.budget
