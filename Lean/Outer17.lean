import Vector17
import Masks17

/-! A bit in position 63 of each field simultaneously tests all the
nonnegative differences. Bounds on every product exclude carries.
The witness for the preceding integer proves minimality of the ceiling. -/
namespace OddCoverVectors
open OddCoverPacked
set_option maxRecDepth 13000
set_option maxHeartbeats 2200000

lemma fill_slot {b i : ℕ} (hb : b < B) (hi : i < 140) : slot (fill b) i = b := by
  have hr : fill b = b * fill 1 := by unfold fill;rw [Nat.mul_one,Nat.mul_comm]
  have he (t : ℕ) (ht : t ≤ i) : slot (fill 1) t = 1 :=
    fill_ok _ (by decide +kernel) (ht.trans_lt hi)
  rw [hr,slot_mul,he i le_rfl,mul_one]
  intro t ht
  rw [he t ht,mul_one]
  exact hb

lemma dominates_sound {x y : ℕ} (h : dominates x y = true)
    (hx : ∀ j < 140, slot x j < Half) (hy : ∀ j < 140, slot y j < Half)
    (i : ℕ) (hi : i < 140) : slot y i ≤ slot x i := by
  simp only [dominates,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  have he (j : ℕ) (hj : j ≤ i) : slot (x + fill Half) j = slot x j + Half := by
    rw [slot_add,slot_half (hj.trans_lt hi)]
    intro t ht
    have hv := (ht.trans hj).trans_lt hi
    rw [slot_half hv]
    have := hx t hv
    unfold Half B at *
    omega
  have hd (j : ℕ) (hj : j ≤ i) : slot y j ≤ slot (x+fill Half) j := by
    rw [he j hj]
    exact le_trans (hy j (hj.trans_lt hi)).le (Nat.le_add_left _ _)
  have hmask := congrArg (fun z => slot z i) h.2
  dsimp only at hmask
  rw [slot_and,slot_half hi] at hmask
  have hbound : Half ≤ slot (x + fill Half - y) i := le_trans (ge_of_eq hmask) Nat.and_le_left
  rw [slot_sub h.1 hd,he i le_rfl] at hbound
  unfold Half at hbound
  omega

lemma controls_sound {a r u b : ℕ} (h : controls a r u b = true) (i : ℕ) (hi : i < 140) :
    800000 ≤ b ∧ b ≤ slot r i ∧ 120000*slot a i ≤ u*slot r i := by
  simp only [controls,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha,hr⟩,hu,hb,hb'⟩,h₁⟩,h₂⟩ := h
  have hc (j : ℕ) (hj : j < 140) : slot a j ≤ 2^37-1 :=
    slot_bound hj (by decide +kernel) ha
  have hf (j : ℕ) (hj : j < 140) : slot r j ≤ 2^21-1 :=
    slot_bound hj (by decide +kernel) hr
  have hcost (j : ℕ) (hj : j < 140) : 120000*slot a j < Half :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (hc _ hj)) (by decide)
  have hfund (j : ℕ) (hj : j < 140) : u*slot r j < Half :=
    lt_of_le_of_lt (Nat.mul_le_mul hu.le (hf _ hj)) (by decide)
  have hc' (j : ℕ) (hj : j < 140) : slot (120000*a) j = 120000 * slot a j :=
    slot_mul fun t ht => (hcost t (ht.trans_lt hj)).trans (by decide)
  have hf' (j : ℕ) (hj : j < 140) : slot (u*r) j = u * slot r j :=
    slot_mul fun t ht => (hfund t (ht.trans_lt hj)).trans (by decide)
  have hb'' : b < B := hb'.trans (by decide)
  refine ⟨hb,?_,?_⟩
  · have hm := dominates_sound h₂ (fun j hj => lt_of_le_of_lt (hf j hj) (by decide))
      (fun j hj => by rw [fill_slot hb'' hj]; exact hb'.trans (by decide)) i hi
    rwa [fill_slot hb'' hi] at hm
  · have hm := dominates_sound h₁ (fun j hj => (hf' j hj).symm ▸ hfund j hj)
      (fun j hj => (hc' j hj).symm ▸ hcost j hj) i hi
    rwa [hc' i hi,hf' i hi] at hm

structure Attained (e : Entry) : Prop where
  upper : ∀ i < 140, 800000 ≤ e.info.lower ∧ e.info.lower ≤ slot (funds e.packed) i ∧
    120000*slot (cost e.packed) i ≤ e.info.upper * slot (funds e.packed) i
  least : ∃ j < 140, slot (funds e.packed) j = e.info.lower
  critical : ∃ i < 140, (e.info.upper-1)*slot (funds e.packed) i < 120000*slot (cost e.packed) i

theorem attained {e : Entry} (h : verify e = true) : Attained e := by
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨controls_sound h.1,⟨_,h.2.1,h.2.2.1⟩,⟨_,Nat.mod_lt _ (by decide),h.2.2.2⟩⟩

end OddCoverVectors
#print axioms OddCoverVectors.attained
