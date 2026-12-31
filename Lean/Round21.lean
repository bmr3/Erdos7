import Inner21

namespace OddCoverBatch21
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverGroups OddCoverSlots
  OddCoverCoarse OddCoverInteger OddCoverSummary OddCoverPacked OddCoverBits20
  OddCoverRows18 OddCoverRows19 OddCoverAxes
open scoped Classical
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000

theorem slot_block (x k : ℕ) {i : ℕ} (h : i < 39) :
    slot (block x k) i = slot x (i+39*k) := by
  rw [block,slot_and,slot_right,digits _ _ _ (by decide) h]
  exact Nat.and_two_pow_sub_one_of_lt_two_pow (n:=128) (slot_lt ..)

lemma upper {x d : ℕ} (hx : x < K) (hd : 0 < d) (hd' : d ≤ 1099511627776) :
    up x d ≤ (R/d*x+(R-1))/R := by
  apply up_ceiling20 hd
  let q := (R/d*x+(R-1))/R
  have hk : R/d*x ≤ R*q := by
    have a := Nat.mod_add_div (R/d*x+(R-1)) R
    have b := Nat.mod_lt (R/d*x+(R-1)) (by decide : 0 < R)
    unfold q R at *
    omega
  have hlt : (R%d)*x < R := by
    have hu := Nat.mul_le_mul_right x ((Nat.mod_lt R hd).le.trans hd')
    unfold K R at *
    omega
  have he : R*x = (R%d)*x+d*(R/d*x) := by
    rw [← mul_assoc,← add_mul,Nat.mod_add_div]
  have hh := Nat.mul_le_mul_left d hk
  rw [mul_left_comm d R] at hh
  change x ≤ d*q
  unfold R at *
  omega

lemma shift84 (x i : ℕ) : slot (x >>> 84) i &&& (K-1) = slot x i / R := by
  rw [show K=2^44 by decide, show R=2^84 by decide,
    Nat.and_two_pow_sub_one_eq_mod, ← Nat.shiftRight_eq_div_pow]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow,bit_slot,Nat.testBit_shiftRight,Nat.testBit_shiftRight,bit_slot]
  by_cases h : j < 44
  · simp [h,show j < 128 by omega,show 84+j < 128 by omega,show 84+(128*i+j) = 128*i+(84+j) by omega]
  · simp [h,show ¬84+j < 128 by omega]

theorem round_ok {x i d : ℕ} (h : ∀ t ≤ i, slot x t < K) (hi : i < 39)
    (hd : 0 < d) (hd' : d ≤ 1099511627776) :
    up (slot x i) d = slot (round39 x d) i ∧ slot (round39 x d) i < K := by
  rw [round39,slot_and,digits _ _ _ (by decide) hi]
  refine ⟨?_,lt_of_le_of_lt Nat.and_le_right (by decide : K-1 < K)⟩
  rw [shift84,affine,digits _ _ _ (by decide) hi]
  · apply le_antisymm (upper (h i le_rfl) hd hd')
    rw [show R/d*slot x i+(R-1) = R/d*slot x i+R-1 by unfold R; omega]
    apply up_ceiling20 (by decide : 0 < R)
    exact (Nat.mul_le_mul_left (R/d) (up_le (slot x i) d hd)).trans
      (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self R d))
  · intro t ht
    rw [digits _ _ _ (by decide) (ht.trans_lt hi)]
    have hk := Nat.mul_le_mul_right (slot x t) (Nat.div_le_self R d)
    have hb := h t ht
    unfold K B R at *
    omega

theorem den_ok : ∀ u : Fin 11, ∀ v : Fin 8, denX (1+u.val)*denY (v.val+1) ≤ 1099511627776 := by
  decide +kernel

lemma level_ok {x u v i : ℕ} (h : Bounded x (21*M)) (hu : u < 11) (hv : v < 8)
    (hi : i < 39) :
    up (weight u * slot x (i+39*(8*u+v))) (denX (1+u)*denY (v+1)) = slot (level x u v) i ∧
    slot (level x u v) i < K := by
  have hw (t : ℕ) (ht : t ≤ i) : weight u * slot (block x (8*u+v)) t < K := by
    rw [slot_block _ _ (ht.trans_lt hi)]
    have he := h (t+39*(8*u+v)) (by unfold size; omega)
    unfold weight K M at *
    split <;> omega
  have hm (t : ℕ) (ht : t ≤ i) :
      slot (weight u * block x (8*u+v)) t = weight u * slot (block x (8*u+v)) t :=
    slot_mul fun j hj => (hw j (hj.trans ht)).trans (by decide)
  have res := round_ok (x:=weight u * block x (8*u+v)) (fun t ht => by rw [hm t ht];exact hw t ht)
    hi (Nat.mul_pos (denX_pos _) (denY_pos _)) (den_ok ⟨u,hu⟩ ⟨v,hv⟩)
  rw [hm i le_rfl,slot_block _ _ hi] at res
  exact res


lemma zero_slot (i : ℕ) : slot 0 i = 0 := by simp [slot_eq,top]

theorem sum_ok {n i k : ℕ} (f : ℕ → ℕ) (h : ∀ a < n, ∀ t ≤ i, slot (f a) t ≤ k)
    (hk : n*k < B) : ∀ t ≤ i, slot (sumN f n) t = sumN (fun a => slot (f a) t) n ∧
    slot (sumN f n) t ≤ n*k := by
  induction n with
  | zero => simp [sumN,zero_slot]
  | succ n ih =>
    rw [Nat.succ_mul] at hk
    specialize ih (fun a ha => h a (by omega)) (by omega)
    have he (t : ℕ) (ht : t ≤ i) : slot (sumN f n) t + slot (f n) t ≤ n*k+k :=
      Nat.add_le_add (ih t ht).2 (h n (by omega) t ht)
    intro t ht
    rw [sumN,slot_add (fun j hj => (he j (hj.trans ht)).trans_lt hk), Nat.succ_mul]
    exact ⟨by simp only [sumN,(ih t ht).1],he t ht⟩

theorem combine_ok {x i : ℕ} (h : Bounded x (21*M)) (hi : i < 39) :
    slot (combine x) i = sumN (fun u => sumN (fun v => slot (level x u v) i) 8) 11 := by
  have inner (u : ℕ) (hu : u < 11) := sum_ok (i:=i) (k:=K) (n:=8) (level x u)
    (fun v hv t ht => (level_ok h hu hv (ht.trans_lt hi)).2.le) (by decide)
  have outer := sum_ok (i:=i) (n:=11) (k:=8*K) (fun u => sumN (level x u) 8)
    (fun u hu t ht => (inner u hu t ht).2) (by decide)
  rw [combine,(outer i le_rfl).1,sumN_eq,sumN_eq _ 11]
  exact sum_congr rfl fun u hu => (inner u (mem_range.mp hu) i le_rfl).1

end
end OddCoverBatch21
#print axioms OddCoverBatch21.level_ok
#print axioms OddCoverBatch21.combine_ok
