import Conservation17

/-! Completeness of the packed sign test. Failure at the predecessor
therefore gives a genuine witness among the 140 residual vertices. -/
namespace OddCoverPacked
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
set_option exponentiation.threshold 8960

lemma all_high {x : ℕ} (h : ∀ i < 140, Half ≤ slot x i) :
    x &&& fill Half = fill Half := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and]
  by_cases hi : j < 8960
  · have hv : j/64 < 140 := by omega
    have hb (a : ℕ) : a.testBit j = (slot a (j/64)).testBit (j%64) := by
      rw [bit_slot,decide_eq_true (by omega : j%64 < 64),Bool.true_and]
      rw [show 64*(j/64)+j%64=j by omega]
    rw [hb x,hb (fill Half),slot_half hv,show Half=2^63 by decide,Nat.testBit_two_pow]
    by_cases he : 63 = j%64
    · have h1 := h _ hv
      have h2 := slot_lt x (j/64)
      unfold Half at h1
      unfold B at h2
      rw [decide_eq_true he,Bool.and_true,← he,Nat.testBit_eq_decide_div_mod_eq]
      exact decide_eq_true (by omega)
    · rw [decide_eq_false he,Bool.and_false]
  · have hu : fill Half < 2^8960 := by decide +kernel
    have ht := Nat.testBit_lt_two_pow (lt_of_lt_of_le hu
      (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (Nat.le_of_not_lt hi)))
    rw [ht,Bool.and_false]

lemma mix_complete {x i j k : ℕ} (hx : Bounded x Small)
    (hi : i < 5) (hj : j < 4) (hk : k < 7)
    (h : ∀ r < 5, ∀ c < 4, ∀ b < 7, 75*Bias ≤ blendValue i j k r c b x) :
    (fill (Half-75*Bias) + mix i j k x) &&& fill Half = fill Half := by
  apply all_high
  intro t ht
  have hr : t/28 < 5 := by omega
  have hc : t/7%4 < 4 := by omega
  have hb : t%7 < 7 := by omega
  rw [slot_add,slot_extra ht]
  · have he := slot_mix hx hi hj hk hr hc hb
    rw [show addr (t/28) (t/7%4) (t%7) = t by unfold addr;omega] at he
    rw [he]
    have hw := h _ hr _ hc _ hb
    unfold Half Bias at *
    omega
  · intro n hn
    have hl : n < 140 := by omega
    rw [slot_extra hl]
    have hm := mix_bound hx hi hj hk n hl
    unfold Half Bias B
    unfold Small at hm
    omega

theorem strict_vertex {a f u v : ℕ} (h : check a f u v = true)
    (h' : check a f (u-1) v = false) :
    ∃ r : Fin 5, ∃ c : Fin 4, ∃ b : Fin 7,
      (u-1)*blendValue (v/28%5) (v/7%4) (v%7) r.val c.val b.val f <
      120000*blendValue (v/28%5) (v/7%4) (v%7) r.val c.val b.val a := by
  simp only [check,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨⟨⟨ha,hf⟩,hu⟩,_⟩ := h
  have hu' : u-1 < 1000000000 := by omega
  obtain ⟨hs,he⟩ := slack_bounds ha hf hu'
  have hi := Nat.mod_lt (v/28) (by decide : 0 < 5)
  have hj := Nat.mod_lt (v/7) (by decide : 0 < 4)
  have hk := Nat.mod_lt v (by decide : 0 < 7)
  by_contra! fail
  suffices hc : check a f (u-1) v = true from Bool.false_ne_true (h'.symm.trans hc)
  simp only [check,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  refine ⟨⟨⟨ha,hf⟩,hu'⟩,mix_complete hs hi hj hk ?_⟩
  intro r hr c hc b hb
  have ht := conserved he hi hj hk hr hc hb
  have hm := fail ⟨r,hr⟩ ⟨c,hc⟩ ⟨b,hb⟩
  dsimp only at hm
  omega

end OddCoverPacked
#print axioms OddCoverPacked.strict_vertex
