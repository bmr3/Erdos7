import BlendSlots17

/-! The packed slack includes the constant bias 2^54 in each field.
Cancellation after the three mixtures removes exactly 75 such biases. -/
namespace OddCoverPacked
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

lemma cost_mask : fillCheck (2^37-1) = true := by decide +kernel
lemma reserve_mask : fillCheck (2^21-1) = true := by decide +kernel
lemma enough_bias : 120000*fill (2^37-1) ≤ fill Bias := by decide +kernel

lemma slack_bounds {a r u : ℕ} (ha : a &&& fill (2^37-1) = a)
    (hr : r &&& fill (2^21-1) = r) (hu : u < 1000000000) :
    Bounded (slack a r u) Small ∧
      ∀ i < 140, slot (slack a r u) i + 120000*slot a i = Bias+u*slot r i := by
  have htotal : 120000*a ≤ fill Bias + u*r :=
    le_trans (Nat.mul_le_mul_left _ (show a ≤ fill (2^37-1) from
      le_trans (ge_of_eq ha) Nat.and_le_right)) (le_trans enough_bias (Nat.le_add_right _ _))
  have hcost (i : ℕ) (hi : i < 140) : 120000*slot a i ≤ Bias := by
    exact le_trans (Nat.mul_le_mul_left _ (slot_bound hi cost_mask ha)) (by decide)
  have hres (i : ℕ) (hi : i < 140) : Bias + u*slot r i < Small :=
    lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul hu.le
      (slot_bound hi reserve_mask hr)) _) (by decide)
  have hp (i : ℕ) (hi : i < 140) :
      slot (fill Bias + u*r) i = Bias + u*slot r i := by
    rw [Nat.add_comm,affine,slot_bias hi,Nat.add_comm]
    intro j hj
    have hj' : j < 140 := by omega
    rw [slot_bias hj',Nat.add_comm]
    exact (hres j hj').trans (by decide)
  have hc (i : ℕ) (hi : i < 140) : slot (120000*a) i = 120000*slot a i := by
    apply slot_mul
    intro j hj
    exact lt_of_le_of_lt (hcost j (by omega)) (by decide)
  have hl (i : ℕ) (hi : i < 140) :
      slot (slack a r u) i + 120000*slot a i = Bias+u*slot r i := by
    rw [slack,slot_sub htotal,hp _ hi,hc _ hi]
    · exact Nat.sub_add_cancel ((hcost _ hi).trans (Nat.le_add_right _ _))
    · intro j hj
      have hj' : j < 140 := by omega
      rw [hp _ hj',hc _ hj']
      exact (hcost _ hj').trans (Nat.le_add_right _ _)
  exact ⟨fun i hi => lt_of_le_of_lt ((Nat.le_add_right _ _).trans (hl _ hi).le)
    (hres _ hi),hl⟩

lemma combine {x y a b c d t u m : ℕ} (hx : x+120000*a=t+u*c) (hy : y+120000*b=t+u*d) :
    m*x+y+120000*(m*a+b) = (m+1)*t + u*(m*c+d) := by
  calc
    _ = m*(x+120000*a)+(y+120000*b) := by ring
    _ = _ := by rw [hx,hy];ring

lemma conserved {a f u x : ℕ}
    (hs : ∀ p < 140, slot x p+120000*slot a p=Bias+u*slot f p)
    {i j k r c b : ℕ} (hi : i < 5) (hj : j < 4) (hk : k < 7)
    (hr : r < 5) (hc : c < 4) (hb : b < 7) :
    blendValue i j k r c b x+120000*blendValue i j k r c b a =
      75*Bias + u*blendValue i j k r c b f := by
  have row (z : ℕ) (hz : z < 5) :=
    combine (m:=4)
      (combine (m:=4) (hs _ (addr_lt hz hj hk)) (hs _ (addr_lt hz hj hb)))
      (combine (m:=4) (hs _ (addr_lt hz hc hk)) (hs _ (addr_lt hz hc hb)))
  exact combine (m:=2) (row i hi) (row r hr)

theorem checked_bound {a f u v : ℕ} (h : check a f u v = true)
    (r c b : ℕ) (hr : r < 5) (hc : c < 4) (hb : b < 7) :
    120000*blendValue (v/28%5) (v/7%4) (v%7) r c b a ≤
      u*blendValue (v/28%5) (v/7%4) (v%7) r c b f := by
  simp only [check,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨⟨⟨ha,hf⟩,hu⟩,hd⟩ := h
  obtain ⟨hs,he⟩ := slack_bounds ha hf hu
  have hi := Nat.mod_lt (v/28) (by decide : 0 < 5)
  have hj := Nat.mod_lt (v/7) (by decide : 0 < 4)
  have hk := Nat.mod_lt v (by decide : 0 < 7)
  have hm := mix_floor hs hi hj hk hd hr hc hb
  have ht := conserved he hi hj hk hr hc hb
  omega

end OddCoverPacked
#print axioms OddCoverPacked.checked_bound
