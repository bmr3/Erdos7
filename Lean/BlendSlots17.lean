import Broadcast17

/-! Broadcast the last, middle and first coordinates in that order.
The bounds 5·2^55, 25·2^55 and 75·2^55 prevent carries. -/
namespace OddCoverPacked
set_option maxHeartbeats 2100000
set_option maxRecDepth 7200

def addr (r c b : ℕ) := 28*r+7*c+b

abbrev Small : ℕ := 36028797018963968

lemma addr_lt {r c b : ℕ} (hr : r < 5) (hc : c < 4) (hb : b < 7) : addr r c b < 140 := by
  unfold addr
  omega

def blendValue (i j k r c b x : ℕ) :=
  let y (l : ℕ) :=
    4*(4*slot x (addr l j k) + slot x (addr l j b)) +
       (4*slot x (addr l c k) + slot x (addr l c b))
  2*y i + y r

lemma last_lane {x k r c b : ℕ} (hx : Bounded x Small)
    (hk : k < 7) (hr : r < 5) (hc : c < 4) (hb : b < 7) :
    slot (bcast 1 7 k 4 x) (addr r c b) =
      4*slot x (addr r c k) + slot x (addr r c b) := by
  rw [slot_bcast (by unfold Axis;decide : Axis 1 7) hk hx (by decide) (addr_lt hr hc hb)]
  rw [show replaceAt 1 7 k (addr r c b) = addr r c k by unfold replaceAt addr;omega]

lemma middle_lane {x j k r c b : ℕ} (hx : Bounded x Small)
    (hj : j < 4) (hk : k < 7) (hr : r < 5) (hc : c < 4) (hb : b < 7) :
    slot (bcast 7 4 j 4 (bcast 1 7 k 4 x)) (addr r c b) =
      4*(4*slot x (addr r j k) + slot x (addr r j b)) +
        (4*slot x (addr r c k) + slot x (addr r c b)) := by
  have hx' := hx.bcast (m:=4) (by unfold Axis;decide : Axis 1 7) hk (by decide)
  rw [slot_bcast (by unfold Axis;decide : Axis 7 4) hj hx' (by decide) (addr_lt hr hc hb)]
  rw [show replaceAt 7 4 j (addr r c b) = addr r j b by unfold replaceAt addr;omega,
      last_lane hx hk hr hj hb,last_lane hx hk hr hc hb]

lemma slot_mix {x i j k r c b : ℕ} (hx : Bounded x Small)
    (hi : i < 5) (hj : j < 4) (hk : k < 7) (hr : r < 5) (hc : c < 4) (hb : b < 7) :
    slot (mix i j k x) (addr r c b) = blendValue i j k r c b x := by
  have hx' := hx.bcast (m:=4) (by unfold Axis;decide : Axis 1 7) hk (by decide)
  have hx'' := hx'.bcast (m:=4) (by unfold Axis;decide : Axis 7 4) hj (by decide)
  rw [mix,slot_bcast (by unfold Axis;decide : Axis 28 5) hi hx'' (by decide) (addr_lt hr hc hb)]
  rw [show replaceAt 28 5 i (addr r c b) = addr i c b by unfold replaceAt addr;omega,
      middle_lane hx hj hk hi hc hb,middle_lane hx hj hk hr hc hb]
  rfl

lemma mix_bound {x i j k : ℕ} (hx : Bounded x Small)
    (hi : i < 5) (hj : j < 4) (hk : k < 7) : Bounded (mix i j k x) (75*Small) := by
  have hx' := hx.bcast (m:=4) (by unfold Axis;decide : Axis 1 7) hk (by decide)
  have hx'' := hx'.bcast (m:=4) (by unfold Axis;decide : Axis 7 4) hj (by decide)
  exact hx''.bcast (m:=2) (by unfold Axis;decide : Axis 28 5) hi (by decide)

lemma mix_floor {x i j k : ℕ} (hx : Bounded x Small)
    (hi : i < 5) (hj : j < 4) (hk : k < 7)
    (h : (fill (Half-75*Bias) + mix i j k x) &&& fill Half = fill Half)
    {r c b : ℕ} (hr : r < 5) (hc : c < 4) (hb : b < 7) :
    75*Bias ≤ blendValue i j k r c b x := by
  have hs := addr_lt hr hc hb
  have hl : slot (fill Half) (addr r c b) ≤
      slot (fill (Half-75*Bias) + mix i j k x) (addr r c b) := by
    conv => lhs;rw [← h,slot_and]
    exact Nat.and_le_left
  rw [slot_half hs,slot_add,slot_extra hs,slot_mix hx hi hj hk hr hc hb] at hl
  · unfold Half at hl
    unfold Bias at hl ⊢
    omega
  · intro t ht
    have ht' : t < 140 := by omega
    rw [slot_extra ht']
    have hx' := mix_bound hx hi hj hk t ht'
    unfold Half Bias B
    unfold Small at hx'
    omega

end OddCoverPacked
#print axioms OddCoverPacked.mix_floor
