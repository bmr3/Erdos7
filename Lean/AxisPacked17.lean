import Broadcast17

/-! Simultaneous maxima over a spatial axis. The inputs are 140 unsigned
63-bit values in base 2^64. A single subtraction generates all the flags. -/
namespace OddCoverPacked
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000

def payload (x : ℕ) := x &&& fill (Half-1)
def cmpDiff (x y : ℕ) := fill Half + payload x - payload y
def gainMask (d : ℕ) := (Half-1) * ((d >>> 63) &&& fill 1)
def laneMax (x y : ℕ) :=
  let d := cmpDiff x y
  payload y + (d &&& gainMask d)

lemma slot_payload {x i : ℕ} (hx : Bounded x Half) (hi : i < 140) :
    slot (payload x) i = slot x i := by
  rw [payload,slot_and,fill_ok (Half-1) (by decide +kernel) hi]
  exact Nat.and_two_pow_sub_one_of_lt_two_pow (n:=63) (hx i hi)

lemma slot_cmp {x y i : ℕ} (hx : Bounded x Half) (hy : Bounded y Half) (hi : i < 140) :
    slot (cmpDiff x y) i = Half + slot x i - slot y i := by
  have ht : payload y ≤ fill Half + payload x :=
    le_trans (show payload y ≤ fill (Half-1) from Nat.and_le_right)
      (le_trans (by decide +kernel : fill (Half-1) ≤ fill Half) (Nat.le_add_right _ _))
  have hp (j : ℕ) (hj : j < 140) :
      slot (fill Half + payload x) j = Half + slot x j := by
    rw [slot_add,slot_half hj,slot_payload hx hj]
    intro k hk
    have hl : k < 140 := by omega
    rw [slot_half hl,slot_payload hx hl]
    have hu := hx k hl
    unfold Half B at *
    omega
  rw [cmpDiff,slot_sub ht,hp i hi,slot_payload hy hi]
  intro j hj
  have hl : j < 140 := by omega
  rw [slot_payload hy hl,hp j hl]
  exact (hy j hl).le.trans (Nat.le_add_right _ _)

lemma slot_flag (d : ℕ) {i : ℕ} (hi : i < 140) :
    slot ((d >>> 63) &&& fill 1) i = if Half ≤ slot d i then 1 else 0 := by
  rw [slot_and,fill_ok 1 (by decide +kernel) hi,Nat.and_one_is_mod]
  have he : (slot (d >>> 63) i).testBit 0 = (slot d i).testBit 63 := by
    rw [bit_slot,bit_slot,Nat.testBit_shiftRight]
    simp [Nat.add_comm]
  have hh := slot_lt d i
  rw [Nat.testBit_eq_decide_div_mod_eq (x:=slot d i)] at he
  rw [show 2^63 = (9223372036854775808:ℕ) by decide] at he
  unfold B at hh
  unfold Half
  split
  · rw [Nat.mod_two_eq_one_iff_testBit_zero,he]
    exact decide_eq_true (by omega)
  · rw [Nat.mod_two_eq_zero_iff_testBit_zero,he]
    exact decide_eq_false (by omega)

lemma slot_gainMask (d : ℕ) {i : ℕ} (hi : i < 140) :
    slot (gainMask d) i = if Half ≤ slot d i then Half-1 else 0 := by
  rw [gainMask,slot_mul,slot_flag d hi]
  · split <;> simp
  · intro j hj
    rw [slot_flag d (by omega : j < 140)]
    split <;> decide

lemma slot_gain {x y i : ℕ} (hx : Bounded x Half) (hy : Bounded y Half) (hi : i < 140) :
    slot (cmpDiff x y &&& gainMask (cmpDiff x y)) i = slot x i - slot y i := by
  rw [slot_and,slot_gainMask _ hi,slot_cmp hx hy hi]
  have hx' := hx i hi
  have hy' := hy i hi
  split
  · rw [show Half=2^63 by decide,Nat.and_two_pow_sub_one_eq_mod]
    unfold Half at *
    omega
  · rw [Nat.and_zero]
    omega

theorem slot_laneMax {x y i : ℕ} (hx : Bounded x Half) (hy : Bounded y Half)
    (hi : i < 140) : slot (laneMax x y) i = max (slot x i) (slot y i) := by
  unfold laneMax
  dsimp only
  rw [slot_add,slot_payload hy hi,slot_gain hx hy hi]
  · omega
  · intro j hj
    have hl : j < 140 := by omega
    rw [slot_payload hy hl,slot_gain hx hy hl]
    have hx' := hx j hl
    have hy' := hy j hl
    unfold B Half at *
    omega

def reduceMax (s d x : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => laneMax (spread s d n x) (reduceMax s d x n)

theorem reduceMax_le {s d x n : ℕ} (h : Axis s d) (hx : Bounded x Half) (hn : n ≤ d) :
    Bounded (reduceMax s d x n) Half ∧ ∀ i < 140, ∀ u,
    slot (reduceMax s d x n) i ≤ u ↔ ∀ k < n, slot x (replaceAt s d k i) ≤ u := by
  induction n with
  | zero =>
    simp [reduceMax, Bounded, slot, Half]
  | succ n ih =>
    obtain ⟨hb,he⟩ := ih (by omega)
    have hs : Bounded (spread s d n x) Half := by
      intro i hi
      rw [slot_spread h n x hi]
      exact hx _ (replace_lt h (by omega) hi)
    rw [reduceMax]
    constructor
    · intro i hi
      rw [slot_laneMax hs hb hi]
      exact max_lt (hs i hi) (hb i hi)
    intro i hi u
    rw [slot_laneMax hs hb hi,slot_spread h n x hi,max_le_iff,he i hi]
    constructor
    · rintro ⟨h1,h2⟩ k hk
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl | hk
      · exact h1
      · exact h2 k hk
    · intro ha
      exact ⟨ha n (by omega),fun k hk => ha k (by omega)⟩

theorem axisMax_le {s d x i u : ℕ} (h : Axis s d) (hx : Bounded x Half) (hi : i < 140) :
    slot (reduceMax s d x d) i ≤ u ↔ ∀ k < d, slot x (replaceAt s d k i) ≤ u :=
  (reduceMax_le h hx (le_refl d)).2 i hi u


def gridMax (x : ℕ) :=
  reduceMax 28 5 (reduceMax 7 4 (reduceMax 1 7 x 7) 4) 5

theorem gridMax_le {x i u : ℕ} (hx : Bounded x Half) (hi : i < 140) :
    slot (gridMax x) i ≤ u ↔ ∀ j < 140, slot x j ≤ u := by
  have hb : Axis 1 7 := by unfold Axis;decide
  have hc : Axis 7 4 := by unfold Axis;decide
  have hr : Axis 28 5 := by unfold Axis;decide
  have bb := (reduceMax_le hb hx (le_refl _)).1
  have bc := (reduceMax_le hc bb (le_refl _)).1
  rw [gridMax,axisMax_le hr bc hi]
  constructor
  · intro h j hj
    have hjr : j/28 < 5 := by omega
    have hjc : j/7%4 < 4 := by omega
    have h1 := (axisMax_le hc bb (replace_lt hr hjr hi)).mp (h _ hjr) _ hjc
    have h2 := (axisMax_le hb hx (replace_lt hc hjc (replace_lt hr hjr hi))).mp h1
      (j%7) (by omega)
    rwa [show replaceAt 1 7 (j%7) (replaceAt 7 4 (j/7%4) (replaceAt 28 5 (j/28) i))
      = j by unfold replaceAt;omega] at h2
  · intro h r h1
    rw [axisMax_le hc bb (replace_lt hr h1 hi)]
    intro c h2
    rw [axisMax_le hb hx (replace_lt hc h2 (replace_lt hr h1 hi))]
    exact fun b h3 => h _ (replace_lt hb h3 (replace_lt hc h2 (replace_lt hr h1 hi)))

def lanesLE (x y : ℕ) :=
  (((cmpDiff y x) >>> 63) &&& fill 1) == fill 1

theorem lanesLE_sound {x y : ℕ} (hx : Bounded x Half) (hy : Bounded y Half)
    (h : lanesLE x y = true) {i : ℕ} (hi : i < 140) :
    slot x i ≤ slot y i := by
  have e := congrArg (fun z => slot z i) (eq_of_beq h)
  dsimp only at e
  rw [slot_flag _ hi,slot_cmp hy hx hi,fill_ok 1 (by decide +kernel) hi] at e
  split at e
  · unfold Half at *
    omega
  · contradiction

end OddCoverPacked
#print axioms OddCoverPacked.slot_laneMax
#print axioms OddCoverPacked.axisMax_le
#print axioms OddCoverPacked.gridMax_le
#print axioms OddCoverPacked.lanesLE_sound
