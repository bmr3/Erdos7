import EnvelopeData23

/-!
Local comparison of the gain terms for independent layers of vertical
depth zero. The Boolean c is true at a corner and false at a column.
The common horizontal factor is left out at a column (4 at u = 1, otherwise 2).
-/
namespace OddCoverEnvelope23
open OddCoverBatch21
set_option maxHeartbeats 12000000
set_option maxRecDepth 18000
set_option Elab.async false

def count (c : Bool) := if c then 192 else 96
def levels (c : Bool) := if c then 1 else 11
def typ (c : Bool) (t : ℕ) := t / (if c then 6 else 3)
def mass (c : Bool) (t : ℕ) :=
  match typ c t / 8 with
  | 0 => 35 | 1 => 77 | 2 => 119 | _ => 154

def weight (c : Bool) (t : ℕ) :=
  match t % (if c then 6 else 3) with
  | 0 => 6 | 1 => 11 | 2 => 16 | 3 => 24 | 4 => 44 | _ => 64

def extra (c : Bool) (j : ℕ) := if c then 1 else 2+j
def load (c : Bool) (t j : ℕ) :=
  1 + typ c t % 4 + (typ c t / 4 % 2) * extra c j
def gain (c : Bool) (t j i : ℕ) :=
  let a := mass c t
  let n := load c t j
  weight c t * (slot (price a (n+extra c j)) i - slot (price a n) i)

def dominates (c : Bool) (q t : ℕ) : Bool :=
  let bits := if c then cornerBits else columnBits
  ((bits >>> (q * count c + t)) % 2) == 1

private def mask := units 39 * (2^48-1)
private def fits (x : ℕ) : Bool := x &&& mask == x

private def low (c : Bool) (t j : ℕ) := price (mass c t) (load c t j)
private def high (c : Bool) (t j : ℕ) := price (mass c t) (load c t j + extra c j)
private def delta (c : Bool) (t j : ℕ) := high c t j - low c t j
private def amount (c : Bool) (t j : ℕ) := weight c t * delta c t j

private def localTest (c : Bool) (t j : ℕ) : Bool :=
  fits (low c t j) && fits (delta c t j) &&
    (low c t j + delta c t j == high c t j)

private def pairTest (c : Bool) (q t j : ℕ) : Bool :=
  let a := amount c t j
  let b := amount c q j
  (a ≤ b) && fits (b-a)

private def check (c : Bool) (q : ℕ) : Bool :=
  ((List.range (levels c)).all (localTest c q)) &&
  (List.range (count c)).all (fun t => !(dominates c q t) ||
    (List.range (levels c)).all (pairTest c q t))

theorem columns : (List.range (count false)).all (check false) = true := by decide +kernel
theorem corners : (List.range (count true)).all (check true) = true := by decide +kernel

attribute [local irreducible] price columnBits cornerBits

private lemma checked {c : Bool} {q : ℕ} (hq : q < count c) :
    check c q = true := by
  have h : (List.range (count c)).all (check c) = true := by
    cases c
    · exact columns
    · exact corners
  exact List.all_eq_true.mp h _ (List.mem_range.mpr hq)

private lemma validAmount {c : Bool} {t j : ℕ} (ht : t < count c) (hj : j < levels c) :
    localTest c t j = true := by
  have h := checked ht
  rw [check,Bool.and_eq_true] at h
  exact List.all_eq_true.mp h.1 _ (List.mem_range.mpr hj)

private lemma validPair {c : Bool} {q t j : ℕ} (hq : q < count c) (ht : t < count c)
    (hj : j < levels c) (hd : dominates c q t = true) :
    pairTest c q t j = true := by
  have h := checked hq
  rw [check,Bool.and_eq_true] at h
  have hh := List.all_eq_true.mp h.2 _ (List.mem_range.mpr ht)
  simp only [hd, Bool.not_true, Bool.false_or] at hh
  exact List.all_eq_true.mp hh _ (List.mem_range.mpr hj)

private lemma small {x i : ℕ} (hx : fits x = true) (hi : i < 39) :
    slot x i ≤ 2^48-1 := by
  have he := congrArg (fun z => slot z i) (beq_iff_eq.mp hx)
  change slot (x &&& mask) i = slot x i at he
  rw [slot_and, mask, digits 39 _ i (by decide) hi] at he
  rw [← he]
  exact Nat.and_le_right

private lemma wbound (c : Bool) (t : ℕ) : weight c t ≤ 64 := by
  unfold weight
  split <;> decide

private lemma amount_eq {c : Bool} {t j i : ℕ} (ht : t < count c)
    (hj : j < levels c) (hi : i < 39) :
    slot (amount c t j) i = gain c t j i ∧ slot (amount c t j) i < 2^56 := by
  have h := validAmount ht hj
  simp only [localTest,Bool.and_eq_true,beq_iff_eq] at h
  have hcost (k : ℕ) (hk : k < 39) :
      weight c t * slot (delta c t j) k ≤ 64 * (2^48-1) :=
    Nat.mul_le_mul (wbound c t) (small h.1.2 hk)
  have hm : slot (amount c t j) i = weight c t * slot (delta c t j) i := by
    apply slot_mul
    intro k hk
    exact (hcost k (hk.trans_lt hi)).trans_lt (by decide)
  have he : slot (high c t j) i = slot (low c t j) i + slot (delta c t j) i := by
    rw [← h.2]
    apply slot_add
    intro k hk
    exact (Nat.add_le_add (small h.1.1 (hk.trans_lt hi))
      (small h.1.2 (hk.trans_lt hi))).trans_lt (by decide)
  rw [hm]
  refine ⟨?_, (hcost i hi).trans_lt (by decide)⟩
  change _ = weight c t * (slot (high c t j) i - slot (low c t j) i)
  rw [he,Nat.add_sub_cancel_left]

theorem dominates_sound {c : Bool} {q t j i : ℕ} (hq : q < count c)
    (ht : t < count c) (hj : j < levels c) (hi : i < 39)
    (hd : dominates c q t = true) : gain c t j i ≤ gain c q j i := by
  have h := validPair hq ht hj hd
  simp only [pairTest,Bool.and_eq_true,decide_eq_true_eq] at h
  rw [← (amount_eq ht hj hi).1, ← (amount_eq hq hj hi).1]
  have he : slot (amount c t j + (amount c q j - amount c t j)) i =
      slot (amount c t j) i + slot (amount c q j - amount c t j) i := by
    apply slot_add
    intro k hk
    exact (Nat.add_le_add (amount_eq ht hj (hk.trans_lt hi)).2.le
      (small h.2 (hk.trans_lt hi))).trans_lt (by decide)
  rw [Nat.add_sub_of_le h.1] at he
  rw [he]
  exact Nat.le_add_right _ _

/-- Retaining one dominating representative for each active type preserves
all upper bounds and therefore the maximum, simultaneously for all lanes. -/
theorem retain_iff {c : Bool} {j i : ℕ} (hj : j < levels c) (hi : i < 39)
    (active keep : List ℕ)
    (valid : ∀ t ∈ active, t < count c)
    (sub : ∀ q ∈ keep, q ∈ active)
    (cover : ∀ t ∈ active, ∃ q ∈ keep, q = t ∨ dominates c q t = true)
    (cap : ℕ) :
    (∀ t ∈ active, gain c t j i ≤ cap) ↔ (∀ q ∈ keep, gain c q j i ≤ cap) := by
  refine ⟨fun h q hq => h q (sub q hq), ?_⟩
  intro h t ht
  obtain ⟨q,hq,he|hd⟩ := cover t ht
  · exact he ▸ h q hq
  · exact (dominates_sound (valid q (sub q hq)) (valid t ht) hj hi hd).trans (h q hq)

end OddCoverEnvelope23
#print axioms OddCoverEnvelope23.dominates_sound
#print axioms OddCoverEnvelope23.retain_iff
