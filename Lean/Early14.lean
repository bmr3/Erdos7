import EarlyData14
import EarlyRows12
import Branch13

/-! The mid stage selects the displayed *ratio* separately in each column.
The witness for the first position need only reproduce the denominator.
There is no assertion here about the numerator or maximality of the ratio. -/
namespace OddCoverReserve
open OddCoverTerminal OddCoverWords
set_option maxRecDepth 16000
set_option maxHeartbeats 20000000
set_option Elab.async false

def firstAt (c : Nat) (mode : Bool) (v : Nat) : Nat :=
  if mode then ((firstWords[c]?.getD 0) >>> (8*v)) % 256 else v

def firstEntry (c q : Nat) : Entry := ⟨c,280,q,17,17,280,fullBits⟩
def scale (mode : Bool) : Nat := if mode then 75 else 1
def firstSlot (c : Nat) (mode : Bool) :=
  ([8,10,4,2,0,6][c]?.getD 0) + if mode then 1 else 0

def firstCheck (c : Nat) (mode : Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n+1, z =>
    let q := firstAt c mode (139-n)
    let e := firstEntry c q
    decide (q < 140) &&
      (scale mode * mass e (139-n) (size c) == scale mode * 105000 + funds z) &&
      firstCheck c mode n (nextWord z)

def firstRow (mode : Bool) (c : Nat) : Bool :=
  match EarlyRows12.data[firstSlot c mode]? with
  | some z => firstCheck c mode 140 z
  | none => false

theorem firstOk (mode : Bool) : scan (firstRow mode) 6 = true := by
  cases mode <;> decide +kernel

theorem firstCheck_sound {c n z : Nat} {m : Bool} (h : firstCheck c m n z = true)
    (hn : n ≤ 140) {i : Nat} (hi : i < n) :
    let v := 140-n+i
    let q := firstAt c m v
    q < 140 ∧ scale m * mass (firstEntry c q) v (size c) =
      scale m * 105000 + funds (readAt i z) := by
  induction n generalizing i z with
  | zero => omega
  | succ n ih =>
    simp only [firstCheck, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    cases i with
    | zero =>
      rw [show 140-(n+1)+0 = 139-n by omega]
      exact h.1
    | succ i =>
      rw [show 140-(n+1)+(i+1) = 140-n+i by omega]
      exact ih h.2 (by omega) (by omega)

theorem first_weight (c q s : Nat) (hs : s < size c) : (firstEntry c q).weight s = 1000 := by
  have hw : scan (fun j => (firstEntry 0 0).weight j == 1000) 17 = true := by decide +kernel
  have hu : s < 17 := by unfold size at hs; split at hs <;> omega
  exact eq_of_beq (scanned hw s hu)

theorem early_assignment (c : Fin 6) (m : Bool) :
    ∃ z, EarlyRows12.data[firstSlot c.val m]? = some z ∧ z ∈ EarlyRows12.data ∧
      ∀ v : Fin 140,
        let q := firstAt c.val m v.val
        q < 140 ∧ (m = false → q = v.val) ∧
        scale m * mass (firstEntry c.val q) v.val (size c.val) =
          scale m * 105000 + funds (readAt v.val z) ∧
        120000 * bill (readAt v.val z) < 1000000000 * funds (readAt v.val z) := by
  have h := scanned (firstOk m) c.val c.isLt
  unfold firstRow at h
  split at h
  next z hz =>
    have hm := List.mem_of_getElem? hz
    refine ⟨z,hz,hm, fun v => ?_⟩
    have hs := firstCheck_sound h (Nat.le_refl 140) v.isLt
    simp only [Nat.sub_self,Nat.zero_add] at hs
    exact ⟨hs.1,fun h0 => by subst m; rfl,hs.2,
      checked (List.all_eq_true.mp EarlyRows12.valid _ hm) v.isLt⟩
  next => contradiction

end OddCoverReserve
#print axioms OddCoverReserve.first_weight
#print axioms OddCoverReserve.early_assignment
