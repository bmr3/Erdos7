import Perms16

/-! Joint action on the two vertex coordinates determined by columns.
A type records which nonzero columns have identical mass profiles. -/
namespace OddCoverCols20
open Finset OddCoverLive OddCoverShape OddCoverMixed
open scoped Classical
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option Elab.async false

/-- 0 is trivial, 1 interchanges 2 and 3, 2 interchanges 1 and 2,
3 interchanges 1 and 3, and 4 permits all six permutations. -/
def classify (a b c : Bool) : Fin 5 :=
  if a then if b then 4 else 2 else if b then 3 else if c then 1 else 0

def permit (m : Fin 5) (k : Fin 6) : Bool :=
  k == 0 || m == 4 || (m == 1 && k == 1) || (m == 2 && k == 2) || (m == 3 && k == 5)

private def label (m : Fin 5) (j : Col) : Col :=
  if j = 2 ∧ (m = 2 ∨ m = 4) then 1 else
  if j = 3 ∧ (m = 3 ∨ m = 4) then 1 else
  if j = 3 ∧ m = 1 then 2 else j

private theorem stable : ∀ m k, permit m k = true → ∀ j, label m (colAction 0 k j) = label m j := by
  decide +kernel

private theorem same (z : Col → ℕ) {a b c : Bool}
    (ha : a = true → z 1 = z 2) (hb : b = true → z 1 = z 3)
    (hc : c = true → z 2 = z 3) (j : Col) :
    z (label (classify a b c) j) = z j := by
  simp only [label]
  split
  · next h =>
    have ht : ∀ p q r, (classify p q r = 2 ∨ classify p q r = 4) → p = true :=
      by decide +kernel
    rw [h.1,ha (ht _ _ _ h.2)]
  split
  · next h =>
    have ht : ∀ p q r, (classify p q r = 3 ∨ classify p q r = 4) → q = true :=
      by decide +kernel
    rw [h.1,hb (ht _ _ _ h.2)]
  split
  · next h =>
    have ht : ∀ p q r, classify p q r = 1 → r = true := by decide +kernel
    rw [h.1,hc (ht _ _ _ h.2)]
  rfl

theorem preserves (z : Col → ℕ) {a b c : Bool}
    (ha : a = true → z 1 = z 2) (hb : b = true → z 1 = z 3)
    (hc : c = true → z 2 = z 3) {k : Fin 6} (hk : permit (classify a b c) k = true)
    (j : Col) : z (colAction 0 k j) = z j := by
  rw [← same z ha hb hc (colAction 0 k j),stable _ _ hk,same z ha hb hc j]

def act (b : Fin 2) (k : Fin 6) (y : VertY) : VertY :=
  (colAction 0 k y.1,blockAction b 0 k y.2)

def rank (y : VertY) := 7 * y.1.val + y.2.val

def domain : List VertY :=
  (List.finRange 4).flatMap fun x => (List.finRange 7).map fun y => (x,y)

def mask (b : Fin 2) (m : Fin 5) : ℕ :=
  if b = 0 then ![0xfffffff,0x1fddbb,0xba03fdd,0xeffbb,0x1d99] m
  else ![0xfffffff,0x1fdbb7,0xb603fdb,0xdffb7,0x1b93] m

def reps (b : Fin 2) (m : Fin 5) : List VertY :=
  domain.filter fun y => (mask b m).testBit (rank y)

theorem codes_spec : ∀ b m,
    (reps b m).map rank = (List.range 28).filter (mask b m).testBit := by
  decide +kernel

theorem domain_mem : ∀ y, y ∈ domain := by decide +kernel

theorem mem_reps (b : Fin 2) (m : Fin 5) (y : VertY) :
    y ∈ reps b m ↔ (mask b m).testBit (rank y) = true :=
  List.mem_filter.trans (and_iff_right (domain_mem y))

private theorem minimal_bit : ∀ b m y, (mask b m).testBit (rank y) = true ↔
    ∀ k, permit m k = true → rank y ≤ rank (act b k y) := by decide +kernel

theorem minimal (b : Fin 2) (m : Fin 5) (y : VertY) :
    y ∈ reps b m ↔ ∀ k, permit m k = true → rank y ≤ rank (act b k y) :=
  (mem_reps b m y).trans (minimal_bit b m y)

theorem reps_nodup (b : Fin 2) (m : Fin 5) : (reps b m).Nodup :=
  (show domain.Nodup by decide +kernel).filter _

def which (b : Fin 2) (m : Fin 5) (y : VertY) : Fin 6 :=
  ((List.finRange 6).find? (fun k =>
    permit m k && (mask b m).testBit (rank (act b k y)))).getD 0

private theorem which_bit : ∀ b m y, permit m (which b m y) = true ∧
    (mask b m).testBit (rank (act b (which b m y) y)) = true := by decide +kernel

theorem covers (b : Fin 2) (m : Fin 5) (y : VertY) :
    permit m (which b m y) = true ∧ act b (which b m y) y ∈ reps b m := by
  rw [mem_reps]
  exact which_bit b m y

theorem block_ok : ∀ b k (e : Fin 2) (j : Col), (e,j) ≠ (b,0) →
    blockNumber b (e,colAction 0 k j) = blockAction b 0 k (blockNumber b (e,j)) := by
  decide +kernel

end
end OddCoverCols20
#print axioms OddCoverCols20.covers
#print axioms OddCoverCols20.preserves
