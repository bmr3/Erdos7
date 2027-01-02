import Init

/-! A common mark can be checked sparsely against independent maxima.
The input is the list of layers for a single fixed mark in a single branch.
The eight projection maxima may be supplied as any finite list with positive
total multiplicity. The minimum number of selected layers admits a separate
dual check using only a threshold and a sum of positive parts. -/
namespace OddCoverSparse24

def up (x d : Nat) : Nat := (x+d-1)/d

theorem up_le {x d m : Nat} (hd : 0 < d) :
    up x d ≤ m ↔ x ≤ m*d := by
  unfold up
  rw [Nat.div_le_iff_le_mul hd]
  omega

abbrev Term := Nat × Nat

def weight (t : List Term) : Nat := (t.map Prod.fst).sum
def price (t : List Term) : Nat := (t.map fun a => a.1 * a.2).sum

theorem price_le {t : List Term} {M : Nat} (h : ∀ x ∈ t, x.2 ≤ M) :
    price t ≤ weight t * M := by
  induction t with
  | nil => simp [weight,price]
  | cons x xs ih =>
    have hx := Nat.mul_le_mul_left x.1 (h x (by simp))
    have ht := ih (fun y hy => h y (by simp [hy]))
    simp only [weight,price,List.map_cons,List.sum_cons,Nat.add_mul] at ht ⊢
    exact Nat.add_le_add hx ht

structure Layer where
  den : Nat
  peak : Nat
  offers : List Term
  keep : Bool

def Layer.Valid (l : Layer) : Prop :=
  0 < l.den ∧ 0 < weight l.offers ∧ ∀ x ∈ l.offers, x.2 ≤ l.peak
def Layer.common (l : Layer) : Nat := up (price l.offers) (weight l.offers * l.den)
def Layer.free (l : Layer) : Nat := up l.peak l.den
def Layer.gain (l : Layer) : Nat := l.free - l.common
def Layer.credit (l : Layer) : Nat := if l.keep then l.gain else 0

theorem Layer.bound {l : Layer} (h : l.Valid) : l.common ≤ l.free := by
  have hm : l.peak ≤ l.free*l.den := (up_le h.1).mp (Nat.le_refl _)
  apply (up_le (Nat.mul_pos h.2.1 h.1)).mpr
  refine Nat.le_trans (price_le h.2.2) ?_
  rw [← Nat.mul_assoc, Nat.mul_comm l.free, Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ hm

def total (ls : List Layer) (f : Layer → Nat) := (ls.map f).sum

theorem bill_credit (ls : List Layer) (h : ∀ l ∈ ls, l.Valid) :
    total ls Layer.common + total ls Layer.credit ≤ total ls Layer.free := by
  induction ls with
  | nil => simp [total]
  | cons a t ih =>
      have ha := Layer.bound (h a (by simp))
      have ax : a.common + a.credit ≤ a.free := by
        unfold Layer.credit Layer.gain
        split <;> omega
      have hx := ih (fun x hx => h x (by simp [hx]))
      simp only [total,List.map_cons,List.sum_cons] at hx ⊢
      omega

def deficit (ls : List Layer) (budget : Nat) := total ls Layer.free - budget

theorem sparse (ls : List Layer) (h : ∀ l ∈ ls, l.Valid) {budget : Nat}
    (paid : deficit ls budget ≤ total ls Layer.credit) :
    total ls Layer.common ≤ budget := by
  have hx := bill_credit ls h
  unfold deficit at paid
  omega

def count (ls : List Layer) := total ls (fun l => l.keep.toNat)
def excess (ls : List Layer) (t : Nat) := total ls (fun l => l.gain - t)

/-- A dual certificate on the number of coupled layers, valid before sorting. -/
theorem threshold (ls : List Layer) (t : Nat) :
    total ls Layer.credit ≤ count ls * t + excess ls t := by
  induction ls with
  | nil => simp [total,count,excess]
  | cons a xs ih =>
      simp only [count,excess,total,List.map_cons,List.sum_cons,Nat.add_mul] at ih ⊢
      have hx : a.credit ≤ a.keep.toNat * t + (a.gain - t) := by
        unfold Layer.credit
        cases a.keep <;> simp <;> omega
      omega

/-- If a selected mask passes the savings test then every comparably
successful mask has at least k layers whenever this threshold test passes.
The excess, deficit and validity do not depend on the choice of keep bits. -/
theorem necessary (ls : List Layer) (budget t k : Nat)
    (paid : deficit ls budget ≤ total ls Layer.credit)
    (dual : (k-1)*t + excess ls t < deficit ls budget) : k ≤ count ls := by
  have ht := threshold ls t
  by_cases h : k ≤ count ls
  · exact h
  have hc := Nat.mul_le_mul_right t (show count ls ≤ k - 1 by omega)
  omega

end OddCoverSparse24
#print axioms OddCoverSparse24.sparse
#print axioms OddCoverSparse24.necessary
