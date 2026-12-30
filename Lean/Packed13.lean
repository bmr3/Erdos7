import Reserve13
/-! Exact integer identity for the ordinary rows. The 140 entries of a
5 by 28 array use base 2^80. The output is a packed equality, not yet the
scalar projections in Valid. -/
namespace OddCoverReserve
open OddCoverWords
set_option maxHeartbeats 2000000

def unit (j : Nat) : Nat := 1 <<< (80*j)
def ones (a b : Nat) : Nat := (unit (a*b)-1)/(unit a-1)

def planeDigit (z : Nat) : Nat := (z >>> 48) &&& (ones 1 140 * 4294967295)

def factor (e : Entry) (s : Nat) : Nat :=
  let t := cell e.shape s
  let h := (if t.1 == e.first/28 then 4 else 6)
  let base := 20 - (if t.2.1 == (e.first/7)%4 then 4 else 0) -
                     (if t.2.2 == e.first%7 then 4 else 0)
  let hor := h * ones 28 5 - unit (28*t.1)
  let ver := base * ones 1 28 - ones 1 7 * unit (7*t.2.1) - ones 7 4 * unit t.2.2
  hor * ver

def packedMass (e : Entry) : Nat → Nat
  | 0 => 0
  | s+1 => packedMass e s + factor e s * e.weight s

def compact (e : Entry) (z : Nat) : Bool :=
  e.h == 17 && e.l == 17 && e.extra == 280 &&
  decide (e.shape < 6) && decide (e.xi7 < 280) && decide (e.first < 140) &&
  checkWeights e (size e.shape) &&
  (packedMass e (size e.shape) == planeDigit z + 105000 * ones 1 140)

def batch : List Entry → List Nat → Bool
  | [], [] => true
  | e::es, z::zs => compact e z && batch es zs
  | _, _ => false

theorem batch_append {es fs : List Entry} {zs ws : List Nat}
    (h : batch es zs = true) (k : batch fs ws = true) :
    batch (es ++ fs) (zs ++ ws) = true := by
  induction es generalizing zs with
  | nil => cases zs <;> simp_all [batch]
  | cons e es ih =>
    cases zs with
    | nil => simp [batch] at h
    | cons z zs =>
      simp only [batch, Bool.and_eq_true] at h
      simp only [List.cons_append,batch, Bool.and_eq_true]
      exact ⟨h.1, ih h.2⟩

theorem batch_sound {es : List Entry} {zs : List Nat} (h : batch es zs = true) :
    ∀ (i : Nat) e, es[i]? = some e → ∃ z, zs[i]? = some z ∧ z ∈ zs ∧
      e.h = 17 ∧ e.l = 17 ∧ e.extra = 280 ∧ e.shape < 6 ∧ e.xi7 < 280 ∧ e.first < 140 ∧
      (∀ s, s < size e.shape → e.weight s ≤ 1000) ∧
      packedMass e (size e.shape) = planeDigit z + 105000 * ones 1 140 := by
  induction es generalizing zs with
  | nil => simp
  | cons e es ih =>
    cases zs with
    | nil => simp [batch] at h
    | cons z zs =>
      simp only [batch,Bool.and_eq_true] at h
      intro i a ha
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
        subst a
        have k := h.1
        simp only [compact, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at k
        exact ⟨z,rfl,List.mem_cons_self,k.1.1.1.1.1.1.1,k.1.1.1.1.1.1.2,k.1.1.1.1.1.2,
          k.1.1.1.1.2,k.1.1.1.2,k.1.1.2,weights_sound k.1.2,k.2⟩
      | succ i =>
        obtain ⟨b,hb,hmem,hv⟩ := ih h.2 i a (by simpa using ha)
        exact ⟨b,by simpa using hb,List.mem_cons_of_mem z hmem,hv⟩
end OddCoverReserve
#print axioms OddCoverReserve.batch_sound
