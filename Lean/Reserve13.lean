import Word12

/-!
The conditioned grid starts with the rows remaining after 3, 5 and 9.
First the 15-block is removed.  The missing position of 45 in that order
is 6, 7, 0, 1, 8 or 0 in the six shapes.  Shapes 2 to 4 lose the
three-row block.  Indices h,l = 17 and extra = 280 mean that a mark has
not been observed for the geometric correction or the discount.
-/

namespace OddCoverReserve
open OddCoverWords
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

structure Entry where
  shape : Nat
  xi7 : Nat
  first : Nat
  h : Nat
  l : Nat
  extra : Nat
  bits : Nat

def large (c : Nat) := c == 2 || c == 3 || c == 4
def size (c : Nat) : Nat := if large c then 16 else 17
def hole (c : Nat) : Nat :=
  if c == 0 then 6 else if c == 1 then 7 else if c == 3 then 1 else if c == 4 then 8 else 0

def cell (c s : Nat) : Nat × Nat × Nat :=
  let i := if s < hole c then s else s+1
  if large c then
    if i < 8 then (i/4,i%4,i%4)
    else (2+(i-8)/3,1+(i-8)%3,4+(i-8)%3)
  else
    if i < 6 then (i/3,1+i%3,i%3)
    else (2+(i-6)/4,(i-6)%4,3+(i-6)%4)

def Entry.w (e : Entry) (s k : Nat) : Nat := (e.bits >>> (30*s + 10*k)) % 1024

def Entry.weight (e : Entry) (s : Nat) : Nat :=
  e.w s 0 + e.w s 1 + e.w s 2

def x (e : Entry) (v s : Nat) : Nat :=
  let r := (cell e.shape s).1
  (if r == e.first/28 then 2 else 0) + (if r == v/28 then 1 else 0) + (if e.h == s then 2 else 0)

def y (e : Entry) (v s : Nat) : Nat :=
  let t := (cell e.shape s).2
  (if t.1 == (e.first/7)%4 then 4 else 0) + (if t.2 == e.first%7 then 4 else 0) +
  (if t.1 == (v/7)%4 then 1 else 0) + (if t.2 == v%7 then 1 else 0) +
  (if e.l == s then 4 else 0)

/-- Each cell has area 120 in these units, and each weight has denominator 1000. -/
def mass (e : Entry) (v : Nat) : Nat → Nat
  | 0 => 0
  | s+1 => mass e v s + (6 - x e v s) * (20 - y e v s) * e.weight s

def penalty (e : Entry) : Nat :=
  if e.h == 17 then 105000 else if e.l == 17 then 65000 else 41000

def checkMass (e : Entry) : Nat → Nat → Bool
  | 0, _ => true
  | n+1, z => (mass e (139-n) (size e.shape) == penalty e + funds z) &&
      checkMass e n (nextWord z)

def checkWeights (e : Entry) : Nat → Bool
  | 0 => true
  | n+1 => decide (e.weight n ≤ 1000) && checkWeights e n

def verify : List Entry → List Nat → Bool
  | [], [] => true
  | e::es, z::zs => checkWeights e (size e.shape) && checkMass e 140 z && verify es zs
  | _, _ => false

def Valid (e : Entry) (z : Nat) : Prop :=
  (∀ s, s < size e.shape → e.w s 0 + e.w s 1 + e.w s 2 ≤ 1000) ∧
  (∀ i : Fin 140, mass e i.val (size e.shape) = penalty e + funds (readAt i.val z))

lemma weights_sound {e : Entry} {n : Nat} (h : checkWeights e n = true) :
    ∀ s, s < n → e.weight s ≤ 1000 := by
  induction n with
  | zero => exact fun s hs => by omega
  | succ n ih =>
    simp only [checkWeights, Bool.and_eq_true, decide_eq_true_eq] at h
    intro s hs
    by_cases k : s = n
    · exact k.symm ▸ h.1
    · exact ih h.2 s (by omega)

lemma mass_sound {e : Entry} {n z : Nat} (h : checkMass e n z = true) (hn : n ≤ 140)
    {i : Nat} (hi : i < n) :
    mass e (140-n+i) (size e.shape) = penalty e + funds (readAt i z) := by
  induction n generalizing i z with
  | zero => omega
  | succ n ih =>
    simp only [checkMass, Bool.and_eq_true, beq_iff_eq] at h
    cases i with
    | zero =>
      rw [show 140-(n+1)+0 = 139-n by omega]
      exact h.1
    | succ i =>
      rw [show 140-(n+1)+(i+1) = 140-n+i by omega]
      exact ih h.2 (by omega) (by omega)

lemma verified {es : List Entry} {zs : List Nat} (h : verify es zs = true) :
    ∀ (i : Nat) e, es[i]? = some e → ∃ z, zs[i]? = some z ∧ z ∈ zs ∧ Valid e z := by
  induction es generalizing zs with
  | nil => simp
  | cons e es ih =>
    cases zs with
    | nil => simp [verify] at h
    | cons z zs =>
      simp only [verify, Bool.and_eq_true] at h
      intro i a ha
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
        subst a
        refine ⟨z,rfl,List.mem_cons_self,weights_sound h.1.1,fun i => ?_⟩
        simpa only [Nat.sub_self,Nat.zero_add] using mass_sound h.1.2 (Nat.le_refl 140) i.isLt
      | succ i =>
        obtain ⟨b,hb,hmem,hv⟩ := ih h.2 i a (by simpa using ha)
        exact ⟨b,by simpa using hb,List.mem_cons_of_mem z hmem,hv⟩

end OddCoverReserve
#print axioms OddCoverReserve.verified

namespace OddCoverReserve
lemma verify_append {es fs : List Entry} {zs ws : List Nat}
    (h : verify es zs = true) (k : verify fs ws = true) :
    verify (es ++ fs) (zs ++ ws) = true := by
  induction es generalizing zs with
  | nil => cases zs <;> simp_all [verify]
  | cons e es ih =>
    cases zs with
    | nil => simp [verify] at h
    | cons z zs =>
      simp only [verify,Bool.and_eq_true] at h
      simp only [List.cons_append,verify, Bool.and_eq_true]
      exact ⟨h.1, ih h.2⟩

end OddCoverReserve
