import Vector17

/-! Lane-wise inequalities for 41 tariff bounds and a tail, including
the charge after discount. Geometric majorization is a separate obligation.
The carry lemmas below specialize the arithmetic from Packed24 to the
actual slots of Packed17 and 40-bit unsigned inputs. -/
namespace OddCoverTotals25
open OddCoverPacked
set_option maxRecDepth 24000
set_option maxHeartbeats 8000000
set_option Elab.async false

abbrev W : Nat := 1099511627775
def top (x i : Nat) := x / B^i

theorem slot_top (x i : Nat) : slot x i = top x i % B := by
  simp only [slot,top,Nat.shiftRight_eq_div_pow,Nat.pow_mul]

theorem split (x i : Nat) : top x i = slot x i + B * top x (i+1) := by
  rw [slot_top]
  simp only [top,Nat.pow_succ,← Nat.div_div_eq_div_mul,Nat.mod_add_div]

theorem next_top (x i : Nat) : top x (i+1) = top x i / B := by
  simp only [top,Nat.pow_succ,Nat.div_div_eq_div_mul]

theorem slot_add {x y i : Nat} (h : ∀ t ≤ i, slot x t + slot y t < B) :
    slot (x+y) i = slot x i + slot y i := by
  have hq (j : Nat) (hj : j ≤ i) : top (x+y) j = top x j + top y j := by
    induction j with
    | zero => simp [top]
    | succ j ih =>
      rw [next_top,ih (by omega),split x j,split y j,
        show slot x j + B*top x (j+1) + (slot y j+B*top y (j+1)) =
          slot x j + slot y j + B*(top x (j+1)+top y (j+1)) by unfold B; omega,
        Nat.add_mul_div_left _ _ (by decide : 0 < B),Nat.div_eq_of_lt (h j (by omega)),Nat.zero_add]
  rw [slot_top,hq i (by omega),split x i,split y i,
    show slot x i + B*top x (i+1) + (slot y i+B*top y (i+1)) =
      slot x i + slot y i + B*(top x (i+1)+top y (i+1)) by unfold B; omega,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (h i (by omega))]

theorem bit (x i j : Nat) : (slot x i).testBit j =
    (decide (j < 64) && x.testBit (64*i+j)) := by
  rw [slot,show B=2^64 by decide,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]

theorem da (x y i : Nat) : slot (x &&& y) i = slot x i &&& slot y i := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and,bit,bit,bit,Nat.testBit_and]
  cases decide (j<64) <;> simp

def ones (n : Nat) := (B^n-1)/(B-1)
def clean (x : Nat) := x &&& (ones 140 * W)
theorem mask_slots : ∀ i : Fin 140, slot (ones 140 * W) i.val = W := by decide +kernel
theorem clean_ok (x i : Nat) (hi : i < 140) : slot (clean x) i ≤ W := by
  have h := mask_slots ⟨i,hi⟩
  change slot (ones 140 * W) i = W at h
  rw [clean,da,h]
  exact Nat.and_le_right

def bill (xs : List Nat) (i : Nat) := (xs.map fun x => slot (clean x) i).sum
theorem sum_ok (xs : List Nat) (hx : xs.length ≤ 41) (i : Nat) (hi : i < 140) :
    slot (xs.map clean).sum i = bill xs i ∧ bill xs i ≤ xs.length * W := by
  induction xs generalizing i with
  | nil => simp [bill,slot]
  | cons x xs ih =>
    rw [List.length_cons] at hx
    have hh (j : Nat) (hj : j < 140) := ih (by omega) j hj
    have hc (j : Nat) (hj : j ≤ i) : slot (clean x) j + slot (xs.map clean).sum j < B := by
      have hs := hh j (by omega)
      have hk := clean_ok x j (by omega)
      unfold W B at *
      omega
    have hs := hh i hi
    have hk := clean_ok x i hi
    simp only [List.map_cons,List.sum_cons,slot_add hc,List.length_cons,bill] at *
    unfold W at *
    omega

abbrev L : Nat := 4503599627370496

theorem times {z : Nat} (hz : ∀ i < 140, slot z i ≤ L) (n : Nat) (hn : n ≤ 7)
    (i : Nat) (hi : i < 140) :
    slot (n*z) i = n * slot z i ∧ slot (n*z) i ≤ n*L := by
  induction n generalizing i with
  | zero => simp [slot]
  | succ n ih =>
    have carry (t : Nat) (ht : t ≤ i) : slot (n*z) t + slot z t < B := by
      have h := (ih (by omega) t (by omega)).2
      have h' := hz t (by omega)
      unfold L B at *
      omega
    rw [Nat.succ_mul,slot_add carry,(ih (by omega) i hi).1,← Nat.succ_mul]
    exact ⟨rfl,Nat.mul_le_mul_left _ (hz i hi)⟩

theorem clean_times (z n : Nat) (hn : n ≤ 7) (i : Nat) (hi : i < 140) :
    slot (n*clean z) i = n * slot (clean z) i ∧ slot (n*clean z) i ≤ n*L :=
  times (fun j hj => Nat.le_trans (clean_ok z j hj) (by decide)) n hn i hi

structure Certificate where
  key : Nat
  peak : Nat
  parts : List Nat
  columns : List (Nat × Option Nat)

def amount (r : Certificate) (v : Nat) := bill r.parts v
def high (r : Certificate) (v : Nat) := slot (clean r.peak) v
def charge (r : Certificate) (p : Nat × Option Nat) (v : Nat) :=
  slot (clean (p.2.getD r.peak)) v
def limit (p : Nat × Option Nat) (v : Nat) := slot (OddCoverVectors.cost p.1) v

def fixedPart (r : Certificate) := 7 * (r.parts.map clean).sum + clean r.peak
def validLine (r : Certificate) (p : Nat × Option Nat) : Bool :=
  let c := OddCoverVectors.cost p.1
  let x := fixedPart r + 6 * clean (p.2.getD r.peak)
  let y := 7 * clean c
  (clean c == c) && (clean (y-x) + x == y)

def valid (r : Certificate) : Bool :=
  (r.parts.length == 41) && r.columns.all (validLine r)

def Paid (r : Certificate) := r.parts.length = 41 ∧
  ∀ p ∈ r.columns, ∀ v < 140, 7 * amount r v + high r v + 6 * charge r p v ≤ 7 * limit p v

theorem valid_paid (r : Certificate) (h : valid r = true) : Paid r := by
  simp only [valid,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at h
  refine ⟨h.1,?_⟩
  intro p hp v hv
  have e := h.2 p hp
  simp only [validLine,Bool.and_eq_true,beq_iff_eq] at e
  let s := (r.parts.map clean).sum
  let m := p.2.getD r.peak
  let c := OddCoverVectors.cost p.1
  let x := fixedPart r + 6 * clean m
  let y := 7 * clean c
  have ec : clean c = c := e.1
  have eq : clean (y-x) + x = y := e.2
  have hs (j : Nat) (hj : j < 140) : slot s j ≤ L := by
    rw [show slot s j = bill r.parts j from (sum_ok r.parts (Nat.le_of_eq h.1) j hj).1]
    have a := (sum_ok r.parts (Nat.le_of_eq h.1) j hj).2
    rw [h.1] at a
    exact Nat.le_trans a (by decide)
  have hb (j : Nat) (hj : j < 140) : slot (7*s) j + slot (clean r.peak) j < B := by
    have ht := (times hs 7 (by decide) j hj).2
    have hu := clean_ok r.peak j hj
    unfold L W B at *
    omega
  have hf (j : Nat) (hj : j < 140) :
      slot (fixedPart r) j = 7 * amount r j + high r j ∧ slot (fixedPart r) j ≤ 8*L := by
    change slot (7*s + clean r.peak) j = _ ∧ slot (7*s + clean r.peak) j ≤ _
    rw [slot_add (fun t ht => hb t (by omega))]
    have ht := times hs 7 (by decide) j hj
    have hu := clean_ok r.peak j hj
    have hv' : slot s j = amount r j := (sum_ok r.parts (Nat.le_of_eq h.1) j hj).1
    unfold high L W at *
    omega
  have hx (j : Nat) (hj : j < 140) :
      slot x j = 7 * amount r j + high r j + 6 * charge r p j ∧ slot x j ≤ 14*L := by
    have hc (t : Nat) (ht : t ≤ j) : slot (fixedPart r) t + slot (6*clean m) t < B := by
      have h₁ := (hf t (by omega)).2
      have h₂ := (clean_times m 6 (by decide) t (by omega)).2
      unfold L B at *
      omega
    unfold x
    rw [slot_add hc]
    have h₁ := hf j hj
    have h₂ := clean_times m 6 (by decide) j hj
    change _ = _ + 6 * slot (clean m) j ∧ _
    omega
  have hc (t : Nat) (ht : t ≤ v) : slot (clean (y-x)) t + slot x t < B := by
    have h₁ := clean_ok (y-x) t (by omega)
    have h₂ := (hx t (by omega)).2
    unfold W L B at *
    omega
  have hy : slot y v = 7 * limit p v := by
    unfold y
    rw [(clean_times c 7 (by decide) v hv).1,ec]
    rfl
  rw [← eq,slot_add hc,(hx v hv).1] at hy
  exact hy ▸ Nat.le_add_left _ _

def source (r : Certificate) : List (Nat × Nat) :=
  r.columns.zipIdx.map fun ⟨p,k⟩ => (r.key+k,p.1)

def target (a : OddCoverVectors.Entry) := (a.info.key,a.packed)

theorem allPaid (xs : List Certificate) (h : xs.all valid = true) :
    ∀ r ∈ xs, Paid r :=
  fun r hr => valid_paid r (List.all_eq_true.mp h _ hr)

theorem locate {xs : List Certificate} {ys : List OddCoverVectors.Entry}
    (same : xs.flatMap source = ys.map target) {a : OddCoverVectors.Entry} (ha : a ∈ ys) :
    ∃ r ∈ xs, ∃ p ∈ r.columns, ∃ k, r.columns[k]? = some p ∧
      r.key + k = a.info.key ∧ p.1 = a.packed := by
  have h : target a ∈ xs.flatMap source := same.symm ▸ List.mem_map_of_mem ha
  obtain ⟨r,hr,hp⟩ := List.mem_flatMap.mp h
  obtain ⟨⟨p,k⟩,hm,he⟩ := List.mem_map.mp hp
  have hk := List.mem_zipIdx_iff_getElem?.mp hm
  simp only [target,Prod.mk.injEq] at he
  exact ⟨r,hr,p,List.mem_of_getElem? hk,k,hk,he⟩

theorem reduce (r : Certificate) (p : Nat × Option Nat) (h : Paid r)
    (hp : p ∈ r.columns) {v : Nat} (hv : v < 140)
    {A P Y : Nat} (hA : A ≤ amount r v) (hP : P ≤ high r v)
    (hY : Y ≤ charge r p v) (hYP : Y ≤ P) :
    A + P - 6*(P-Y)/7 ≤ limit p v := by
  have := h.2 p hp v hv
  omega

end OddCoverTotals25
#print axioms OddCoverTotals25.valid_paid
#print axioms OddCoverTotals25.locate
#print axioms OddCoverTotals25.reduce
