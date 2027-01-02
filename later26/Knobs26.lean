import TailInputs26
namespace OddCoverTail26
open OddCoverReserve OddCoverTotals25 OddCoverPacked
set_option maxHeartbeats 30000000
set_option maxRecDepth 40000
set_option Elab.async false

def book (t : ℕ) (a : Bool) (i : Fin 16) : ℕ × ℕ :=
  if t < 128 then lightBook t a i
  else if t == 128 + 6*a.toNat + i.val && i.val < 6 then
    residualBook (a,⟨i.val%6,Nat.mod_lt _ (by decide)⟩)
  else (0,0)

def coefficient (t : ℕ) (k : Fin 3) (a : Bool) (i : Fin 16) : ℕ :=
  let q := book t a i
  let d := 7*(5-k.val)
  let w := if a then 6 else d-6
  up (1000000000 * q.1 * w * denominator k)
    ((q.2+1) * d * (denominator k - numerator k))

def laneMass (k : Fin 3) (t : ℕ) :=
  ((List.finRange 16).map fun i => coefficient t k false i + coefficient t k true i).sum

def slope (k : Fin 3) :=
  firstRate false k + firstRate true k +
    (OddCoverSum21.tags.map fun tag => laneMass k tag.1).sum

def total : Fin 3 → ℕ := ![1280246925,1377820778,1541158670]

theorem slope_ok : ∀ k : Fin 3, slope k = total k := by decide +kernel

def values := [374949,723345,1142742,378247,729707,1152794]
theorem slots_ok : values.all (fun t => (List.range 140).all fun v =>
    slot (clean (fill t)) v == t) = true := by decide +kernel

def used (e : Entry) (k : Fin 3) :=
  (List.range (size e.shape)).any fun z => e.w z k.val != 0

def totalMass (e : Entry) (m : Fin 3 → ℕ) :=
  ((List.finRange 3).map fun k => if used e k then m k else 0).sum

def tail (e : Entry) := tailBill (size e.shape) 12 9 (totalMass e slope)
def cheapTail (e : Entry) := tailBill (size e.shape) 12 9 (totalMass e total)

theorem tail_eq : tail = cheapTail := by
  unfold tail cheapTail;rw [funext slope_ok]

def driver (leaf : Bool) (e : Entry) :=
  if leaf then (((e.xi7*18 + e.h)*18 + e.l)*281 + e.extra)*280
  else (e.shape*280+e.xi7)*140 + e.first

def linked (leaf : Bool) (e : Entry) (r : Certificate) :=
  let t := cheapTail e
  r.key == driver leaf e && values.contains t &&
    r.parts[40]? == some (fill t)

def Good (leaf : Bool) (e : Entry) (r : Certificate) :=
  r.key = driver leaf e ∧ ∀ v < 140,
    slot (clean ((r.parts[40]?).getD 0)) v = tail e

theorem linked_good {leaf : Bool} {e : Entry} {r : Certificate}
    (h : linked leaf e r = true) : Good leaf e r := by
  simp only [linked,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at h
  refine ⟨h.1.1,fun v hv => ?_⟩
  rw [h.2,Option.getD_some,tail_eq]
  exact eq_of_beq (List.all_eq_true.mp (List.all_eq_true.mp slots_ok _ h.1.2) v
    (List.mem_range.mpr hv))

end OddCoverTail26
#print axioms OddCoverTail26.slope_ok
#print axioms OddCoverTail26.linked_good
