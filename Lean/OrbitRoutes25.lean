import Packed24
import PermCert25

namespace OddCoverReplay25
open OddCoverReplay24 OddCoverSymmetry25
noncomputable section
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
set_option Elab.async false

abbrev Move := Nat × Nat × Nat
abbrev TableOfEntries := List (List Entry)
variable (C : TableOfEntries)
def pick (i : Nat) : Option Entry :=
  (C[i/120]?).bind fun xs => xs[i%120]?

theorem pick_mem {i : Nat} {a : Entry} (h : pick C i = some a) :
    ∃ xs ∈ C, a ∈ xs := by
  unfold pick at h
  cases h1 : C[i/120]? with
  | none => simp [h1] at h
  | some xs =>
    rw [h1,Option.bind_some] at h
    exact ⟨xs, List.mem_of_getElem? h1, List.mem_of_getElem? h⟩

def validRoute (e : Entry) (r : Move) : Bool :=
  match pick C r.2.1 with
  | none => false
  | some y => (e.tag == y.tag) && (e.g == y.g) &&
      decide (allowance y.tag y.g y.aux ≤ allowance e.tag e.g r.1) && passes e.g r.1 y.key r.2.2

def Replacement (e : Entry) (j : Nat) : Prop :=
  ∃ xs ∈ C, ∃ y ∈ xs, e.tag = y.tag ∧ e.g = y.g ∧
    allowance y.tag y.g y.aux ≤ allowance e.tag e.g j ∧ Related e.g j y.key

theorem validRoute_sound {e : Entry} {r : Move} (h : validRoute C e r = true) :
    Replacement C e r.1 := by
  unfold validRoute at h
  cases he : pick C r.2.1 with
  | none => simp [he] at h
  | some y =>
    simp only [he, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨xs,hx,hy⟩ := pick_mem C he
    exact ⟨xs,hx,y,hy,h.1.1.1,h.1.1.2,h.1.2,passes_sound h.2⟩

def positions : List Move → Nat
  | [] => 0
  | r::rs => (W <<< (64*r.1)) ||| positions rs

theorem off (i j : Nat) (hne : i ≠ j) : digit (W <<< (64*j)) i = 0 := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [bit,Nat.testBit_shiftLeft,Nat.zero_testBit]
  by_cases hk : k < 64
  · by_cases h : 64*j ≤ 64*i+k
    · have h1 : 64 ≤ 64*i+k-64*j := by omega
      have h2 := Nat.testBit_lt_two_pow (x := W) (i := 64*i+k-64*j)
        (Nat.lt_of_lt_of_le (by decide : W < 2^64) (Nat.pow_le_pow_right (by decide) h1))
      simp [h2]
    · simp [h]
  · simp [hk]

theorem hasRoute (rs : List Move) (i : Nat) (h : digit (positions rs) i ≠ 0) :
    ∃ r ∈ rs, r.1 = i := by
  induction rs with
  | nil => simp [positions,digit] at h
  | cons r rs ih =>
    by_cases he : i = r.1
    · exact ⟨r,List.mem_cons_self,he.symm⟩
    · rw [positions,dor,off _ _ he,Nat.zero_or] at h
      obtain ⟨q,hq,heq⟩ := ih h
      exact ⟨q,List.mem_cons_of_mem _ hq,heq⟩

def linked (xs : List Entry) (routes : List (List Move)) : Bool :=
  match xs,routes with
  | [],[] => true
  | a::b::ys,rs::tail =>
    (a.key == 0) && (b.key == 1) && (a.tag == b.tag) && (a.g == b.g) &&
    (a.aux == positions rs) && (b.aux == a.aux) &&
    rs.all (validRoute C a) && linked ys tail
  | _,_ => false

theorem check_sound (xs : List Entry) (rs : List (List Move)) (h : linked C xs rs = true) :
    ∀ e ∈ xs, ∀ j, digit e.aux j ≠ 0 → Replacement C e j := by
  match xs,rs with
  | [],_ => simp
  | [_],_ => simp [linked] at h
  | _::_::_,[] => simp [linked] at h
  | a::b::ys,r::tail =>
    simp only [linked,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at h
    have x : ∀ j, digit a.aux j ≠ 0 → Replacement C a j := by
      intro j hj
      rw [h.1.1.1.2] at hj
      obtain ⟨q,hq,hj'⟩ := hasRoute r j hj
      exact hj' ▸ validRoute_sound C (h.1.2 q hq)
    intro e he j hj
    rcases List.mem_cons.mp he with ha|he
    · exact ha.symm ▸ x j (ha ▸ hj)
    rcases List.mem_cons.mp he with hb|he
    · subst e
      rw [h.1.1.2] at hj
      unfold Replacement
      rw [← h.1.1.1.1.2, ← h.1.1.1.1.1.2]
      exact x j hj
    exact check_sound ys tail h.2 e he j hj
termination_by xs.length

def GeometricBlock (xs : List Entry) : Prop := ∀ e ∈ xs, ∀ j, digit e.aux j ≠ 0 → Replacement C e j
theorem addGeometric {C : TableOfEntries} {xs : List Entry} {ys : List (List Entry)}
    (a : GeometricBlock C xs) (b : ∀ z ∈ ys, GeometricBlock C z) :
    ∀ z ∈ xs::ys, GeometricBlock C z := by
  intro z hz
  rcases List.mem_cons.mp hz with e|h
  · exact e.symm ▸ a
  · exact b z h

end
end OddCoverReplay25
#print axioms OddCoverReplay25.check_sound
