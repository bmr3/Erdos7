import Counts24

namespace OddCoverReplay24
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
set_option Elab.async false

abbrev Route := Nat × Nat
def pick (i : Nat) : Option Entry :=
  (CommonData[i/120]?).bind fun xs => xs[i%120]?

theorem pick_mem {i : Nat} {a : Entry} (h : pick i = some a) :
    ∃ xs ∈ CommonData, a ∈ xs := by
  unfold pick at h
  cases h1 : CommonData[i/120]? with
  | none => simp [h1] at h
  | some xs =>
    rw [h1,Option.bind_some] at h
    exact ⟨xs, List.mem_of_getElem? h1, List.mem_of_getElem? h⟩

def validRoute (e : Entry) (r : Route) : Bool :=
  match pick r.2 with
  | none => false
  | some y => (e.tag == y.tag) && (e.g == y.g) &&
      decide (allowance y.tag y.g y.aux ≤ allowance e.tag e.g r.1)

def routed (e : Entry) (j : Nat) : Prop :=
  ∃ xs ∈ CommonData, ∃ y ∈ xs, e.tag = y.tag ∧ e.g = y.g ∧
    ∀ k < 280, bill y.amounts k ≤ allowance e.tag e.g j

theorem validRoute_sound {e : Entry} {r : Route} (h : validRoute e r = true) :
    routed e r.1 := by
  unfold validRoute at h
  cases he : pick r.2 with
  | none => simp [he] at h
  | some y =>
    simp only [he, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨xs,hx,hy⟩ := pick_mem he
    have h0 : y.aux < 140 ∧ ∀ k < 280, bill y.amounts k ≤ allowance y.tag y.g y.aux :=
      (allCommon xs hx y hy).2
    exact ⟨xs,hx,y,hy,h.1.1,h.1.2,fun k hk => Nat.le_trans (h0.2 k hk) h.2⟩

def positions : List Route → Nat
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

theorem hasRoute (rs : List Route) (i : Nat) (h : digit (positions rs) i ≠ 0) :
    ∃ r ∈ rs, r.1 = i := by
  induction rs with
  | nil => simp [positions,digit] at h
  | cons r rs ih =>
    by_cases he : i = r.1
    · exact ⟨r,List.mem_cons_self,he.symm⟩
    · rw [positions,dor,off _ _ he,Nat.zero_or] at h
      obtain ⟨q,hq,heq⟩ := ih h
      exact ⟨q,List.mem_cons_of_mem _ hq,heq⟩

def linked (xs : List Entry) (routes : List (List Route)) : Bool :=
  match xs,routes with
  | [],[] => true
  | a::b::ys,rs::tail =>
    (a.key == 0) && (b.key == 1) && (a.tag == b.tag) && (a.g == b.g) &&
    (a.aux == positions rs) && (b.aux == a.aux) &&
    rs.all (validRoute a) && linked ys tail
  | _,_ => false

theorem link_sound (xs : List Entry) (rs : List (List Route)) (h : linked xs rs = true) :
    ∀ e ∈ xs, ∀ j, digit e.aux j ≠ 0 → routed e j := by
  match xs,rs with
  | [],_ => simp
  | [_],_ => simp [linked] at h
  | _::_::_,[] => simp [linked] at h
  | a::b::ys,r::tail =>
    simp only [linked,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at h
    have x : ∀ j, digit a.aux j ≠ 0 → routed a j := by
      intro j hj
      rw [h.1.1.1.2] at hj
      obtain ⟨q,hq,hj'⟩ := hasRoute r j hj
      exact hj' ▸ validRoute_sound (h.1.2 q hq)
    intro e he j hj
    rcases List.mem_cons.mp he with ha|he
    · exact ha.symm ▸ x j (ha ▸ hj)
    rcases List.mem_cons.mp he with hb|he
    · subst e
      rw [h.1.1.2] at hj
      unfold routed
      rw [← h.1.1.1.1.2, ← h.1.1.1.1.1.2]
      exact x j hj
    exact link_sound ys tail h.2 e he j hj
termination_by xs.length

end OddCoverReplay24

namespace OddCoverReplay24
def RoutedBlock (xs : List Entry) : Prop := ∀ e ∈ xs, ∀ j, digit e.aux j ≠ 0 → routed e j
theorem addRouted {xs : List Entry} {ys : List (List Entry)}
    (a : RoutedBlock xs) (b : ∀ z ∈ ys, RoutedBlock z) :
    ∀ z ∈ xs::ys, RoutedBlock z := by
  intro z hz
  rcases List.mem_cons.mp hz with e|h
  · exact e.symm ▸ a
  · exact b z h
end OddCoverReplay24
#print axioms OddCoverReplay24.link_sound
