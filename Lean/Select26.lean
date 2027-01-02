import Profile26
import Normalizer26
namespace OddCoverBridge26
open OddCoverShape OddCoverGroups OddCoverRows18 OddCoverCols20 OddCoverPacked
open OddCoverReplay24 OddCoverReplay25 OddCoverSymmetry25 OddCoverSlots Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 30000
set_option Elab.async false

def field (x i : ℕ) := (x >>> (26*i)) % 67108864
def record (t : ℕ) := (profile20 (t%128),t/128/140,decodeV16 (t/128%140))

lemma field_mem (m x i : ℕ) (hi : i < m) : record (field x i) ∈ read20 m x := by
  induction m generalizing x i with
  | zero => omega
  | succ m ih =>
    rw [read20]
    cases i with
    | zero => exact List.mem_cons_self
    | succ i =>
      have h : field x (i+1) = field (x/67108864) i := by
        simp only [field,Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul]
        rw [show 26*(i+1) = 26+26*i by omega, Nat.pow_add]
      rw [h]
      exact List.mem_cons_of_mem _ (ih _ i (Nat.lt_of_succ_lt_succ hi))

def normal (g j : ℕ) := normalize g (decodeV16 j)
def routeOK (a : Entry) (u : Move) : Bool :=
  match choices20[u.2.1]? with
  | none => false
  | some v =>
    let z := record (field v.2 u.2.2)
    decide (u.2.2 < v.1) && (code z.1 == a.tag) && (z.2.1 == a.g) &&
      (z.2.2 == normal a.g u.1)
def InChoice (a : Entry) (j : ℕ) : Prop :=
  ∀ r, code r = a.tag → (r,a.g,normal a.g j) ∈ selected20

theorem chosen {a : Entry} {u : Move} (h : routeOK a u = true) : InChoice a u.1 := by
  intro r hr
  unfold routeOK at h
  cases hc : choices20[u.2.1]? with
  | none => simp [hc] at h
  | some v =>
    simp only [hc,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
    obtain ⟨⟨⟨hi,ht⟩,hg⟩,hp⟩ := h
    rw [← code_inj (ht.trans hr.symm)]
    rw [selected20,List.mem_toFinset]
    refine List.mem_flatMap.mpr ⟨v,List.mem_of_getElem? hc,?_⟩
    convert field_mem v.1 v.2 u.2.2 hi using 1
    exact Prod.ext rfl (Prod.ext hg.symm hp.symm)
def linked26 (xs : List Entry) (routes : List (List Move)) : Bool :=
  match xs,routes with
  | [],[] => true
  | a::b::ys,rs::tail =>
    (a.key == 0) && (b.key == 1) && (a.tag == b.tag) && (a.g == b.g) &&
    (a.aux == positions rs) && (b.aux == a.aux) &&
    rs.all (routeOK a) && linked26 ys tail
  | _,_ => false

theorem selected_sound (xs : List Entry) (rs : List (List Move)) (h : linked26 xs rs = true) :
    ∀ e ∈ xs, ∀ j, digit e.aux j ≠ 0 → InChoice e j := by
  match xs,rs with
  | [],_ => simp
  | [_],_ => simp [linked26] at h
  | _::_::_,[] => simp [linked26] at h
  | a::b::ys,r::tail =>
    simp only [linked26,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at h
    have x : ∀ j, digit a.aux j ≠ 0 → InChoice a j := by
      intro j hj
      rw [h.1.1.1.2] at hj
      obtain ⟨q,hq,hj'⟩ := hasRoute r j hj
      exact hj' ▸ chosen (h.1.2 q hq)
    intro e he j hj
    rcases List.mem_cons.mp he with ha|he
    · exact ha.symm ▸ x j (ha ▸ hj)
    rcases List.mem_cons.mp he with hb|he
    · subst e
      rw [h.1.1.2] at hj
      intro r hr
      rw [← h.1.1.1.1.2]
      exact x j hj r (hr.trans h.1.1.1.1.1.2.symm)
    exact selected_sound ys tail h.2 e he j hj
termination_by xs.length

def SelectedBlock (xs : List Entry) : Prop := ∀ e ∈ xs, ∀ j, digit e.aux j ≠ 0 → InChoice e j
theorem addSelected {xs : List Entry} {ys : List (List Entry)}
    (a : SelectedBlock xs) (b : ∀ z ∈ ys, SelectedBlock z) :
    ∀ z ∈ xs::ys, SelectedBlock z := by
  intro z hz
  rcases List.mem_cons.mp hz with e|h
  · exact e.symm ▸ a
  · exact b z h


end
end OddCoverBridge26
#print axioms OddCoverBridge26.selected_sound
