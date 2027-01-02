import Totals25

/-! Reduction from the 280-mark maximum at each tariff to independent
component-wise inequalities against the generated words. -/
namespace OddCoverTotals25
open OddCoverVectors OddCoverPacked
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

abbrev Price := Nat → Nat

def worst (f : Price) := ((List.range 280).map f).foldr Nat.max 0

theorem worst_le (f : Price) (n : Nat) :
    worst f ≤ n ↔ ∀ j < 280, f j ≤ n := by
  have aux (l : List Nat) : l.foldr Nat.max 0 ≤ n ↔ ∀ x ∈ l, x ≤ n := by
    induction l with
    | nil => simp
    | cons x l ih =>
      simp only [List.foldr_cons,Nat.max_le,ih,List.mem_cons]
      constructor
      · rintro ⟨h,k⟩ t (rfl|ht)
        · exact h
        · exact k t ht
      · intro h
        exact ⟨h x (.inl rfl),fun t ht => h t (.inr ht)⟩
  rw [worst,aux]
  simp

theorem le_worst (f : Price) {k : Nat} (hk : k < 280) : f k ≤ worst f :=
  (worst_le f _).mp (Nat.le_refl _) k hk

/-- The low tariff is evaluated at a fixed mark and the tail is constant.
The 39 intervening terms may have different maximizing marks. -/
def covers (v : Nat) : List Price → List Nat → Prop
  | [],[] => True
  | f::fs,w::ws => (∀ k < 280, f k ≤ slot (clean w) v) ∧ covers v fs ws
  | _,_ => False

theorem sum_bound (v : Nat) (fs : List Price) (ws : List Nat)
    (h : covers v fs ws) : (fs.map worst).sum ≤ bill ws v := by
  induction fs generalizing ws with
  | nil => simp
  | cons f fs ih =>
    cases ws with
    | nil => contradiction
    | cons w ws =>
      rw [covers] at h
      simp only [List.map_cons,List.sum_cons,bill]
      exact Nat.add_le_add ((worst_le f _).mpr h.1) (ih ws h.2)

def invoice (fs : List Price) (g : Price) (p : Option (Fin 280)) :=
  let y := match p with
    | none => worst g
    | some k => g k.val
  (fs.map worst).sum + worst g - 6*(worst g-y)/7

def Fits (r : Certificate) (p : Nat × Option Nat) (v : Nat)
    (fs : List Price) (g : Price) (mark : Option (Fin 280)) : Prop :=
  covers v fs r.parts ∧ (∀ j < 280, g j ≤ high r v) ∧
  match mark with
  | none => p.2 = none
  | some k => g k.val ≤ charge r p v

theorem invoice_bound {r : Certificate} (h : Paid r) {p : Nat × Option Nat}
    (hp : p ∈ r.columns) {v : Nat} (hv : v < 140)
    {fs : List Price} {g : Price} {mark : Option (Fin 280)}
    (hf : Fits r p v fs g mark) : invoice fs g mark ≤ limit p v := by
  obtain ⟨hf,hg,hy⟩ := hf
  have a := sum_bound v fs r.parts hf
  have b := (worst_le g _).mpr hg
  cases mark with
  | none =>
    change p.2 = none at hy
    have c : charge r p v = high r v := by simp [charge,high,hy]
    exact reduce r p h hp hv a b (c.symm ▸ b : worst g ≤ charge r p v) (Nat.le_refl _)
  | some k =>
    exact reduce r p h hp hv a b hy (le_worst g k.isLt)

def Indexed (xs : List Certificate) (ys : List Entry) :=
  ∀ a ∈ ys, ∃ r ∈ xs, Paid r ∧
    ∃ p ∈ r.columns, ∃ k, r.columns[k]? = some p ∧ r.key + k = a.info.key ∧ p.1 = a.packed

theorem all_bills {xs : List Certificate} {ys : List Entry} (h : Indexed xs ys) :
    ∀ a ∈ ys, ∃ r ∈ xs, ∃ p ∈ r.columns, ∃ k,
      r.columns[k]? = some p ∧ r.key + k = a.info.key ∧ p.1 = a.packed ∧
      ∀ v < 140, ∀ fs g m, Fits r p v fs g m →
        invoice fs g m ≤ slot (cost a.packed) v := by
  intro a ha
  obtain ⟨r,hr,hpaid,p,hp,k,hk,he,hz⟩ := h a ha
  refine ⟨r,hr,p,hp,k,hk,he,hz,?_⟩
  intro v hv fs g m hm
  have h₁ := invoice_bound hpaid hp hv hm
  unfold limit at h₁
  rwa [hz] at h₁

end OddCoverTotals25
#print axioms OddCoverTotals25.all_bills
