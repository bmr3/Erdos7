import Curves18
import Coeff19
import Increment19

/-! An arithmetic proof for every continuation profile. In the identical
case the extra increment is the same. Otherwise compare increments even
at different starting loads. This covers all layer lengths. -/
namespace OddCoverRows19
open Finset OddCoverSlots OddCoverInteger OddCoverRows18
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

def part19 (r : Profile15) (s : Bool) : Coefs := rates16 r 1 s

lemma curve_as_bill (r : Profile15) {a : ℕ} (ha : 0 < a) :
    curve r a = bill (part19 r false) (part19 r true) a := by
  funext n
  rw [curve,if_neg ha.ne']
  exact expand _ _ _ _

lemma steps (r : Profile15) {a b d n m : ℕ}
    (ha : 35 ≤ a) (hb : b ≤ 154) (hab : a ≤ b) (hd : d = 1 ∨ d = 4)
    (hs : a+35 ≤ b ∨ d = 4) (hn : n ≤ m) (t : ℕ) :
    inc (curve r a) n t ≤ inc (fun z => d * curve r b z) m t := by
  have hgap (i : Fin 16) : part19 r false i = 0 ∨ 9 ≤ part19 r false i :=
    (coeff19 r false i).imp_right (fun h => le_trans (by decide : 9 ≤ 80) h)
  rw [curve_as_bill r (by omega : 0 < a),curve_as_bill r (by omega : 0 < b)]
  exact compare_rise _ hgap ha hb hab hd hs hn t

lemma spread {a b : ℕ} (ha : a ∈ choices) (hp : 0 < a) (hb : b ∈ choices)
    (hab : a ≤ b) : 35 ≤ a ∧ b ≤ 154 ∧ (a = b ∨ a+35 ≤ b) := by
  simp only [choices,mem_insert,mem_singleton] at ha hb
  omega

theorem local19 (r : Profile15) {a b d : ℕ}
    (ha : a ∈ choices) (hp : 0 < a) (hb : b ∈ choices)
    (hab : a ≤ b) (hd : d = 1 ∨ d = 4) (L U D : ℕ) :
    LocalTest (curve r a) (fun n => d * curve r b n) L U D := by
  have hm (n t : ℕ) : d * curve r b n ≤ d * curve r b (n+t) :=
    Nat.mul_le_mul_left d (curve_mono r b (Nat.le_add_right ..))
  have hx : curve r a L ≤ curve r a (L+U) := curve_mono r a (Nat.le_add_right ..)
  obtain ⟨h1,h2,h3⟩ := spread ha hp hb hab
  by_cases he : a = b ∧ d = 1
  · obtain ⟨rfl,rfl⟩ := he
    simp only [one_mul]
    exact ⟨hx,hx,le_rfl,le_rfl,Or.inl le_rfl⟩
  have hs : a+35 ≤ b ∨ d = 4 := by omega
  exact ⟨hx,hm _ _,steps r h1 h2 hab hd hs le_rfl _,
    steps r h1 h2 hab hd hs le_rfl _,
    Or.inr ⟨hm _ _,hm _ _,steps r h1 h2 hab hd hs (Nat.le_add_right ..) _⟩⟩

theorem positive19 (r : Profile15) : PositiveTests r := by
  intro a ha hp b hb hab d hd u _ v _ e k
  exact local19 r ha hp hb hab hd _ _ _

theorem curves19 (r : Profile15) : CurveTests r := fill_zero (positive19 r)

end
end OddCoverRows19
#print axioms OddCoverRows19.local19
#print axioms OddCoverRows19.positive19
#print axioms OddCoverRows19.curves19
#check OddCoverRows19.positive19
