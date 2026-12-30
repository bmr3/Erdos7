import Enum15

/-! Linear operations in the sum over the remaining digit words. -/
namespace OddCoverSlots
open Finset OddCoverLive OddCoverAnalytic OddCoverGroups OddCoverShape OddCoverMixed
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6500
abbrev Params15 := List (ℕ × ℝ)
variable (H : ℕ) (Q : Params15)

lemma enum_add (F G : List Digit → ℝ) :
    enumPrice H Q (fun ds => F ds + G ds) = enumPrice H Q F + enumPrice H Q G := by
  induction Q generalizing F G with
  | nil => rfl
  | cons q Q ih =>
    obtain ⟨p,c⟩ := q
    simp only [enumPrice,← sum_add_distrib]
    exact sum_congr rfl fun e _ => ih (fun ds => F (⟨p,c,e⟩::ds)) (fun ds => G (⟨p,c,e⟩::ds))

lemma enum_smul (b : ℝ) (F : List Digit → ℝ) :
    enumPrice H Q (fun ds => b * F ds) = b * enumPrice H Q F := by
  induction Q generalizing F with
  | nil => rfl
  | cons q Q ih =>
    obtain ⟨p,c⟩ := q
    simp only [enumPrice,mul_sum]
    exact sum_congr rfl fun e _ => ih (fun ds => F (⟨p,c,e⟩::ds))

lemma enum_sum (S : Finset ℕ) (F : ℕ → List Digit → ℝ) :
    enumPrice H Q (fun ds => ∑ j ∈ S, F j ds) = ∑ j ∈ S, enumPrice H Q (F j) := by
  induction Q generalizing F with
  | nil => simp [enumPrice]
  | cons q Q ih =>
    obtain ⟨p,c⟩ := q
    simp only [enumPrice]
    rw [sum_comm (s:=S)]
    exact sum_congr rfl fun e _ => ih (fun j ds => F j (⟨p,c,e⟩::ds))

lemma enum_collapse (p : ℕ) (c : ℝ) (d m : ℕ) (F : ℕ → List Digit → ℝ) :
    enumPrice H Q (fun ds => collapse p c d m (fun a => F a ds)) =
      collapse p c d m (fun a => enumPrice H Q (F a)) := by
  simp only [collapse]
  rw [enum_add H Q (fun ds => ∑ j ∈ Ico d (15/m), density15 p c j * F (m*(j+1)) ds)
    (fun ds => survival p c (max d (15/m)) * F 16 ds),
    enum_smul H Q _ (F 16),
    enum_sum H Q _ (fun j ds => density15 p c j * F (m*(j+1)) ds)]
  exact congrArg₂ (· + ·) (sum_congr rfl fun j _ => enum_smul H Q _ (F (m*(j+1)))) rfl

lemma enum_empty (x : ℝ) :
    enumPrice H Q (fun ds => if dormant ds then x else 0) = x := by
  induction Q generalizing x with
  | nil => simp [enumPrice,dormant]
  | cons q Q ih =>
    obtain ⟨p,c⟩ := q
    have h (e : ℕ) : (fun ds => if dormant (⟨p,c,e⟩::ds) then x else 0) =
        (fun ds => if dormant ds then (if e = 0 then x else 0) else 0) := by
      funext ds
      by_cases he : e = 0 <;> simp [dormant_cons,he]
    rw [enumPrice]
    simp_rw [h,ih]
    simp

lemma enum_paid (q : Digit) (m s : ℕ) (f : ℕ → ℝ) :
    enumPrice H Q (fun ds => if 2 ≤ s then paid q ds m s f else 0) =
      (if 2 ≤ s ∧ 0 < q.e then geom q.p (q.e-1)*blend (threshold q.p) m s f /
        denom q.p (threshold q.p) else 0) := by
  rw [← enum_empty H Q (if 2 ≤ s ∧ 0 < q.e then geom q.p (q.e-1)*blend (threshold q.p) m s f /
        denom q.p (threshold q.p) else 0)]
  congr 1
  funext ds
  unfold paid dormant
  by_cases h : ∃ q ∈ ds, 0 < q.e <;> by_cases hs : 2 ≤ s <;> simp [hs,h]

end
end OddCoverSlots
#print axioms OddCoverSlots.enum_collapse
#print axioms OddCoverSlots.enum_paid
