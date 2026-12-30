import EnumOps15
import Heavy15
import EnumPos15

/-! The residual coefficients have a dynamic program with at most
16 slot counts and three exponent states per level. The recursion
aggregates all words before taking any spatial maxima. -/
namespace OddCoverSlots
open Finset OddCoverLive OddCoverAnalytic OddCoverGroups OddCoverShape OddCoverMixed
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500

def dp (H : ℕ) (f : ℕ → ℝ) : Params15 → ℕ → ℕ → ℝ
  | [], _, _ => 0
  | (p,c)::Q, m, s =>
    ∑ e ∈ range (H+1),
      ((if 2 ≤ s ∧ 0 < e then geom p (e-1)*blend (threshold p) m s f /
          denom p (threshold p) else 0) +
        collapse p c e m (fun a => dp H f Q a (min 2 (s+min 2 e))))

theorem dp_eq (H : ℕ) (f : ℕ → ℝ) (Q : Params15) (m s : ℕ) :
    enumPrice H Q (fun ds => resCharge ds m s f) = dp H f Q m s := by
  induction Q generalizing m s with
  | nil => simp [enumPrice,resCharge,charge,dp]
  | cons q Q ih =>
    obtain ⟨p,c⟩ := q
    rw [enumPrice,dp]
    refine sum_congr rfl fun e _ => ?_
    let r : Digit := ⟨p,c,e⟩
    let L := min 2 (s+min 2 e)
    simp only [resCharge_cons]
    rw [enum_add H Q (fun ds => if 2 ≤ s then paid r ds m s f else 0)
      (fun ds => collapse p c e m (fun a => resCharge ds a L f)),
      enum_paid,enum_collapse H Q p c e m (fun a ds => resCharge ds a L f)]
    simp only [ih]
    rfl

def conditional (t : Residual) (e : ℕ) (ds : List Digit) :=
  let f := atom (t.2.val+1)
  if t.1 then collapse 7 7 (max 1 e) 1 (fun m => resCharge ds m (min 2 e) f)
  else if e = 0 then resCharge ds 1 0 f else 0

lemma conditional_eq (v : Tail7) (t : Residual) :
    conditional t (v 0) (tailDigits v) = weight15 v (.inr t) := by
  simp only [conditional,← resCharge_cap]
  simp only [weight15,remWeight,part,resCharge]
  by_cases h : heavy (tailDigits v) (v 0)
  · by_cases he : v 0 = 0
    · simp [he] at h ⊢
      simp [h]
    · simp [he,h]
  · by_cases he : v 0 = 0
    · rw [he] at h
      simp [he,h,collapse]
    · simp [he,h,collapse]

def dpMass (t : Residual) :=
  let f := atom (t.2.val+1)
  if t.1 then ∑ e ∈ range 13, collapse 7 7 (max 1 e) 1 (fun a => dp 12 f fixedQ a (min 2 e))
  else dp 12 f fixedQ 1 0

theorem mass_le_dp (t : Residual) : profileMass (.inr t) ≤ dpMass t := by
  have h := box_le_enum' (conditional t) (fun v => by
    rw [conditional_eq]
    exact weight_nn _ _)
  simp only [conditional_eq] at h
  refine h.trans (le_of_eq ?_)
  let f := atom (t.2.val+1)
  unfold conditional
  cases ht : t.1
  · simp only [ht,dpMass,Bool.false_eq_true,if_false]
    rw [sum_eq_single_of_mem 0 (by simp)]
    · simp only [ite_true]
      exact dp_eq _ _ _ _ _
    · intro e _ he
      simp only [if_neg he]
      simpa using enum_smul 12 fixedQ 0 (fun _ => 0)
  · simp only [ht,dpMass,if_true]
    refine sum_congr rfl fun e _ => ?_
    rw [enum_collapse 12 fixedQ 7 7 (max 1 e) 1 (fun m ds => resCharge ds m (min 2 e) f)]
    simp only [dp_eq,f]

end
end OddCoverSlots
#print axioms OddCoverSlots.dp_eq
#print axioms OddCoverSlots.mass_le_dp
