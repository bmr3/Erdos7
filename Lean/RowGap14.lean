import Audit12
/-! Recheck the 282660 digits without any independent numeric input.
The 187 units at precision 10⁻⁹ are an additive minimum per vertex. -/
namespace OddCoverGap
open OddCoverWords OddCoverMixed
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
set_option Elab.async false

def gapOK (z : ℕ) : Bool :=
  decide (3 * (bill z + 187) ≤ 25000 * funds z ∧
    1000000 ≤ funds z ∧ funds z ≤ 125000000 ∧
    50000000 * 3 * bill z ≤ 49999999 * 25000 * funds z)

def scan : ℕ → ℕ → Bool
  | 0, z => z == 0
  | n+1, z => gapOK z && scan n (nextWord z)

lemma each_digit {n z : ℕ} (h : scan n z = true) {i : ℕ} (hi : i < n) :
    gapOK (readAt i z) = true := by
  induction n generalizing i z with
  | zero => omega
  | succ n ih =>
    simp only [scan,Bool.and_eq_true] at h
    cases i with
    | zero => exact h.1
    | succ j => exact ih h.2 (Nat.lt_of_succ_lt_succ hi)
theorem Early_part0 : EarlyRows12.part0.all (scan 140) = true := by decide +kernel
theorem Early_valid : EarlyRows12.data.all (scan 140) = true := by
  simp only [EarlyRows12.data, List.all_append, Early_part0, Bool.and_self]

theorem Projection_part0 : ProjectionRows12.part0.all (scan 140) = true := by decide +kernel
theorem Projection_valid : ProjectionRows12.data.all (scan 140) = true := by
  simp only [ProjectionRows12.data, List.all_append, Projection_part0, Bool.and_self]

theorem Terminal_part0 : TerminalRows12.part0.all (scan 140) = true := by decide +kernel
theorem Terminal_part1 : TerminalRows12.part1.all (scan 140) = true := by decide +kernel
theorem Terminal_part2 : TerminalRows12.part2.all (scan 140) = true := by decide +kernel
theorem Terminal_valid : TerminalRows12.data.all (scan 140) = true := by
  simp only [TerminalRows12.data, List.all_append, Terminal_part0, Terminal_part1, Terminal_part2, Bool.and_self]

theorem Ordinary0_part0 : Ordinary0Rows12.part0.all (scan 140) = true := by decide +kernel
theorem Ordinary0_part1 : Ordinary0Rows12.part1.all (scan 140) = true := by decide +kernel
theorem Ordinary0_part2 : Ordinary0Rows12.part2.all (scan 140) = true := by decide +kernel
theorem Ordinary0_part3 : Ordinary0Rows12.part3.all (scan 140) = true := by decide +kernel
theorem Ordinary0_part4 : Ordinary0Rows12.part4.all (scan 140) = true := by decide +kernel
theorem Ordinary0_part5 : Ordinary0Rows12.part5.all (scan 140) = true := by decide +kernel
theorem Ordinary0_part6 : Ordinary0Rows12.part6.all (scan 140) = true := by decide +kernel
theorem Ordinary0_part7 : Ordinary0Rows12.part7.all (scan 140) = true := by decide +kernel
theorem Ordinary0_part8 : Ordinary0Rows12.part8.all (scan 140) = true := by decide +kernel
theorem Ordinary0_part9 : Ordinary0Rows12.part9.all (scan 140) = true := by decide +kernel
theorem Ordinary0_valid : Ordinary0Rows12.data.all (scan 140) = true := by
  simp only [Ordinary0Rows12.data, List.all_append, Ordinary0_part0, Ordinary0_part1, Ordinary0_part2, Ordinary0_part3, Ordinary0_part4, Ordinary0_part5, Ordinary0_part6, Ordinary0_part7, Ordinary0_part8, Ordinary0_part9, Bool.and_self]

theorem Ordinary1_part0 : Ordinary1Rows12.part0.all (scan 140) = true := by decide +kernel
theorem Ordinary1_part1 : Ordinary1Rows12.part1.all (scan 140) = true := by decide +kernel
theorem Ordinary1_part2 : Ordinary1Rows12.part2.all (scan 140) = true := by decide +kernel
theorem Ordinary1_part3 : Ordinary1Rows12.part3.all (scan 140) = true := by decide +kernel
theorem Ordinary1_part4 : Ordinary1Rows12.part4.all (scan 140) = true := by decide +kernel
theorem Ordinary1_part5 : Ordinary1Rows12.part5.all (scan 140) = true := by decide +kernel
theorem Ordinary1_part6 : Ordinary1Rows12.part6.all (scan 140) = true := by decide +kernel
theorem Ordinary1_part7 : Ordinary1Rows12.part7.all (scan 140) = true := by decide +kernel
theorem Ordinary1_part8 : Ordinary1Rows12.part8.all (scan 140) = true := by decide +kernel
theorem Ordinary1_part9 : Ordinary1Rows12.part9.all (scan 140) = true := by decide +kernel
theorem Ordinary1_valid : Ordinary1Rows12.data.all (scan 140) = true := by
  simp only [Ordinary1Rows12.data, List.all_append, Ordinary1_part0, Ordinary1_part1, Ordinary1_part2, Ordinary1_part3, Ordinary1_part4, Ordinary1_part5, Ordinary1_part6, Ordinary1_part7, Ordinary1_part8, Ordinary1_part9, Bool.and_self]

theorem Ordinary2_part0 : Ordinary2Rows12.part0.all (scan 140) = true := by decide +kernel
theorem Ordinary2_part1 : Ordinary2Rows12.part1.all (scan 140) = true := by decide +kernel
theorem Ordinary2_part2 : Ordinary2Rows12.part2.all (scan 140) = true := by decide +kernel
theorem Ordinary2_part3 : Ordinary2Rows12.part3.all (scan 140) = true := by decide +kernel
theorem Ordinary2_part4 : Ordinary2Rows12.part4.all (scan 140) = true := by decide +kernel
theorem Ordinary2_part5 : Ordinary2Rows12.part5.all (scan 140) = true := by decide +kernel
theorem Ordinary2_part6 : Ordinary2Rows12.part6.all (scan 140) = true := by decide +kernel
theorem Ordinary2_part7 : Ordinary2Rows12.part7.all (scan 140) = true := by decide +kernel
theorem Ordinary2_part8 : Ordinary2Rows12.part8.all (scan 140) = true := by decide +kernel
theorem Ordinary2_part9 : Ordinary2Rows12.part9.all (scan 140) = true := by decide +kernel
theorem Ordinary2_valid : Ordinary2Rows12.data.all (scan 140) = true := by
  simp only [Ordinary2Rows12.data, List.all_append, Ordinary2_part0, Ordinary2_part1, Ordinary2_part2, Ordinary2_part3, Ordinary2_part4, Ordinary2_part5, Ordinary2_part6, Ordinary2_part7, Ordinary2_part8, Ordinary2_part9, Bool.and_self]

theorem Ordinary3_part0 : Ordinary3Rows12.part0.all (scan 140) = true := by decide +kernel
theorem Ordinary3_part1 : Ordinary3Rows12.part1.all (scan 140) = true := by decide +kernel
theorem Ordinary3_part2 : Ordinary3Rows12.part2.all (scan 140) = true := by decide +kernel
theorem Ordinary3_part3 : Ordinary3Rows12.part3.all (scan 140) = true := by decide +kernel
theorem Ordinary3_part4 : Ordinary3Rows12.part4.all (scan 140) = true := by decide +kernel
theorem Ordinary3_part5 : Ordinary3Rows12.part5.all (scan 140) = true := by decide +kernel
theorem Ordinary3_part6 : Ordinary3Rows12.part6.all (scan 140) = true := by decide +kernel
theorem Ordinary3_part7 : Ordinary3Rows12.part7.all (scan 140) = true := by decide +kernel
theorem Ordinary3_part8 : Ordinary3Rows12.part8.all (scan 140) = true := by decide +kernel
theorem Ordinary3_part9 : Ordinary3Rows12.part9.all (scan 140) = true := by decide +kernel
theorem Ordinary3_valid : Ordinary3Rows12.data.all (scan 140) = true := by
  simp only [Ordinary3Rows12.data, List.all_append, Ordinary3_part0, Ordinary3_part1, Ordinary3_part2, Ordinary3_part3, Ordinary3_part4, Ordinary3_part5, Ordinary3_part6, Ordinary3_part7, Ordinary3_part8, Ordinary3_part9, Bool.and_self]

theorem Ordinary4_part0 : Ordinary4Rows12.part0.all (scan 140) = true := by decide +kernel
theorem Ordinary4_part1 : Ordinary4Rows12.part1.all (scan 140) = true := by decide +kernel
theorem Ordinary4_part2 : Ordinary4Rows12.part2.all (scan 140) = true := by decide +kernel
theorem Ordinary4_part3 : Ordinary4Rows12.part3.all (scan 140) = true := by decide +kernel
theorem Ordinary4_part4 : Ordinary4Rows12.part4.all (scan 140) = true := by decide +kernel
theorem Ordinary4_part5 : Ordinary4Rows12.part5.all (scan 140) = true := by decide +kernel
theorem Ordinary4_part6 : Ordinary4Rows12.part6.all (scan 140) = true := by decide +kernel
theorem Ordinary4_part7 : Ordinary4Rows12.part7.all (scan 140) = true := by decide +kernel
theorem Ordinary4_part8 : Ordinary4Rows12.part8.all (scan 140) = true := by decide +kernel
theorem Ordinary4_part9 : Ordinary4Rows12.part9.all (scan 140) = true := by decide +kernel
theorem Ordinary4_valid : Ordinary4Rows12.data.all (scan 140) = true := by
  simp only [Ordinary4Rows12.data, List.all_append, Ordinary4_part0, Ordinary4_part1, Ordinary4_part2, Ordinary4_part3, Ordinary4_part4, Ordinary4_part5, Ordinary4_part6, Ordinary4_part7, Ordinary4_part8, Ordinary4_part9, Bool.and_self]

theorem all_digits : OddCoverAudit.rows.all (scan 140) = true := by
  simp only [OddCoverAudit.rows, List.all_append, Early_valid, Projection_valid, Terminal_valid, Ordinary0_valid, Ordinary1_valid, Ordinary2_valid, Ordinary3_valid, Ordinary4_valid, Bool.and_self]

theorem uniform {r : ℕ} (hr : r ∈ OddCoverAudit.rows) (i : Fin 140) :
    amount r i + 187/1000000000 ≤ supportMass r i ∧
    25/3 ≤ supportMass r i ∧ supportMass r i ≤ 3125/3 ∧
    amount r i ≤ 49999999/50000000 * supportMass r i := by
  have h := each_digit (List.all_eq_true.mp all_digits _ hr) i.isLt
  obtain ⟨ha,hb,hc,hd⟩ := of_decide_eq_true h
  let z := readAt i.val r
  have a : 3*((bill z:ℝ)+187) ≤ 25000*funds z := by exact_mod_cast ha
  have b : (1000000:ℝ) ≤ funds z := by exact_mod_cast hb
  have c : (funds z:ℝ) ≤ 125000000 := by exact_mod_cast hc
  have d : 50000000*3*(bill z:ℝ) ≤ 49999999*25000*funds z := by exact_mod_cast hd
  unfold amount supportMass
  dsimp only [z] at a b c d
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [a,b,c,d]

end OddCoverGap
#print axioms OddCoverGap.all_digits
#print axioms OddCoverGap.uniform
