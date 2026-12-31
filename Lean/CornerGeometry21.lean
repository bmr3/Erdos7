import CornerScan21
import InteriorProof21

/-! The packed weight of each active cell and the exceptional bounds on
the gain. The eight exceptions are tested at their unique critical vertex. -/
namespace OddCoverCorners21
open Finset OddCoverLive OddCoverShape OddCoverGroups OddCoverAxes OddCoverPacked OddCoverSum21
open scoped Classical
noncomputable section
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
set_option Elab.async false

abbrev coeff (b : Fin 2) (p : Places) := weightAt b (fun _ => rate) 0 0 p

private theorem weight0 : ∀ (z : Grid) (p : Places),
    value (scale 0 z) p = coeff 0 p z := by decide +kernel
private theorem weight1 : ∀ (z : Grid) (p : Places),
    value (scale 1 z) p = coeff 1 p z := by decide +kernel

theorem weight_eq (b : Fin 2) (p : Places) (z : Grid) :
    value (scale b z) p = coeff b p z := by
  fin_cases b
  · exact weight0 z p
  · exact weight1 z p

private theorem extra : ∀ (e : Bool) (p : Places),
    value (jumpWord e) p = if e = true ∧ p = decodeV16 44 then 44*rate else 64*rate :=
  by decide +kernel

private theorem uncommon : ∀ g ∈ bad, ∀ z ∈ (frame g).active,
    touch (frame g) (coeff (frame g).b (decodeV16 44)) (mark g) z ≤ 44*rate :=
  by decide +kernel

lemma extra_le (g : ℕ) (p : Places) :
    (frame g).active.sup (touch (frame g) (coeff (frame g).b p) (mark g)) ≤
      value (jumpWord (bad.contains g)) p := by
  rw [extra]
  refine Finset.sup_le fun z hz => ?_
  split
  · next h =>
    rw [h.2]
    exact uncommon g (by simpa using h.1) z hz
  · unfold touch
    split
    · exact Nat.zero_le _
    · exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul
        (Nat.sub_le 4 (rowUnit p z))
        (Nat.sub_le 16 (colUnit (frame g).b p z))).trans (by decide : 4*16 ≤ 64))

def cellCost (g : ℕ) (p : Places) (z : Grid) :=
  (Quad.score (mark g) (frame g) z - 1) * coeff (frame g).b p z

def top (g : ℕ) (p : Places) :=
  ((OddCoverPrefix21.cellsOf (frame g)).map (cellCost g p)).sum +
    value (jumpWord (bad.contains g)) p

private lemma total_sum (l : List Grid) (f : Weight) : total l f = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons z l ih => rw [List.map_cons,List.sum_cons,← ih];rfl

def pieces (g : ℕ) :=
  cut 1 11 8 (hingeLayer (frame g) (fun _ => rate) (mark g))

theorem corner_le (g : ℕ) (p : Places) :
    (pieces g).corners p ≤ OddCoverInteger.up (top g p) 120 := by
  have hs : (∑ z ∈ (frame g).active,
      coeff (frame g).b p z * (Quad.score (mark g) (frame g) z - 1)) ≤
      ((OddCoverPrefix21.cellsOf (frame g)).map (cellCost g p)).sum := by
    rw [← total_sum]
    exact le_trans (sum_le_sum fun z _ => (Nat.mul_comm _ _).le)
      (OddCoverPrefix21.total_bound _ _)
  have h := Nat.add_le_add hs (extra_le g p)
  simp only [pieces,cut,sumN,zero_add,hingeLayer,reprX,reprY,project,if_true,
    HingeTable.atMark,hingeTable,zero_mul,add_zero,mul_zero,one_mul,mul_one,
    Nat.sub_self,Nat.max_eq_right (Nat.zero_le _)]
  exact Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right h _) _)

end
end OddCoverCorners21
#print axioms OddCoverCorners21.corner_le
