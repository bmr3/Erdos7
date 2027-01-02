import LaterGeo25
import GridMiddle25
import GridTight25

/-! Specialize both low-tariff proofs to the actual minimum used in the
later charges. In this build GridLink25 imports the same refined definition
as LaterGeo25, via the single SymmetryDefs25 module. -/
namespace OddDirect25
open OddCoverLater25 OddCoverSymmetry25 OddCoverShape OddCoverGroups
open OddCoverTotals25 OddCoverVectors Finset
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000
set_option Elab.async false
attribute [local irreducible] tightVector tightRecord middleRecord middleVector
  tight middle original geometric markedBill refinedBill

theorem refined_same (a : Instance) :
    refinedBill (560*a.shape) (original a) (decodeQ16 a.mark) = geometric a := by
  unfold refinedBill geometric singletonBill overLayers
  rw [Nat.mul_div_cancel_left _ (by decide : 0 < 560)]
  have hx : OddCoverInteger.denX = denX := by
    funext u
    rcases u with _|_|u <;> rfl
  have hy : OddCoverInteger.denY = denY := by
    funext u
    cases u <;> rfl
  rw [hx,hy]
  rfl

theorem actualLow (a : Instance) (e : Entry) (r : Certificate) (v : ℕ)
    (hf : form false e = 560*a.shape) (hm : lowMark false e = a.mark)
    (h : ∀ coarse, min coarse (geometric a) + others r v ≤ costCap e v) :
    rates (form false e) (original a) (lowMark false e) + others r v ≤ costCap e v := by
  rw [hf,hm,rates,bestBill,refined_same]
  exact h _

theorem main_low :
    rates (form false tightVector) (original tight) (lowMark false tightVector) +
      others tightRecord 39 ≤ costCap tightVector 39 :=
  actualLow tight tightVector tightRecord 39 (by decide +kernel)
    (by decide +kernel) tightGeometricPaid

theorem mid_low :
    rates (form false middleVector) (original middle) (lowMark false middleVector) +
      others middleRecord 22 ≤ costCap middleVector 22 :=
  actualLow middle middleVector middleRecord 22 (by decide +kernel)
    (by decide +kernel) middleGeometricPaid

def rest (g : ℕ) (F : Geometry) :=
  ((List.finRange 39).map (fun i => rates g (F.mid i))) ++ [fun _ : ℕ => F.tail]

def Remaining (g : ℕ) (F : Geometry) (r : Certificate) (v : ℕ) :=
  covers v (rest g F) r.parts.tail ∧ peak g F.highT ≤ high r v

theorem apply_rest (g j : ℕ) (F : Geometry) (r : Certificate) (v c : ℕ)
    (hl : rates g F.low j + others r v ≤ c) (h : Remaining g F r v) :
    commonPart g j F + peak g F.highT ≤ c := by
  have hsum : commonPart g j F = rates g F.low j + ((rest g F).map worst).sum := by
    rw [← parts_eq,parts,List.map_cons,List.sum_cons,worst_const]
    rfl
  rw [hsum,Nat.add_assoc]
  exact le_trans (Nat.add_le_add_left (Nat.add_le_add (sum_bound _ _ _ h.1) h.2) _) hl

theorem main_remaining (F : Geometry) (hl : F.low = original tight)
    (h : Remaining (form false tightVector) F tightRecord 39) :
    commonPart (form false tightVector) (lowMark false tightVector) F +
      peak (form false tightVector) F.highT ≤ costCap tightVector 39 :=
  apply_rest _ _ _ _ _ _ (by rw [hl]; exact main_low) h

theorem mid_remaining (F : Geometry) (hl : F.low = original middle)
    (h : Remaining (form false middleVector) F middleRecord 22) :
    commonPart (form false middleVector) (lowMark false middleVector) F +
      peak (form false middleVector) F.highT ≤ costCap middleVector 22 :=
  apply_rest _ _ _ _ _ _ (by rw [hl]; exact mid_low) h
end
end OddDirect25
#print axioms OddDirect25.main_low
#print axioms OddDirect25.mid_low
#print axioms OddDirect25.main_remaining
#print axioms OddDirect25.mid_remaining
