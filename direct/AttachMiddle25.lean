import Charges25Middle00
import AllVectors17
import Middle25
namespace OddDirect25
open OddCoverPacked OddCoverTotals25 OddCoverVectors
set_option maxHeartbeats 20000000
set_option maxRecDepth 40000
set_option Elab.async false

def ticket (rows : List Certificate) (n : Nat) :=
  rows[n]?.getD ⟨0,0,[],[]⟩

def vector (rows : List Entry) (n : Nat) :=
  rows[n]?.getD ⟨⟨0,0,0⟩,0,0⟩

def siteKey (a : Instance) := (280*a.shape + a.mark)*140 + a.lead

def lowCharge (r : Certificate) (v : Nat) := slot (clean (r.parts.headD 0)) v
def others (r : Certificate) (v : Nat) := bill r.parts.tail v + high r v
def costCap (e : Entry) (v : Nat) := slot (cost e.packed) v

def addressCheck (a : Instance) (r : Certificate) (e : Entry) : Prop :=
  r.key = siteKey a ∧ e.info.key = siteKey a ∧ r.columns = [(e.packed,none)] ∧
  r.parts.length = 41 ∧ lowCharge r a.vtx + others r a.vtx = costCap e a.vtx

def middleRecord := ticket rowsMiddle00 2
def middleVector := vector vectorMiddle 2

theorem middleMatch : addressCheck middle middleRecord middleVector := by
  unfold addressCheck
  decide +kernel

theorem middleLinked :
    secondSum middle + others middleRecord 22 ≤ costCap middleVector 22 := by
  have hc : lowCharge middleRecord 22 = 3042923110 := by decide +kernel
  have ht := middleMatch.2.2.2.2
  change lowCharge middleRecord 22 + others middleRecord 22 = costCap middleVector 22 at ht
  rw [← ht,hc]
  exact Nat.add_le_add_right middlePaid _

end OddDirect25
#print axioms OddDirect25.middleLinked
