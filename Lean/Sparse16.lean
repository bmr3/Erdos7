import Nonzero16
import Support16

/-! Every unlisted light coefficient vanishes by the support recursion.
Only 187 light comparisons and the 12 residual comparisons survive. -/
namespace OddCoverInteger
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverGroups OddCoverSlots OddCoverCoarse
  OddCoverSummary
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

def supportedEntry (x : Index16) : Bool :=
  present16 x || !(possible16 (lightVec x.1) x.2.1 x.2.2)

theorem all_supported : indices16.all supportedEntry = true := by decide +kernel

def lightBound (x : Index16) :=
  lastMass (lightVec x.1) * part (lightVec x.1) x.2.1 (atom (x.2.2.val+1)) ≤
    evalPair (lightBook (pairMask x.1) x.2.1 x.2.2)

theorem zero_or_bound (x : Index16) (hx : x ∈ indices16) (hs : present16 x = false) :
    lightBound x := by
  have h := List.all_eq_true.mp all_supported x hx
  simp only [supportedEntry,hs,Bool.false_or,Bool.not_eq_true'] at h
  rw [lightBound,impossible16 _ _ _ h,mul_zero]
  exact evalPair_nn _

structure Sparse16 : Prop where
  light : ∀ x ∈ indices16.filter present16, lightBound x
  residual : ∀ t : Residual, completedResidual t ≤ evalPair (residualBook t)

theorem Sparse16.base (h : Sparse16) : BaseEstimates16 := by
  refine ⟨?_, h.residual⟩
  intro v a _ i
  obtain ⟨v,hv⟩ := v
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
  let x : Index16 := (p,a,i)
  have hx := index_mem16 p hp a i
  have hb : lightBound x := by
    cases he : present16 x with
    | true => exact h.light x (List.mem_filter.mpr ⟨hx,he⟩)
    | false => exact zero_or_bound x hx he
  simp only [tagMask_eq]
  exact hb

theorem primary_of_sparse (hb : Sparse16) (hs : Checks16 rates16) : Primary15 :=
  primary_of_rates hb.base hs

theorem rank_ten_of_sparse (hb : Sparse16) (hs : Checks16 rates16)
    {L : ℕ} {a : Fin L → ℤ} {m : Fin L → ℕ}
    (c : OddCoverBridge.Cover a m) : 10 ≤ (univ.lcm m).primeFactors.card :=
  rank_ten_of_rates hb.base hs c

end
end OddCoverInteger
#print axioms OddCoverInteger.all_supported
#print axioms OddCoverInteger.zero_or_bound
#print axioms OddCoverInteger.Sparse16.base
#print axioms OddCoverInteger.primary_of_sparse
#print axioms OddCoverInteger.rank_ten_of_sparse
#check OddCoverInteger.rank_ten_of_sparse
