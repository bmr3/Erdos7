import Cuts26
import AllSelected26
import JobDefs26

/-! Evaluate the actual set of common jobs and the retained independent
layers against the FinalSum21 infimum, for any source with certified prices. -/
namespace OddCoverBridge26
open Finset OddCoverShape OddCoverGroups OddCoverRows18 OddCoverCols20 OddCoverSlots
open OddCoverPacked OddCoverReplay24 OddCoverReplay25 OddCoverSymmetry25
open OddCoverInteger OddCoverAxes
noncomputable section
open scoped Classical
set_option maxHeartbeats 5000000
set_option maxRecDepth 60000
set_option Elab.async false
attribute [local irreducible] OddCoverBatch21.price selected20 OddCoverSum21.select frame16
  OddCoverBits20.retain20

abbrev Source := Profile15 → ℕ → Places → Table

def CommonJobs (P : Source) : Prop :=
  ∀ z ∈ OddCoverBits20.jobs,
    (cut 1 11 8 (cached z.1.2.1 (P z.1.1 z.1.2.1) z.2)).eval z.1.2.2 ≤
      OddCoverSum21.budget z.1.1 z.1.2.1 z.1.2.2

def keptAt (g w : ℕ) (p : Places) : Finset Places :=
  (kept w p.1).toFinset ×ˢ OddCoverBits20.retain20 g p

def SeparateJobs (P : Source) : Prop :=
  ∀ r, ∀ z ∈ plans19 r, ∀ x ∈ leaders19 z.1, ∀ y ∈ ys z.1,
    (r,z.1,(x,y)) ∉ selected20 → ∀ b : Fin 2,
    (cut 1 11 8 (restricted z.1 (P r z.1) (keptAt z.1 z.2) b)).eval (x,y) ≤
      OddCoverSum21.budget r z.1 (x,y)

def Charges (P : Source) : Prop :=
  ∀ r g p, Agree g (P r g p) (rate g (lane (slotIndex r)) p)

theorem common_jobs (hi : InitialBills) {P : Source} (hs : Charges P) :
    CommonJobs P := by
  intro z hz
  have h := (mem_sigma.mp hz).2
  unfold OddCoverBits20.marksAt at h
  split at h
  · next hw =>
    exact (cache_le (hs _ _) _ _).trans (common_cap hi hw.choose_spec _ _)
  · exact False.elim (notMem_empty _ h)

theorem separate_jobs (hi : SplitOrigins) {P : Source} (hs : Charges P) :
    SeparateJobs P := by
  rintro r ⟨g,w⟩ hw x hx y hy hn b
  exact (kept_le (hs r g) (keptAt g w) b (x,y)).trans
    (separate_cap hi allSelected hw hx hy hn b)

theorem both_jobs (hi : InitialBills) (hs : SplitOrigins) {P : Source} (h : Charges P) :
    CommonJobs P ∧ SeparateJobs P := ⟨common_jobs hi h,separate_jobs hs h⟩

end
end OddCoverBridge26
#print axioms OddCoverBridge26.both_jobs
