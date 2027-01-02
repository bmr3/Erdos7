import PaidZero26
import Fiber26
import SparseInitial26

/-! The remaining two finite obligations. Group zero and every common
corner are discharged by the imported kernel computations. -/
namespace LocalBridge26
open Finset OddCoverReplay24 OddCoverReplay25 OddCoverShape OddCoverGroups OddCoverInteger
open OddCoverRows18 OddCoverSymmetry25 OddCoverCols20 OddCoverBridge26 OddCoverSlots
open CommonCorner26
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 50000
set_option Elab.async false
attribute [local irreducible] IndependentData OddCoverBatch21.price OddCoverSum21.select

def Remaining : Prop :=
  ∀ xs ∈ IndependentData, ∀ e ∈ xs, e.g ≠ 0 → ∀ b : Fin 2, e.key = b.val → Axes e b

theorem independent (h : Remaining) : Splits IndependentData := by
  intro xs hx e he j hj hz b hb
  by_cases hg : e.g = 0
  · exact split_zero hx he hg hj hb
  · exact recover (h xs hx e he hg b hb) hj hz

theorem origins (h : Remaining) : SplitOrigins := by
  intro xs hx e he j hj hz b hb
  exact split_piece_bound (allIndependent xs hx e he) (independent h xs hx e he j hj hz b hb)

theorem initial (h : Remaining) (hr : CommonCorner26.Residual) : InitialBills :=
  initial_sparse (independent h) hr

theorem jobs (h : Remaining) (hr : CommonCorner26.Residual) :
    CommonJobs initialTable ∧ SeparateJobs initialTable :=
  initial_jobs (initial h hr) (origins h)

theorem original (h : Remaining) (hr : CommonCorner26.Residual) (P : Source)
    (he : ∀ r g p u v i c, cell (frame16 (g/560)) (P r g p u v) (i,c) =
      fun n => factor (frame16 (g/560)) p u v (i,c) * OddCoverRows18.curve r (mass g i c) n) :
    CommonJobs P ∧ SeparateJobs P :=
  initial_scaled (initial h hr) (origins h) P he
end
end LocalBridge26
#print axioms LocalBridge26.initial
#print axioms LocalBridge26.jobs
#print axioms LocalBridge26.original
