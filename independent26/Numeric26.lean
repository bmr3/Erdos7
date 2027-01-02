import Indices26
import Reduced26

/-! The three fiber comparisons characterize the original split obligation.
All price identifiers are checked independently of the inequalities. -/
namespace LocalBridge26
open OddCoverReplay24 OddCoverReplay25 OddCoverSymmetry25 OddCoverShape OddCoverCols20
open OddCoverInteger OddCoverGroups OddCoverBridge26 CommonCorner26 Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 90000000
set_option maxRecDepth 50000
set_option Elab.async false
attribute [local irreducible] IndependentData OddCoverBatch21.price OddCoverSum21.select

lemma fiber_mem {α : Type} {e : Entry} {axis : Places → α} {a : α} {j : ℕ}
    (h : j ∈ fiber e axis a) :
    j ∈ range 140 ∧ digit e.aux j = 0 ∧ axis (normalize e.g (decodeV16 j)) = a :=
  mem_filter.mp h

structure Numeric (e : Entry) (b : Fin 2) : Prop where
  corner : ∀ p : Places, ∀ h : (fiber e id p).Nonempty, F e b p 0 0 ≤ minimum e id p h 0
  side : ∀ y : VertY, ∀ h : (fiber e Prod.snd y).Nonempty, ∀ u < 11,
    F e b (0,y) (u+1) 0 ≤ minimum e Prod.snd y h (u+1)
  positive : ∀ x : Row, ∀ h : (fiber e Prod.fst x).Nonempty,
    pos e b (x,(0,0)) ≤ minimum e Prod.fst x h 12

def OpenAxes : Prop :=
  ∀ xs ∈ IndependentData, ∀ e ∈ xs, e.g ≠ 0 → ∀ b : Fin 2, e.key = b.val → Numeric e b

theorem attach (h : OpenAxes) : Remaining := by
  intro xs hx e he hg b hb
  have hi := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp indices _ hx) _ he)
  have hn := h xs hx e he hg b hb
  exact ⟨⟨⟨plane e.tag,hi⟩,rfl⟩,hn.corner,hn.side,hn.positive⟩

theorem iff_split : OpenAxes ↔ Splits IndependentData := by
  refine ⟨fun h => independent (attach h),?_⟩
  intro h xs hx e he _ b hb
  have hs (j : ℕ) (hj : j ∈ range 140) (hz : digit e.aux j = 0) :=
    h xs hx e he j (mem_range.mp hj) hz b hb
  constructor
  · intro p hp
    apply Finset.le_inf'
    intro j hj
    obtain ⟨hj,hz,heq⟩ := fiber_mem hj
    change normalize _ _ = p at heq
    rw [← heq,← transport e b _ (by decide : 0 < 12) (by decide : 0 < 9)]
    exact getY (hs j hj hz) 0 (by decide)
  · intro y hy u hu
    apply Finset.le_inf'
    intro j hj
    obtain ⟨hj,hz,heq⟩ := fiber_mem hj
    rw [← heq,← sameY,← transport e b _ (Nat.succ_lt_succ hu) (by decide : 0 < 9)]
    exact getY (hs j hj hz) _ (Nat.succ_lt_succ hu)
  · intro x hx'
    apply Finset.le_inf'
    intro j hj
    obtain ⟨hj,hz,heq⟩ := fiber_mem hj
    rw [← heq,← sameX,← transport_pos]
    exact getX (hs j hj hz)

theorem initial_numeric (h : OpenAxes) (hr : CommonCorner26.Reduced) :
    InitialBills ∧ SplitOrigins ∧ CommonJobs initialTable ∧ SeparateJobs initialTable :=
  let hi := initial_reduced (iff_split.mp h) hr
  let ho := origins (attach h)
  ⟨hi,ho,initial_jobs hi ho⟩

end
end LocalBridge26
#print axioms LocalBridge26.indices
#print axioms LocalBridge26.iff_split
#print axioms LocalBridge26.initial_numeric
