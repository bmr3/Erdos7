import Components26
import Core26

/-! Pay each nonempty fiber at its minimum unmasked payment. -/
namespace LocalBridge26
open OddCoverReplay24 OddCoverReplay25 OddCoverShape OddCoverGroups OddCoverInteger
open OddCoverRows18 OddCoverSymmetry25 OddCoverCols20 OddCoverBridge26 Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 4000000
set_option maxRecDepth 40000
set_option Elab.async false
attribute [local irreducible] OddCoverBatch21.price frame16

def fiber {α : Type} (e : Entry) (axis : Places → α) (a : α) : Finset ℕ :=
  (range 140).filter (fun j => digit e.aux j = 0 ∧ axis (normalize e.g (decodeV16 j)) = a)

def minimum {α : Type} (e : Entry) (axis : Places → α) (a : α)
    (h : (fiber e axis a).Nonempty) (k : ℕ) :=
  (fiber e axis a).inf' h (fun j => piece e.amounts j k)

def F (e : Entry) (b : Fin 2) (p : Places) := freeAt e.g (rate e.g (OddCoverReplay25.curve e.tag) p) b

def pos (e : Entry) (b : Fin 2) (p : Places) :=
  rowSum (F e b p) + insideSum (F e b p)

structure Axes (e : Entry) (b : Fin 2) : Prop where
  index : ∃ i : Fin 39, plane e.tag = i.val
  corner : ∀ p : Places, ∀ h : (fiber e id p).Nonempty, F e b p 0 0 ≤ minimum e id p h 0
  side : ∀ y : VertY, ∀ h : (fiber e Prod.snd y).Nonempty, ∀ u < 11,
    F e b (0,y) (u+1) 0 ≤ minimum e Prod.snd y h (u+1)
  positive : ∀ x : Row, ∀ h : (fiber e Prod.fst x).Nonempty,
    pos e b (x,(0,0)) ≤ minimum e Prod.fst x h 12

lemma sameY (e : Entry) (b : Fin 2) (p : Places) (u : ℕ) :
    F e b p (u+1) 0 = F e b (0,p.2) (u+1) 0 := by
  have he : rate e.g (OddCoverReplay25.curve e.tag) p (u+1) 0 =
      rate e.g (OddCoverReplay25.curve e.tag) (0,p.2) (u+1) 0 := by
    funext z n
    cases u <;> simp only [rate,factor,OddCoverAxes.topX,OddCoverAxes.colUnit]
  unfold F freeAt
  rw [he]

lemma sameX (e : Entry) (b : Fin 2) (p : Places) :
    pos e b p = pos e b (p.1,(0,0)) := by
  have he (u v : ℕ) : F e b p u (v+1) = F e b (p.1,(0,0)) u (v+1) := by
    have ht : rate e.g (OddCoverReplay25.curve e.tag) p u (v+1) =
        rate e.g (OddCoverReplay25.curve e.tag) (p.1,(0,0)) u (v+1) := by
      funext z n
      simp only [rate,factor,OddCoverAxes.rowUnit,OddCoverAxes.topY]
    unfold F freeAt
    rw [ht]
  unfold pos rowSum insideSum
  simp only [he]

lemma transport (e : Entry) (b : Fin 2) (p : Places) {u v : ℕ} (hu : u < 12) (hv : v < 9) :
    F e b p u v = F e b (normalize e.g p) u v := by
  obtain ⟨T,ht⟩ := normalize_action e.g p
  unfold F
  rw [T.transport_freeAt (T.relates_rate _ _) b hu hv,ht]

lemma transport_pos (e : Entry) (b : Fin 2) (p : Places) :
    pos e b p = pos e b (normalize e.g p) := by
  unfold pos rowSum insideSum
  refine congrArg₂ Nat.add (sum_congr rfl fun v hv => ?_)
    (sum_congr rfl fun u hu => sum_congr rfl fun v hv => ?_)
  · exact transport e b p (by decide) (Nat.succ_lt_succ (mem_range.mp hv))
  · exact transport e b p (Nat.succ_lt_succ (mem_range.mp hu)) (Nat.succ_lt_succ (mem_range.mp hv))

lemma at_fiber {α : Type} {e : Entry} {j : ℕ} (hj : j < 140) (hz : digit e.aux j = 0)
    (axis : Places → α) : j ∈ fiber e axis (axis (normalize e.g (decodeV16 j))) :=
  mem_filter.mpr ⟨mem_range.mpr hj,hz,rfl⟩

theorem recover {e : Entry} {b : Fin 2} (h : Axes e b) {j : ℕ}
    (hj : j < 140) (hz : digit e.aux j = 0) : SplitPieces e j b := by
  have H (u : ℕ) (hu : u < 12) : F e b (decodeV16 j) u 0 ≤ piece e.amounts j u := by
    rw [transport e b _ hu (by decide)]
    cases u with
    | zero =>
      have hj' := at_fiber hj hz id
      exact (h.corner _ ⟨j,hj'⟩).trans (inf'_le _ hj')
    | succ u =>
      rw [sameY]
      have hj' := at_fiber hj hz Prod.snd
      exact (h.side _ ⟨j,hj'⟩ u (Nat.lt_of_succ_lt_succ hu)).trans (inf'_le _ hj')
  have H' : pos e b (decodeV16 j) ≤ piece e.amounts j 12 := by
    rw [transport_pos, sameX]
    have hj' := at_fiber hj hz Prod.fst
    exact (h.positive _ ⟨j,hj'⟩).trans (inf'_le _ hj')
  obtain ⟨i,hi⟩ := h.index
  have ht : OddCoverReplay25.curve e.tag = lane i := by
    funext a n
    simp only [OddCoverReplay25.curve,lane,hi]
  unfold pos F at H'
  unfold F at H
  rw [ht] at H H'
  refine ⟨i,hi,fun u hu => ?_,H'⟩
  rw [← singleEdge_eq _ _ _ _ hu]
  exact H u hu

end
end LocalBridge26
#print axioms LocalBridge26.recover
