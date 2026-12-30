import LayerKeys17

/-! Exact cached maxima for arbitrary prices at every stage. Both the
coarse and refined costs may reuse the four tables. A refinement remains
a maximum over one common cell after summing all the layers. -/
namespace OddCoverAxes
open Finset OddCoverShape OddCoverLive OddCoverGroups OddCoverCoarse OddCoverInteger
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {F : Frame}

def saved (s : ℕ) (T : LayerTable) : Slices :=
  cut (xLimit s) (12-xLimit s) 8 T

lemma saved_eq (s : ℕ) {T : LayerTable} (h : Independent (xLimit s) T) (p : Cube) :
    (saved s T).eval p = ∑ u ∈ range 12, ∑ v ∈ range 9, T u v p := by
  have hl : xLimit s ≤ 12 := by unfold xLimit; split <;> decide
  rw [saved,h.eval,uncached,Nat.add_sub_of_le hl]

def pickup (S : Site F) (s : ℕ) (P : Price) (j : Marks) (p : Cube) :=
  let A := saved s (coarseLayer (fixed S s) P j)
  let B := fun y => saved s (refinedLayer (fixed S s) P j y)
  min (A.eval p) (F.active.sup (fun y => (B y).eval p))

theorem firstSum_eq (S : Site F) (s : ℕ) (P : Price) (j : Marks) (p : Cube) :
    firstSum S s 12 9 (vertexCode p) P j =
      (saved s (coarseLayer (fixed S s) P j)).eval p :=
  (saved_eq s (coarse_indep (fixed S s) P j) p).symm

theorem secondSum_eq (S : Site F) (s : ℕ) (P : Price) (j : Marks) (p : Cube) :
    secondSum S s 12 9 (vertexCode p) P j =
      F.active.sup (fun y => (saved s (refinedLayer (fixed S s) P j y)).eval p) := by
  apply sup_congr rfl
  exact fun y _ => (saved_eq s (refined_indep (fixed S s) P j y) p).symm

theorem cap_eq (S : Site F) (s : ℕ) (P : Price) (j : Marks) (p : Cube) :
    OddCoverInteger.cap S s 12 9 (vertexCode p) P j = pickup S s P j p := by
  rw [OddCoverInteger.cap,firstSum_eq,secondSum_eq]
  rfl

theorem peak_eq (S : Site F) (s : ℕ) (P : Price) (p : Cube) :
    peakN S s 12 9 (vertexCode p) P = marksMax (fun j => pickup S s P j p) := by
  rw [peakN,marksMax_eq]
  exact sup_congr rfl (fun j _ => cap_eq S s P j p)

def ifNeeded (bound a : ℕ) (fallback : Unit → ℕ) : Bool :=
  if a ≤ bound then true else decide (fallback () ≤ bound)

lemma ifNeeded_eq (bound a : ℕ) (fallback : Unit → ℕ) :
    ifNeeded bound a fallback = true ↔ min a (fallback ()) ≤ bound := by
  rw [ifNeeded,min_le_iff]
  split_ifs <;> simp_all

def thresholdCheck (S : Site F) (s : ℕ) (P : Price) (p : Cube) (B : ℕ) (j : Marks) :=
  ifNeeded B ((saved s (coarseLayer (fixed S s) P j)).eval p)
    (fun _ => F.active.sup (fun y => (saved s (refinedLayer (fixed S s) P j y)).eval p))

theorem peak_le_iff (S : Site F) (s : ℕ) (P : Price) (p : Cube) (B : ℕ) :
    peakN S s 12 9 (vertexCode p) P ≤ B ↔
      ∀ j, thresholdCheck S s P p B j = true := by
  simp only [peak_eq,marksMax_le,thresholdCheck,ifNeeded_eq,pickup]

end
end OddCoverAxes
#print axioms OddCoverAxes.peak_eq
#print axioms OddCoverAxes.peak_le_iff
