import Envelope16
import Cache17

/-! In stage zero, either using a varying leading site or a fixed site,
the first positive horizontal layer no longer depends on the vertex row.
After the first cut the same assertion starts at layer two. -/
namespace OddCoverAxes
open Finset OddCoverShape OddCoverLive OddCoverGroups OddCoverCoarse OddCoverInteger
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000
variable {F : Frame}

def xLimit (s : ℕ) := if s = 0 then 1 else 2

structure Choices (F : Frame) where
  site : Cube → Site F
  stage : ℕ
  horizontal : ∀ p q : Cube, p.1 = q.1 → ∀ z : Grid,
    x6 (site p) stage z p.1 = x6 (site q) stage z q.1
  vertical : ∀ p q : Cube, p.2 = q.2 → ∀ z : Grid,
    y20 (site p) stage z p.2 = y20 (site q) stage z q.2

def early (F : Frame) : Choices F where
  site := leadingSite F
  stage := 0
  horizontal := by intro p q hp z; simp only [leadingSite,x6,hp]
  vertical := by intro p q hp z; simp only [leadingSite,y20,hp]

def fixed (S : Site F) (s : ℕ) : Choices F where
  site := fun _ => S
  stage := s
  horizontal := by intro p q h z; rw [h]
  vertical := by intro p q h z; rw [h]

lemma x6_small (S : Site F) (z : Grid) (i : Row) : x6 S 0 z i ≤ 3 := by
  unfold x6
  simp only [lt_self_iff_false,false_and,if_false,add_zero]
  split_ifs <;> decide

lemma Choices.x_eq (C : Choices F) (z : Grid) (p q : Cube) (u : ℕ)
    (h : u < xLimit C.stage → p.1 = q.1) :
    numX (x6 (C.site p) C.stage z p.1) u = numX (x6 (C.site q) C.stage z q.1) u := by
  by_cases h' : u < xLimit C.stage
  · rw [C.horizontal p q (h h') z]
  rcases u with _|_|u
  · unfold xLimit at h'; split at h' <;> omega
  · have he : C.stage = 0 := by unfold xLimit at h'; split at h' <;> omega
    rw [he,numX,numX,Nat.sub_eq_zero_of_le ((x6_small ..).trans (by decide : 3 ≤ 4)),
      Nat.sub_eq_zero_of_le ((x6_small ..).trans (by decide : 3 ≤ 4))]
  · rfl

lemma Choices.w_eq (C : Choices F) (P : Price) (u v : ℕ) (p q : Cube)
    (hx : u < xLimit C.stage → p.1 = q.1) (hy : v = 0 → p.2 = q.2) :
    weighted (C.site p) C.stage (vertexCode p) P u v =
    weighted (C.site q) C.stage (vertexCode q) P u v := by
  funext z n
  simp only [weighted,scale,Equiv.symm_apply_apply,C.x_eq z p q u hx]
  cases v with
  | zero => rw [C.vertical _ _ (hy rfl) _]
  | succ v => rfl

def coarseLayer (C : Choices F) (P : Price) (j : Marks) : LayerTable :=
  fun u v p => OddCoverInteger.first (C.site p) C.stage (vertexCode p) P j u v

def refinedLayer (C : Choices F) (P : Price) (j : Marks) (y : Grid) : LayerTable :=
  fun u v p => OddCoverInteger.second (C.site p) C.stage (vertexCode p) P j u v y

lemma coarse_indep (C : Choices F) (P : Price) (j : Marks) :
    Independent (xLimit C.stage) (coarseLayer C P j) := by
  intro u v p q hx hy
  simp only [coarseLayer,OddCoverInteger.first,C.w_eq P u v p q hx hy]

lemma refined_indep (C : Choices F) (P : Price) (j : Marks) (y : Grid) :
    Independent (xLimit C.stage) (refinedLayer C P j y) := by
  intro u v p q hx hy
  simp only [refinedLayer,OddCoverInteger.second,C.w_eq P u v p q hx hy]

theorem rawShort_eq (F : Frame) (P : Price) (j : Marks) (p : Cube) :
    rawShort F 12 9 P j p = (cut 1 11 8 (coarseLayer (early F) P j)).eval p :=
  ((coarse_indep (early F) P j).eval 11 8 p).symm

theorem rawPeak_eq (F : Frame) (P : Price) (p : Cube) :
    rawPeak F 12 9 P p = cutMax 1 11 8 (coarseLayer (early F) P) p :=
  (cutMax_eq (coarse_indep (early F) P) 11 8 p).symm

end
end OddCoverAxes
#print axioms OddCoverAxes.coarse_indep
#print axioms OddCoverAxes.refined_indep
#print axioms OddCoverAxes.rawPeak_eq
