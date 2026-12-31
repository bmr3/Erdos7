import MatchInner21
import RunInner21
import Free21

namespace OddCoverBatch21
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverGroups OddCoverSlots
  OddCoverCoarse OddCoverInteger OddCoverSummary OddCoverPacked OddCoverBits20
  OddCoverRows18 OddCoverRows19 OddCoverAxes
open scoped Classical
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
attribute [local irreducible] price tag offer result valid maps18 plain19 selected20
open OddCoverFree21 OddCoverClosure20
variable {r : Profile15} {g w : ℕ}

theorem checks (hw : (g,w) ∈ plans19 r) : valid g = true ∧ test (g,w) = true := by
  unfold plans19 at hw
  split at hw
  · exact ⟨List.all_eq_true.mp plain_valid _ hw,List.all_eq_true.mp plain _ hw⟩
  · exact ⟨List.all_eq_true.mp mapped_valid _ hw,List.all_eq_true.mp mapped _ hw⟩

lemma marks_exact (hw : (g,w) ∈ plans19 r) :
    (kept w 0).toFinset ×ˢ retain20 g (0,0,0) = (marks g w).toFinset := by
  ext ⟨i,y⟩
  simp [marks,retain20,(checks hw).1]

theorem layer_exact (hw : (g,w) ∈ plans19 r) (b : Fin 2) (p : Places)
    (u v : ℕ) (hu : u < 11) (hv : v < 8) :
    freeLayer20 (frame16 (g/560)) (terms g r) b (1+u) (v+1) p =
      slot (level (optimum g w b) u v) (tag r) := by
  rw [free_indep20 _ _ _ _ _ p (0,0,0) (by omega) (by omega),
    free_layer_eq20 good20 hw _ _ _ _ (by omega) (by omega),
    ← (level_ok (optimum_slots offer_small g w b).1 hu hv (tag_lt r)).1]
  change up (((kept w 0).toFinset ×ˢ retain20 g (0,0,0)).sup
    (candidate (frame16 (g/560)) (charge r g u v) b (1+u) (v+1))) _ =
    up (weight u * slot _ (lane r u v)) _
  rw [marks_exact hw,(optimum_slots offer_small g w b).2 _ (lane_lt hu hv),dist_sup]
  exact congrArg (fun f : Places → ℕ => up ((marks g w).toFinset.sup f) (denX (1+u)*denY (v+1)))
    (funext fun s => score_actual r g u v hu hv b s)

theorem tail_exact (hw : (g,w) ∈ plans19 r) (b : Fin 2) :
    (cut 1 11 8 (reachLayer r g w b)).tail = slot (result g b.val) (tag r) := by
  have ht := (checks hw).2
  simp only [test,Bool.and_eq_true,beq_iff_eq] at ht
  have he : combine (optimum g w b) = result g b.val := by
    fin_cases b
    · exact ht.1
    · exact ht.2
  rw [← he,combine_ok (optimum_slots offer_small g w b).1 (tag_lt r)]
  simp only [cut,sumN_eq]
  refine sum_congr rfl fun u hu => sum_congr rfl fun v hv => ?_
  rw [← layer_eq hw b _ _ _ (by have := mem_range.mp hu; omega)
    (by have := mem_range.mp hv; omega)]
  exact layer_exact hw b _ u v (mem_range.mp hu) (mem_range.mp hv)

def edges (r : Profile15) (g w : ℕ) (b : Fin 2) (p : Places) :=
  let S := cut 1 11 8 (reachLayer r g w b)
  S.corners p + S.rows p.1 + (S.cols p.2 + slot (result g b.val) (tag r))

def Boundary (A : Budget) : Prop :=
  ∀ r, ∀ z ∈ plans19 r, ∀ x ∈ leaders19 z.1, ∀ y ∈ OddCoverCols20.ys z.1,
    (r,z.1,(x,y)) ∉ selected20 → ∀ b : Fin 2, edges r z.1 z.2 b (x,y) ≤ A r z.1 (x,y)

theorem split_iff (A : Budget) : Separate A ↔ Boundary A := by
  rw [separate_iff]
  have he (r : Profile15) (z : ℕ × ℕ) (hz : z ∈ plans19 r) (b : Fin 2) (p : Places) :
      (cut 1 11 8 (reachLayer r z.1 z.2 b)).eval p = edges r z.1 z.2 b p := by
    rw [Slices.eval,tail_exact (g:=z.1) (w:=z.2) hz]
    rfl
  constructor
  · intro h r z hz x hx y hy hn b
    rw [← he r z hz]
    exact h r z hz x hx y hy hn b
  · intro h r z hz x hx y hy hn b
    rw [he r z hz]
    exact h r z hz x hx y hy hn b

end
end OddCoverBatch21
#print axioms OddCoverBatch21.layer_exact
#print axioms OddCoverBatch21.tail_exact
#print axioms OddCoverBatch21.split_iff
