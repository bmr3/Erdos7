import SliceDefs26
import Core26

/-! Recover the exact four-slice sums, including arbitrary subsets of
the kept rows and columns. The separate case needs only the monotonicity
of maxima under restriction, so no geometry of a discarded mark is assumed. -/
namespace OddCoverBridge26
open Finset OddCoverShape OddCoverGroups OddCoverRows18 OddCoverCols20 OddCoverSlots
open OddCoverPacked OddCoverReplay24 OddCoverReplay25 OddCoverSymmetry25
open OddCoverInteger OddCoverAxes
noncomputable section
open scoped Classical
set_option maxHeartbeats 3000000
set_option maxRecDepth 60000
set_option Elab.async false
attribute [local irreducible] OddCoverBatch21.price selected20 OddCoverSum21.select frame16

theorem cut_mono {A B : LayerTable} (p : Places)
    (h : ∀ u < 12, ∀ v < 9, ∀ q, A u v q ≤ B u v q) :
    (cut 1 11 8 A).eval p ≤ (cut 1 11 8 B).eval p := by
  simp only [Slices.eval,cut,sumN_eq]
  refine Nat.add_le_add (Nat.add_le_add ?_ ?_) (Nat.add_le_add ?_ ?_)
  · exact sum_le_sum fun u hu => h u ((mem_range.mp hu).trans (by decide)) 0 (by decide) _
  · exact sum_le_sum fun u hu => sum_le_sum fun v hv => h u
      ((mem_range.mp hu).trans (by decide)) (v+1) (by have := mem_range.mp hv; omega) _
  · exact sum_le_sum fun u hu => h (1+u) (by have := mem_range.mp hu; omega) 0 (by decide) _
  · exact sum_le_sum fun u hu => sum_le_sum fun v hv => h (1+u)
      (by have := mem_range.mp hu; omega) (v+1) (by have := mem_range.mp hv; omega) _

lemma layer_invariant (g : ℕ) (D : ℕ → Curve) (p q : Places) (u v : ℕ)
    (hx : u < 1 → p.1 = q.1) (hy : v = 0 → p.2 = q.2) :
    rate g D p u v = rate g D q u v := by
  funext z n
  have x : topX (rowUnit p z) u = topX (rowUnit q z) u := by
    cases u with
    | zero => rw [rowUnit,rowUnit,hx (by decide)]
    | succ u => cases u <;> rfl
  have y : topY (colUnit (frame16 (g/560)).b p z) v =
      topY (colUnit (frame16 (g/560)).b q z) v := by
    cases v with
    | zero => rw [colUnit,colUnit,hy rfl]
    | succ v => rfl
  simp only [rate,factor,x,y]

def cached (g : ℕ) (P : Places → Table) (q : Quad) : LayerTable :=
  fun u v p => commonAt g (P p) q u v

def restricted (g : ℕ) (P : Places → Table) (K : Places → Finset Places) (b : Fin 2) :
    LayerTable :=
  fun u v p => up ((K p).sup (candidate (frame16 (g/560)) (P p u v) b u v)) (denX u * denY v)

theorem cache_le {g : ℕ} {D : ℕ → Curve} {P : Places → Table}
    (hs : ∀ p, Agree g (P p) (rate g D p)) (q : Quad) (p : Places) :
    (cut 1 11 8 (cached g P q)).eval p ≤ markedBill g (rate g D p) q := by
  have hi : Independent 1 (cached g (rate g D) q) := by
    intro u v p q' hx hy
    simp only [cached,commonAt,layer_invariant g D p q' u v hx hy]
  refine le_trans (cut_mono (B := cached g (rate g D) q) p ?_) (le_of_eq (hi.eval 11 8 p))
  intro u hu v hv t
  simp only [cached,commonAt,(hs t).coarse_eq hu hv q,le_refl]

theorem kept_le {g : ℕ} {D : ℕ → Curve} {P : Places → Table}
    (hs : ∀ p, Agree g (P p) (rate g D p)) (K : Places → Finset Places)
    (b : Fin 2) (p : Places) :
    (cut 1 11 8 (restricted g P K b)).eval p ≤ branchBill g (rate g D p) b := by
  let B : LayerTable := fun u v t => freeAt g (rate g D t) b u v
  have hi : Independent 1 B := by
    intro u v p q hx hy
    simp only [B,freeAt,layer_invariant g D p q u v hx hy]
  refine le_trans (cut_mono (B := B) p ?_) (le_of_eq (hi.eval 11 8 p))
  intro u hu v hv t
  simp only [B,freeAt,restricted,up]
  apply Nat.div_le_div_right
  apply Nat.sub_le_sub_right
  apply Nat.add_le_add_right
  refine Finset.sup_le fun i _ => ?_
  rw [(hs t).candidate_eq hu hv]
  exact Finset.le_sup (mem_univ i)

end
end OddCoverBridge26
#print axioms OddCoverBridge26.cache_le
#print axioms OddCoverBridge26.kept_le
