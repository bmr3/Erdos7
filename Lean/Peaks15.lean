import LoadLink15

/-! At most two observed codes survive. For every other cofactor the
spatial maximization is independent. No maximization before summing
over the levels of the preceding axes is needed. -/
namespace OddCoverGroups
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverAnalytic
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 7000
variable {n : ℕ} {d : Table n} {F : Frame} {P : LowPositions n} {K : Finset (Fin n)}

theorem vertex_split (D : Site F) (s a b : ℕ) (k : Fin 140)
    (W : Rule) (hk : Reps d K) (P : LowPositions n) :
    D.vertex a b d P s W k =
    (∑ e ∈ range (height7 d), total D s a b k (fun z u v =>
      before W e z (ramp (completed7 d (layerMask d P F z u v) (W.x z).val (W.y z).val e)))) +
    ∑ i ∈ K, total D s a b k (fun z u v =>
      after d W i z (ramp (groupCount d (layerMask d P F z u v) i))) := by
  change total D s a b k (fun z u v => W.rate z d (layerMask d P F z u v)) = _
  simp_rw [rate_eq hk]
  rw [total_add,total_sum,total_sum]

theorem vertex_bound (D : Site F) (s a b : ℕ) (k : Fin 140)
    (W : Rule) (hk : Reps d K) (hi : Function.Injective d) (A : Placement F d P)
    (hW : Observes F W (A (powerTail 0)).quad (A (powerTail 1)).quad) :
    D.vertex a b d P s W k ≤
    (∑ e ∈ range (height7 d), bound D s a b k (before W e) (A (powerTail e)).quad) +
    ∑ i ∈ K, bound D s a b k (after d W i) (A (tail7 d i)).quad := by
  rw [vertex_split D s a b k W hk P]
  refine add_le_add (sum_le_sum fun e _ => ?_) (sum_le_sum fun i _ => ?_)
  · exact by_cofactor D s a b k (A (powerTail e)) (before W e) (before_pos W e)
      (fun z u v => completed7 d (layerMask d P F z u v) (W.x z).val (W.y z).val e)
      (fun _ hz u v => first_load A hi W hW e u v hz)
  · exact by_cofactor D s a b k (A (tail7 d i)) (after d W i) (after_pos d W i)
      (fun z u v => groupCount d (layerMask d P F z u v) i)
      (fun _ hz u v => group_load A hi i u v hz)

def peak (D : Site F) (s a b : ℕ) (k : Fin 140) (L : Grid → Tariff) :=
  univ.sup' (univ_nonempty : (univ : Finset Quad).Nonempty) (bound D s a b k L)

def fixedPeak (j l : Quad) (D : Site F) (s a b : ℕ) (k : Fin 140) (W : Rule) (e : ℕ) :=
  if e = 0 then bound D s a b k (before W e) j
  else if e = 1 then bound D s a b k (before W e) l
  else peak D s a b k (before W e)

def sumPeaks (D : Site F) (s a b : ℕ) (d : Table n) (K : Finset (Fin n)) (j l : Quad)
    (W : Rule) (k : Fin 140) :=
  (∑ e ∈ range (height7 d), fixedPeak j l D s a b k W e) +
  ∑ i ∈ K, peak D s a b k (after d W i)

theorem vertex_peaks (D : Site F) (s a b : ℕ) (k : Fin 140)
    (W : Rule) (hk : Reps d K) (hi : Function.Injective d) (A : Placement F d P)
    (hW : Observes F W (A (powerTail 0)).quad (A (powerTail 1)).quad) :
    D.vertex a b d P s W k ≤
    sumPeaks D s a b d K (A (powerTail 0)).quad (A (powerTail 1)).quad W k := by
  refine (vertex_bound D s a b k W hk hi A hW).trans (add_le_add
    (sum_le_sum fun e _ => ?_) (sum_le_sum fun i _ => le_sup' _ (mem_univ _)))
  unfold fixedPeak
  split_ifs with he hl
  · subst e;exact le_rfl
  · subst e;exact le_rfl
  · exact le_sup' _ (mem_univ _)

end
end OddCoverGroups
#print axioms OddCoverGroups.vertex_split
#print axioms OddCoverGroups.vertex_bound
#print axioms OddCoverGroups.vertex_peaks
