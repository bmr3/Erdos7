import Cutoff15
import Peaks15

/-! Replace every spatial peak by the first U × V layers.
The error is linear in the total slope and includes both terminal atoms. -/
namespace OddCoverGroups
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverAnalytic
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 6500
variable {n : ℕ} {d : Table n} {F : Frame} {P : LowPositions n} {K : Finset (Fin n)}
   {w : Tail7} {L : Tariff}

lemma Positive.const_apply (h : Positive L) (x : ℝ) :
    L (fun _ => x) = L (fun _ => 1) * x := by
  simpa only [mul_one,one_mul,zero_mul,add_zero,mul_comm x] using
    h.linear x 0 (fun _ => 1) (fun _ => 0)

lemma Positive.const_nn (h : Positive L) : 0 ≤ L (fun _ => 1) := by
  have ha : L (fun _ => 0) ≤ L (fun _ => 1) := h.order fun _ => zero_le_one
  simpa only [h.const_apply 0,mul_zero] using ha

lemma Positive.slope_bound (h : Positive L) (x : ℝ) (hx : 0 ≤ x) :
    L (ramp x) ≤ L (fun _ => 1)*x := by
  rw [← h.const_apply]
  exact h.order fun i => max_le (sub_le_self _ (Nat.cast_nonneg i)) hx

def slope (F : Frame) (T : Grid → Tariff) :=
  F.active.sup' F.inhabited_active fun z => T z (fun _ => 1)

lemma slope_nn (F : Frame) (T : Grid → Tariff) (hT : ∀ z, Positive (T z)) :
    0 ≤ slope F T := by
  obtain ⟨z,hz⟩ := F.inhabited_active
  exact (hT z).const_nn.trans (le_sup' (fun z => T z (fun _ => 1)) hz)

lemma ramp_le_slope (F : Frame) (T : Grid → Tariff) (hT : ∀ z, Positive (T z))
    (z : Grid) (hz : z ∈ F.active) (x : ℝ) (hx : 0 ≤ x) :
    T z (ramp x) ≤ slope F T*x :=
  ((hT z).slope_bound x hx).trans
    (mul_le_mul_of_nonneg_right (le_sup' (fun z => T z (fun _ => 1)) hz) hx)

def short (D : Site F) (s U V : ℕ) (k : Fin 140) (T : Grid → Tariff) (q : Quad) :=
  D.shortBound s U V k (fun z x => T z (ramp x)) q

lemma short_upper (D : Site F) (s a b U V : ℕ) (k : Fin 140)
    (hU : U ≤ a+1) (hV : V ≤ b+1) (A : CofactorMarks F d (liftLow P) w)
    (T : Grid → Tariff) (hT : ∀ z, Positive (T z))
    (g : Grid → ℕ → ℕ → ℝ)
    (hg : ∀ z ∈ F.active, ∀ u v, g z u v ≤ T z (ramp (A.load u v z))) :
    total D s a b k g ≤
      short D s U V k T A.quad + slope F T * edgeTail F.active.card U V :=
  le_trans (sum_le_sum fun z hz => D.charge_mono s z a b k (fun u _ v _ => hg z hz u v))
    (A.spatial_cut D s a b U V k hU hV (fun z _ => (hT z).convex)
      (slope_nn F T hT) (ramp_le_slope F T hT))

theorem short_by_cofactor (D : Site F) (s a b U V : ℕ) (k : Fin 140)
    (hU : U ≤ a+1) (hV : V ≤ b+1) (A : CofactorMarks F d (liftLow P) w)
    (T : Grid → Tariff) (hT : ∀ z, Positive (T z))
    (g : Grid → ℕ → ℕ → ℝ) (hg : ∀ z ∈ F.active, ∀ u v, g z u v ≤ A.load u v z) :
    total D s a b k (fun z u v => T z (ramp (g z u v))) ≤
      short D s U V k T A.quad + slope F T * edgeTail F.active.card U V :=
  short_upper D s a b U V k hU hV A T hT _
    (fun z hz u v => (hT z).mono (hg z hz u v))

def shortPeak (D : Site F) (s U V : ℕ) (k : Fin 140) (T : Grid → Tariff) :=
  univ.sup' (univ_nonempty : (univ : Finset Quad).Nonempty) (short D s U V k T)

def shortFixed (j l : Quad) (D : Site F) (s U V : ℕ) (k : Fin 140) (W : Rule) (e : ℕ) :=
  if e = 0 then short D s U V k (before W e) j
  else if e = 1 then short D s U V k (before W e) l
  else shortPeak D s U V k (before W e)

def shortPeaks (D : Site F) (s U V : ℕ) (d : Table n) (K : Finset (Fin n)) (j l : Quad)
    (W : Rule) (k : Fin 140) :=
  (∑ e ∈ range (height7 d), shortFixed j l D s U V k W e) +
  ∑ i ∈ K, shortPeak D s U V k (after d W i)

def slopes (F : Frame) (d : Table n) (K : Finset (Fin n)) (W : Rule) :=
  (∑ e ∈ range (height7 d), slope F (before W e)) +
  ∑ i ∈ K, slope F (after d W i)

theorem vertex_short_peaks (D : Site F) (s a b U V : ℕ) (k : Fin 140)
    (hU : U ≤ a+1) (hV : V ≤ b+1) (W : Rule) (hk : Reps d K)
    (hi : Function.Injective d) (A : Placement F d P)
    (hW : Observes F W (A (powerTail 0)).quad (A (powerTail 1)).quad) :
    D.vertex a b d P s W k ≤
    shortPeaks D s U V d K (A (powerTail 0)).quad (A (powerTail 1)).quad W k +
      slopes F d K W * edgeTail F.active.card U V := by
  rw [vertex_split D s a b k W hk P,shortPeaks,slopes,add_mul,add_add_add_comm,
    sum_mul,sum_mul,← sum_add_distrib,← sum_add_distrib]
  refine add_le_add (sum_le_sum fun e _ => ?_) (sum_le_sum fun i _ => ?_)
  · refine (short_by_cofactor D s a b U V k hU hV (A (powerTail e))
      (before W e) (before_pos W e)
      (fun z u v => completed7 d (layerMask d P F z u v) (W.x z).val (W.y z).val e)
      (fun _ hz u v => first_load A hi W hW e u v hz)).trans (add_le_add ?_ le_rfl)
    unfold shortFixed
    split_ifs with he hl
    · subst e;exact le_rfl
    · subst e;exact le_rfl
    · exact le_sup' _ (mem_univ _)
  · refine (short_by_cofactor D s a b U V k hU hV (A (tail7 d i))
      (after d W i) (after_pos d W i)
      (fun z u v => groupCount d (layerMask d P F z u v) i)
      (fun _ hz u v => group_load A hi i u v hz)).trans ?_
    exact add_le_add (le_sup' _ (mem_univ _)) le_rfl

end
end OddCoverGroups
#print axioms OddCoverGroups.short_upper
#print axioms OddCoverGroups.vertex_short_peaks
