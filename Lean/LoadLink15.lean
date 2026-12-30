import Profiles15
import Spatial15

/-! A single family of placements serves all vertices, layers and choices
of the threshold. In particular the observed discounts are evaluations
of the very same marks as those used for charging 7 and 49. -/
namespace OddCoverGroups
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverAnalytic
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500

variable {n : ℕ} {d : Table n} {F : Frame} {P : LowPositions n} {z : Grid}

abbrev Placement (F : Frame) (d : Table n) (P : LowPositions n) :=
  ∀ w : Tail7, CofactorMarks F d (liftLow P) w

theorem place (F : Frame) (d : Table n) (P : LowPositions n)
    (hi : Function.Injective d) : Nonempty (Placement F d P) :=
  ⟨fun w => Classical.choice (cofactor_marks F d (liftLow P) hi w)⟩

def Observes (F : Frame) (W : Rule) (j i : Quad) : Prop :=
  ∀ z ∈ F.active, (W.x z).val ≤ j.score F z ∧ (W.y z).val ≤ i.score F z

lemma group_load (A : Placement F d P) (hi : Function.Injective d)
    (i : Fin n) (u v : ℕ) (hz : z ∈ F.active) :
    (groupCount d (layerMask d P F z u v) i : ℝ) ≤ (A (tail7 d i)).load u v z := by
  let U := univ.filter fun l => tail7 d l = tail7 d i ∧ layerMask d P F z u v l = 1
  have h := (A (tail7 d i)).load_low hi U (fun _ hl => (mem_filter.mp hl).2.1) u v hz
  have he : (∑ l ∈ U, layerMask d P F z u v l) = U.card := by
    calc
      _ = ∑ _l ∈ U, (1:ℝ) := sum_congr rfl fun _ hl => (mem_filter.mp hl).2.2
      _ = _ := by simp
  exact he.ge.trans h

lemma first_load (A : Placement F d P) (hi : Function.Injective d)
    (W : Rule) (hW : Observes F W (A (powerTail 0)).quad (A (powerTail 1)).quad)
    (e u v : ℕ) (hz : z ∈ F.active) :
    completed7 d (layerMask d P F z u v) (W.x z).val (W.y z).val e ≤
    (A (powerTail e)).load u v z := by
  unfold completed7
  refine max_le ?_ (le_trans (add_le_add le_rfl ?_) ((A _).primary_le u v z))
  · rw [count7,← sum_filter]
    exact (A _).load_low hi _ (fun i h => (power_iff d i e).mpr (mem_filter.mp h)) u v hz
  · obtain ⟨hx,hy⟩ := hW z hz
    rcases e with _|_|e
    · simpa [mark7] using (Nat.cast_le (α:=ℝ)).mpr hx
    · simpa [mark7] using (Nat.cast_le (α:=ℝ)).mpr hy
    · simp [mark7]

def total (D : Site F) (s a b : ℕ) (k : Fin 140) (g : Grid → ℕ → ℕ → ℝ) :=
  ∑ z ∈ F.active, layerCharge D s z a b (g z) k

lemma total_add (D : Site F) (s a b : ℕ) (k : Fin 140) (f g : Grid → ℕ → ℕ → ℝ) :
    total D s a b k (fun z u v => f z u v + g z u v) =
      total D s a b k f + total D s a b k g := by
  simp only [total,layerCharge,mul_add,sum_add_distrib]

lemma total_sum {ι : Type} (D : Site F) (s a b : ℕ) (k : Fin 140) (U : Finset ι)
    (g : ι → Grid → ℕ → ℕ → ℝ) :
    total D s a b k (fun z u v => ∑ i ∈ U, g i z u v) =
      ∑ i ∈ U, total D s a b k (g i) := by
  induction U using Finset.induction_on with
  | empty => simp [total,layerCharge]
  | @insert i S hi ih =>
    simp only [sum_insert hi]
    rw [total_add,ih]

def bound (D : Site F) (s a b : ℕ) (k : Fin 140) (L : Grid → Tariff) (q : Quad) :=
  D.bound s a b k (fun z x => L z (ramp x)) q

theorem by_cofactor (D : Site F) (s a b : ℕ) (k : Fin 140)
    {w : Tail7} (A : CofactorMarks F d (liftLow P) w)
    (L : Grid → Tariff) (hL : ∀ z, Positive (L z)) (g : Grid → ℕ → ℕ → ℝ)
    (hg : ∀ z ∈ F.active, ∀ u v, g z u v ≤ A.load u v z) :
    total D s a b k (fun z u v => L z (ramp (g z u v))) ≤ bound D s a b k L A.quad :=
  A.upper_cost D s a b k (fun z _ => (hL z).convex)
    (fun z hz u _ v _ => (hL z).mono (hg z hz u v))

end
end OddCoverGroups
#print axioms OddCoverGroups.first_load
#print axioms OddCoverGroups.group_load
#print axioms OddCoverGroups.by_cofactor
