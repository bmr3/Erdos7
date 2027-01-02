import GroupRound24

/-! Exact substitutions for the independent and the common-mark forms.
For common marks the row representative is allowed to move only in the
term with coefficient u. The supremum over primary marks stays outside
the full sum, including the remaining vertical layers. -/
namespace OddCoverEnvelope23
open Finset OddCoverShape OddCoverGroups OddCoverInteger OddCoverBatch21
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
attribute [local irreducible] price frame16

def laneAssumptions24 (g : ℕ) (p : Places) (P : ℕ → Price) (C : ℕ → OddCoverRows18.Curve)
    (i : ℕ) : Prop :=
  (∀ u < 12, ∀ r j, OddCoverRows18.cell (frame16 (g/560)) (P u) (r,j) =
      fun n => OddCoverRows18.factor (frame16 (g/560)) p u 0 (r,j) *
        C (OddCoverRows18.mass g r j) n) ∧
  (∀ a ∈ OddCoverRows18.choices, ∀ n ≤ 140, slot (price a n) i = C a n)

theorem independent_scaled24 (g : ℕ) (p : Places) (b : Fin 2) (S : ℕ → Finset Places)
    (P : ℕ → Price) (C : ℕ → OddCoverRows18.Curve) {i : ℕ} (hi : i < 39)
    (h : laneAssumptions24 g p P C i) :
    (∑ u ∈ range 12, roundRaw24 u ((S u).sup (fun s =>
      candidate (frame16 (g/560)) (P u) b u 0 s))) =
    ∑ u ∈ range 12, roundPacked24 u ((S u).sup (fun s => unscaled24 g p b s u i)) := by
  rw [← twelve32 g p b S hi]
  refine sum_congr rfl fun u hu => congrArg (roundRaw24 u) (Finset.sup_congr rfl ?_)
  intro s _
  have hh := mem_range.mp hu
  exact (scaled32 g p b s hh hi (P u) C (h.1 u hh) h.2).trans (candidate32 g p b s hh hi).symm

def branchDen24 (u : ℕ) :=
  (if u = 0 then 120 else if u = 1 then 360 else 20 * 3^(u+1)) * (u+1)

def coupledLayer24 (f : Places → ℕ) (u : ℕ) (s : Places) :=
  let d := branchDen24 u
  let a := (univ : Finset Row).sup (fun x => f (x,s.2))
  (f s + u * a + d - 1) / d

def coupledTotal24 (S : Finset Places) (later : Places → ℕ) (F : ℕ → Places → ℕ) :=
  S.sup (fun s => later s + ∑ u ∈ range 12, coupledLayer24 (F u) u s)

theorem coupled_scaled24 (g : ℕ) (p : Places) (b : Fin 2) (S : Finset Places)
    (later : Places → ℕ) (P : ℕ → Price) (C : ℕ → OddCoverRows18.Curve) {i : ℕ}
    (hi : i < 39) (h : laneAssumptions24 g p P C i) :
    coupledTotal24 S later (fun u => candidate (frame16 (g/560)) (P u) b u 0) =
    coupledTotal24 S later (fun u s => compressed24 g p b s u i) := by
  refine Finset.sup_congr rfl fun s _ => congrArg (later s + ·) (sum_congr rfl ?_)
  intro u hu
  have hh := mem_range.mp hu
  have he : candidate (frame16 (g/560)) (P u) b u 0 = fun t => compressed24 g p b t u i :=
    funext fun t => scaled32 g p b t hh hi (P u) C (h.1 u hh) h.2
  exact congrArg (fun f => coupledLayer24 f u s) he

end
end OddCoverEnvelope23
#print axioms OddCoverEnvelope23.independent_scaled24
#print axioms OddCoverEnvelope23.coupled_scaled24
