import Transport25
import SymmetryDefs25

/-! The same permutation acts on every layer.  A single common mark is
kept throughout the 108-term sum. For independent maxima the branch alone
is kept fixed while the placement can be optimized in each layer. -/
namespace OddCoverSymmetry25
open Finset OddCoverShape OddCoverGroups OddCoverInteger OddCoverRows18
open scoped Classical
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

abbrev Table := ℕ → ℕ → Price

def commonAt (g : ℕ) (P : Table) (q : Quad) (u v : ℕ) :=
  up (coarse (frame16 (g/560)) (P u v) q u v) (coarseDen u v)

def freeAt (g : ℕ) (P : Table) (b : Fin 2) (u v : ℕ) :=
  up (univ.sup (candidate (frame16 (g/560)) (P u v) b u v)) (denX u * denY v)

def overLayers (f : ℕ → ℕ → ℕ) := ∑ u ∈ range 12, ∑ v ∈ range 9, f u v

def markedBill (g : ℕ) (P : Table) (q : Quad) := overLayers (commonAt g P q)

def branchBill (g : ℕ) (P : Table) (b : Fin 2) := overLayers (freeAt g P b)

def common (g : ℕ) (C : ℕ → Curve) (p : Places) : ℕ :=
  univ.sup (markedBill g (rate g C p))

def independent (g : ℕ) (C : ℕ → Curve) (p : Places) : ℕ :=
  univ.sup (branchBill g (rate g C p))

variable {g : ℕ} (T : Action g)

/-- All eight projections travel with the marked vertex. -/
theorem Action.allowed (q : Quad) (a b c : Bool) (r : Places) :
    T.move r ∈ allowedPlaces (T.mark q) a b c ↔ r ∈ allowedPlaces q a b c := by
  simp only [allowedPlaces,mem_filter,mem_univ,true_and,Action.mark_eq,
    Action.move_eq,Equiv.apply_eq_iff_eq]

def Action.Relates (P Q : Table) :=
  ∀ u < 12, ∀ v < 9, ∀ z ∈ (frame16 (g/560)).active, ∀ n,
    Q u v (T.grid z) n = P u v z n

theorem Action.relates_rate (C : ℕ → Curve) (p : Places) :
    T.Relates (rate g C p) (rate g C (T.move p)) :=
  fun u _ v _ => T.rate_eq C p u v

theorem Action.transport_candidate {P Q : Table} (h : T.Relates P Q)
    (b : Fin 2) {u v : ℕ} (hu : u < 12) (hv : v < 9) (s : Places) :
    candidate (frame16 (g/560)) (P u v) b u v s =
      candidate (frame16 (g/560)) (Q u v) b u v (T.move s) :=
  congrArg₂ Nat.add (T.cell_sum (h u hu v hv) (T.base_eq b u v s))
    (T.cell_gain (h u hu v hv) (T.base_eq b u v s) _)

theorem Action.projection_eq {P Q : Table} (h : T.Relates P Q)
    (q : Quad) (a b c : Bool) {u v : ℕ} (hu : u < 12) (hv : v < 9) :
    (allowedPlaces q a b c).sup (candidate (frame16 (g/560)) (P u v) q.1 u v) =
    (allowedPlaces (T.mark q) a b c).sup
      (candidate (frame16 (g/560)) (Q u v) (T.mark q).1 u v) :=
  sup_equiv25 T.move (T.allowed q a b c) (fun s _ => T.transport_candidate h q.1 hu hv s)

theorem Action.transport_commonAt {P Q : Table} (h : T.Relates P Q)
    (q : Quad) {u v : ℕ} (hu : u < 12) (hv : v < 9) :
    commonAt g P q u v = commonAt g Q (T.mark q) u v := by
  unfold commonAt coarse
  refine congrArg (fun n => up n (coarseDen u v)) ?_
  exact congrArg (joinN u) (funext fun a => congrArg (joinN v) (funext fun b =>
    congrArg (joinN v) (funext fun c => T.projection_eq h q a b c hu hv)))

theorem Action.transport_freeAt {P Q : Table} (h : T.Relates P Q)
    (b : Fin 2) {u v : ℕ} (hu : u < 12) (hv : v < 9) :
    freeAt g P b u v = freeAt g Q b u v :=
  congrArg (fun n => up n (denX u * denY v))
    (sup_univ25 T.move (T.transport_candidate h b hu hv))

theorem layers_eq {f h : ℕ → ℕ → ℕ} (he : ∀ u < 12, ∀ v < 9, f u v = h u v) :
    overLayers f = overLayers h :=
  Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv =>
    he u (mem_range.mp hu) v (mem_range.mp hv)

theorem Action.transport_mark {P Q : Table} (h : T.Relates P Q) (q : Quad) :
    markedBill g P q = markedBill g Q (T.mark q) :=
  layers_eq fun _ hu _ hv => T.transport_commonAt h q hu hv

theorem Action.transport_branch {P Q : Table} (h : T.Relates P Q) (b : Fin 2) :
    branchBill g P b = branchBill g Q b :=
  layers_eq fun _ hu _ hv => T.transport_freeAt h b hu hv

theorem Action.marked_eq (C : ℕ → Curve) (p : Places) (q : Quad) :
    markedBill g (rate g C p) q = markedBill g (rate g C (T.move p)) (T.mark q) :=
  T.transport_mark (T.relates_rate C p) q

theorem Action.branch_eq (C : ℕ → Curve) (p : Places) (b : Fin 2) :
    branchBill g (rate g C p) b = branchBill g (rate g C (T.move p)) b :=
  T.transport_branch (T.relates_rate C p) b

theorem Action.common_eq (C : ℕ → Curve) (p : Places) :
    common g C p = common g C (T.move p) :=
  sup_univ25 T.mark (T.marked_eq C p)

theorem Action.independent_eq (C : ℕ → Curve) (p : Places) :
    independent g C p = independent g C (T.move p) :=
  Finset.sup_congr rfl fun b _ => T.branch_eq C p b

/-- Lift comparison at any representative. No enumeration or minimality
of a representative is needed, only the structural action sending p to r. -/
theorem Action.from_common (C : ℕ → Curve) {p r : Places} (hr : T.move p = r)
    {B : ℕ} (h : ∀ q, markedBill g (rate g C r) q ≤ B) :
    common g C p ≤ B := by
  rw [T.common_eq C p,hr]
  exact Finset.sup_le fun q _ => h q

theorem Action.from_independent (C : ℕ → Curve) {p r : Places} (hr : T.move p = r)
    {B : ℕ} (h : ∀ b, branchBill g (rate g C r) b ≤ B) :
    independent g C p ≤ B := by
  rw [T.independent_eq C p,hr]
  exact Finset.sup_le fun b _ => h b

end
end OddCoverSymmetry25
#print axioms OddCoverSymmetry25.Action.common_eq
#print axioms OddCoverSymmetry25.Action.independent_eq
#print axioms OddCoverSymmetry25.Action.from_common
#print axioms OddCoverSymmetry25.Action.from_independent
