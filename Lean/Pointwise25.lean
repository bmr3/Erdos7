import Maxima25

/-! Restrict all table equality premises to the actually addressable
loads.  A singleton may add the entire remaining rectangle to one cell. -/
namespace OddCoverSymmetry25
open Finset OddCoverShape OddCoverGroups OddCoverInteger OddCoverRows18
open scoped Classical
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 1100000
attribute [local irreducible] frame16

def Agree (g : ℕ) (P Q : Table) : Prop :=
  ∀ u < 12, ∀ v < 9, ∀ z ∈ (frame16 (g/560)).active, ∀ n ≤ 140,
    P u v z n = Q u v z n

theorem base_cap (F : Frame) (b : Fin 2) (s : Places) (z : Grid)
    {u v : ℕ} (hu : u < 12) (hv : v < 9) :
    base F b u v s z + (u+1)*(v+1) ≤ 140 := by
  have ht : (u+1)*(v+1) ≤ 108 := Nat.mul_le_mul (show u+1 ≤ 12 by omega) (show v+1 ≤ 9 by omega)
  unfold base
  split_ifs <;> omega

theorem rest_cap (F : Frame) (q : Quad) (s : Places) (z : Grid)
    {u v : ℕ} (hu : u < 12) (hv : v < 9) :
    restLoad F q u v s z + (u+1)*(v+1) ≤ 140 := by
  have ht : (u+1)*(v+1) ≤ 108 := Nat.mul_le_mul (show u+1 ≤ 12 by omega) (show v+1 ≤ 9 by omega)
  have hq := q.score_le F z
  unfold restLoad
  split_ifs <;> omega

variable {g : ℕ} {P Q : Table} {u v : ℕ}

theorem Agree.start (h : Agree g P Q) (hu : u < 12) (hv : v < 9)
    {f : Grid → ℕ} (hf : ∀ z, f z + (u+1)*(v+1) ≤ 140) :
    value (frame16 (g/560)) (P u v) f = value (frame16 (g/560)) (Q u v) f := by
  refine sum_congr rfl fun z hz => h u hu v hv z hz (f z) ?_
  have := hf z
  omega

theorem Agree.delta (h : Agree g P Q) (hu : u < 12) (hv : v < 9)
    {f : Grid → ℕ} (hf : ∀ z, f z + (u+1)*(v+1) ≤ 140)
    {k : ℕ} (hk : k ≤ (u+1)*(v+1)) {z : Grid} (hz : z ∈ (frame16 (g/560)).active) :
    jump (P u v) f k z = jump (Q u v) f k z := by
  have := hf z
  unfold jump
  rw [h u hu v hv z hz (f z+k) (by omega), h u hu v hv z hz (f z) (by omega)]

theorem Agree.inc (h : Agree g P Q) (hu : u < 12) (hv : v < 9)
    {f : Grid → ℕ} (hf : ∀ z, f z + (u+1)*(v+1) ≤ 140)
    {k : ℕ} (hk : k ≤ (u+1)*(v+1)) :
    gain (frame16 (g/560)) (P u v) f k = gain (frame16 (g/560)) (Q u v) f k :=
  Finset.sup_congr rfl fun _ hz => h.delta hu hv hf hk hz

theorem Agree.candidate_eq (h : Agree g P Q) (hu : u < 12) (hv : v < 9)
    (b : Fin 2) (s : Places) :
    candidate (frame16 (g/560)) (P u v) b u v s = candidate (frame16 (g/560)) (Q u v) b u v s := by
  have h0 := fun z => base_cap (frame16 (g/560)) b s z hu hv
  exact congrArg₂ Nat.add (h.start hu hv h0) (h.inc hu hv h0 le_rfl)

theorem Agree.coarse_eq (h : Agree g P Q) (hu : u < 12) (hv : v < 9) (q : Quad) :
    coarse (frame16 (g/560)) (P u v) q u v = coarse (frame16 (g/560)) (Q u v) q u v := by
  have he := funext (h.candidate_eq hu hv q.1)
  unfold coarse
  rw [he]

theorem Agree.refined_eq (h : Agree g P Q) (hu : u < 12) (hv : v < 9)
    (q : Quad) (y : Grid) (hy : y ∈ (frame16 (g/560)).active) :
    refined (frame16 (g/560)) (P u v) q u v y =
      refined (frame16 (g/560)) (Q u v) q u v y := by
  have hpos := Nat.mul_pos (Nat.succ_pos u) (Nat.succ_pos v)
  let d := (u+1)*(v+1)
  have hd : 1 ≤ d := hpos
  refine Finset.sup_congr rfl fun s _ => ?_
  have h0 := fun z => rest_cap (frame16 (g/560)) q s z hu hv
  exact congrArg₂ Nat.add (h.start hu hv h0)
    (congrArg₂ max (h.delta hu hv h0 (show 1+(d-1) ≤ d by omega) hy)
      (congrArg₂ Nat.add (h.delta hu hv h0 hd hy) (h.inc hu hv h0 (Nat.sub_le d 1))))

theorem Agree.marked (h : Agree g P Q) (q : Quad) : markedBill g P q = markedBill g Q q :=
  layers_eq fun u hu v hv =>
    congrArg (fun n => up n (coarseDen u v)) (h.coarse_eq hu hv q)

theorem Agree.branch (h : Agree g P Q) (b : Fin 2) : branchBill g P b = branchBill g Q b :=
  layers_eq fun u hu v hv =>
    congrArg (fun n => up n (denX u * denY v))
      (Finset.sup_congr rfl fun s _ => h.candidate_eq hu hv b s)

end
end OddCoverSymmetry25
#print axioms OddCoverSymmetry25.Agree.marked
#print axioms OddCoverSymmetry25.Agree.branch
#print axioms OddCoverSymmetry25.Agree.refined_eq
