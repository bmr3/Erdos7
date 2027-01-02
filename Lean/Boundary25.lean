import PackedTransport25
import GroupJoint24

/-! Exact reduction to the 13 independent summands and the four marked
subtotals. For the boundary v=0 both use the 32-class formula. -/
namespace OddCoverSymmetry25
open Finset OddCoverShape OddCoverGroups OddCoverInteger
open OddCoverEnvelope23 (coupledLayer24 branchDen24 roundRaw24 roundPacked24
  compressed24 unscaled24 packedPrice layer32 candidate32)
open scoped Classical
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 240000
set_option pp.deepTerms false
set_option Elab.async false
attribute [local irreducible] frame16 OddCoverBatch21.price

def singleEdge (g : ℕ) (p : Places) (i : Fin 39) (b : Fin 2) (u : ℕ) :=
  roundPacked24 u (univ.sup fun s => unscaled24 g p b s u i.val)

def jointEdge (g : ℕ) (p : Places) (i : Fin 39) (q : Quad) (u : ℕ) :=
  coupledLayer24 (fun s => compressed24 g p q.1 s u i.val) u q.2

lemma baseDen (u : ℕ) :
    denX u * denY 0 = if u = 0 then 120 else if u = 1 then 360 else 20 * 3^(u+1) := by
  rcases u with _|_|u
  · rfl
  · rfl
  · change 3^(u+3)*20 = 20*3^(u+3)
    exact Nat.mul_comm ..

lemma branchDen (u : ℕ) : coarseDen u 0 = branchDen24 u := by
  simp only [coarseDen,Nat.zero_add,Nat.one_mul,baseDen,branchDen24]
  exact Nat.mul_comm ..

lemma project_all (q : Quad) (f : Places → ℕ) :
    (allowedPlaces q true true true).sup f = f q.2 := by
  apply le_antisymm
  · refine Finset.sup_le fun r hr => ?_
    have a := (mem_filter.mp hr).2
    have e : r = q.2 := Prod.ext (a.1 rfl) (Prod.ext (a.2.1 rfl) (a.2.2 rfl))
    rw [e]
  · exact le_sup (f:=f) (mem_filter.mpr ⟨mem_univ q.2,fun _ => rfl, fun _ => rfl, fun _ => rfl⟩)

lemma project_row (q : Quad) (f : Places → ℕ) :
    (allowedPlaces q false true true).sup f =
      (univ : Finset Row).sup fun i => f (i,q.2.2) := by
  apply le_antisymm
  · refine Finset.sup_le fun r hr => ?_
    have a := (mem_filter.mp hr).2
    have e : r = (r.1,q.2.2) := Prod.ext rfl (Prod.ext (a.2.1 rfl) (a.2.2 rfl))
    exact le_trans (le_of_eq (congrArg f e))
      (le_sup (f:=fun i : Row => f (i,q.2.2)) (mem_univ r.1))
  · refine Finset.sup_le fun i _ => ?_
    exact le_sup (f:=f) (mem_filter.mpr
      ⟨mem_univ (i,q.2.2),(fun h => by cases h),fun _ => rfl,fun _ => rfl⟩)

theorem singleEdge_eq (g : ℕ) (p : Places) (i : Fin 39) (b : Fin 2)
    {u : ℕ} (hu : u < 12) :
    freeAt g (rate g (lane i) p) b u 0 = singleEdge g p i b u := by
  have e : rate g (lane i) p u 0 = packedPrice g p u i.val := rfl
  unfold freeAt
  rw [e,baseDen]
  exact layer32 g p b univ hu i.isLt

theorem jointEdge_eq (g : ℕ) (p : Places) (i : Fin 39) (q : Quad)
    {u : ℕ} (hu : u < 12) :
    commonAt g (rate g (lane i) p) q u 0 = jointEdge g p i q u := by
  have e : candidate (frame16 (g/560)) (rate g (lane i) p u 0) q.1 u 0 =
      fun s => compressed24 g p q.1 s u i.val :=
    funext fun s => candidate32 g p q.1 s hu i.isLt
  unfold commonAt coarse
  simp only [branchDen,joinN,Nat.zero_mul,Nat.add_zero,project_all,project_row,e]
  rfl

def rowSum (f : ℕ → ℕ → ℕ) := ∑ v ∈ range 8, f 0 (v+1)
def insideSum (f : ℕ → ℕ → ℕ) := ∑ u ∈ range 11, ∑ v ∈ range 8, f (u+1) (v+1)
def columnSum (e : ℕ → ℕ) := ∑ u ∈ range 11, e (u+1)

lemma split_columns (f : ℕ → ℕ → ℕ) (e : ℕ → ℕ)
    (h : ∀ u < 12, f u 0 = e u) {u : ℕ} (hu : u < 12) :
    (∑ v ∈ range 9, f u v) = (∑ v ∈ range 8, f u (v + 1)) + e u :=
  (sum_range_succ' (f u) 8).trans (congrArg (fun d => (∑ v ∈ range 8, f u (v + 1)) + d) (h u hu))

lemma split_inside (f : ℕ → ℕ → ℕ) (e : ℕ → ℕ)
    (h : ∀ u < 12, f u 0 = e u) :
    (∑ u ∈ range 11, ∑ v ∈ range 9, f (u+1) v) = insideSum f + columnSum e := by
  unfold insideSum columnSum
  rw [← sum_add_distrib]
  refine sum_congr rfl fun u hu => ?_
  exact split_columns f e h (Nat.succ_lt_succ (mem_range.mp hu))

lemma reorder_parts (a b c d : ℕ) : (a+b)+(c+d) = d+c+b+a := by omega
lemma regroup_parts (a b c d : ℕ) : a+b+c+d = a+c+(b+d) := by omega

theorem decomposition (f : ℕ → ℕ → ℕ) (e : ℕ → ℕ) (h : ∀ u < 12, f u 0 = e u) :
    overLayers f = e 0 + rowSum f + columnSum e + insideSum f :=
  (sum_range_succ' (fun u => ∑ v ∈ range 9, f u v) 11).trans
    ((congrArg₂ Nat.add (split_inside f e h) (split_columns f e h (u:=0) (by decide))).trans
      (reorder_parts (insideSum f) (columnSum e) (rowSum f) (e 0)))

theorem independent_parts (g : ℕ) (p : Places) (i : Fin 39) (b : Fin 2) :
    let f := freeAt g (rate g (lane i) p) b
    let e := singleEdge g p i b
    branchBill g (rate g (lane i) p) b =
      e 0 + columnSum e + (rowSum f + insideSum f) :=
  (decomposition (freeAt g (rate g (lane i) p) b) (singleEdge g p i b)
    (fun _ hu => singleEdge_eq g p i b hu)).trans (regroup_parts _ _ _ _)

theorem common_parts (g : ℕ) (p : Places) (i : Fin 39) (q : Quad) :
    let f := commonAt g (rate g (lane i) p) q
    let e := jointEdge g p i q
    markedBill g (rate g (lane i) p) q =
      e 0 + rowSum f + columnSum e + insideSum f :=
  decomposition (commonAt g (rate g (lane i) p) q) (jointEdge g p i q)
    (fun _ hu => jointEdge_eq g p i q hu)

end
end OddCoverSymmetry25
#print axioms OddCoverSymmetry25.independent_parts
#print axioms OddCoverSymmetry25.common_parts
