import Flexible20
import SparseSelection20
import Uncoupled20
import ColTables20
import Rates17

/-! A sufficient first-stage test with flexible budgets. Use the coupled
mark only on the sparse selection. On every other representative vertex
maximize independently in each layer, preserving the branch. The
independent maximization can use both existing elimination tests. -/
namespace OddCoverPacked
open Finset OddCoverLive OddCoverShape OddCoverMixed OddCoverGroups OddCoverSlots
  OddCoverInteger OddCoverCoarse OddCoverSummary OddCoverRows18 OddCoverRows19 OddCoverAxes
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 18000
attribute [local irreducible] reps18 maps18 groups17 selected20 looseWord20

variable {T : ℕ → Places → Finset VertY} {g w : ℕ} {r : Profile15}

def keptLayer20 (T : ℕ → Places → Finset VertY) (r : Profile15) (g w : ℕ)
    (b : Fin 2) : LayerTable :=
  fun u v p =>
    let F := frame16 (g/560)
    let M := weighted (leadingSite F p) 0 (vertexCode p) (terms g r) u v
    up (((kept w p.1).toFinset ×ˢ T g p).sup (candidate F M b u v)) (denX u * denY v)

theorem free_layer_eq20 (hT : Good T) (hw : (g,w) ∈ plans19 r)
    (b : Fin 2) (p : Places) (u v : ℕ) (hu : u < 12) (hv : v < 9) :
    freeLayer20 (frame16 (g/560)) (terms g r) b u v p = keptLayer20 T r g w b u v p := by
  let F := frame16 (g/560)
  let M := weighted (leadingSite F p) 0 (vertexCode p) (terms g r) u v
  let f := candidate F M b u v
  suffices h : univ.sup f = ((kept w p.1).toFinset ×ˢ T g p).sup f from
    congrArg (fun n => up n (denX u * denY v)) h
  apply le_antisymm
  · refine Finset.sup_le ?_
    rintro ⟨i,y⟩ _
    have hr : ∃ j ∈ (kept w p.1).toFinset, f (i,y) ≤ f (j,y) := by
      by_cases hi : i ∈ (kept w p.1).toFinset
      · exact ⟨i,hi,le_rfl⟩
      obtain ⟨hj,hd⟩ := substitute19 hw p.1 i hi
      have hn : i ≠ moveTo w p.1 i := fun e => hi (e.symm ▸ hj)
      have hm := (row_prices19 g r p _ _ hn hd u hu v hv).move hn hd.2.1
      exact ⟨_,hj,replace_row hm b y⟩
    obtain ⟨j,hj,he⟩ := hr
    refine he.trans ?_
    by_cases hy : y ∈ T g p
    · exact Finset.le_sup (f:=f) (mem_product.mpr ⟨hj,hy⟩)
    obtain ⟨z,hz,h⟩ := hT g r p y hy
    exact (h.1 u hu v hv b j).trans (Finset.le_sup (f:=f) (mem_product.mpr ⟨hj,hz⟩))
  · exact Finset.sup_le fun i _ => Finset.le_sup (f:=f) (mem_univ i)

theorem cut_free_eq20 (hT : Good T) (hw : (g,w) ∈ plans19 r)
    (b : Fin 2) (p : Places) :
    (cut 1 11 8 (freeLayer20 (frame16 (g/560)) (terms g r) b)).eval p =
    (cut 1 11 8 (keptLayer20 T r g w b)).eval p := by
  simp only [Slices.eval,cut,sumN_eq]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) (congrArg₂ (· + ·) ?_ ?_)
  · exact sum_congr rfl fun u hu => free_layer_eq20 hT hw b _ u 0
      ((mem_range.mp hu).trans (by decide)) (by decide)
  · refine sum_congr rfl fun u hu => sum_congr rfl fun v hv => ?_
    exact free_layer_eq20 hT hw b _ u (v+1) ((mem_range.mp hu).trans (by decide))
      (Nat.succ_lt_succ (mem_range.mp hv))
  · refine sum_congr rfl fun u hu => ?_
    exact free_layer_eq20 hT hw b _ (1+u) 0 (Nat.add_lt_add_left (mem_range.mp hu) 1) (by decide)
  · refine sum_congr rfl fun u hu => sum_congr rfl fun v hv => ?_
    exact free_layer_eq20 hT hw b _ (1+u) (v+1) (Nat.add_lt_add_left (mem_range.mp hu) 1)
      (Nat.succ_lt_succ (mem_range.mp hv))

def reducedPeak20 (T : ℕ → Places → Finset VertY) (r : Profile15) (g w : ℕ) (p : Places) :=
  if (r,g,p) ∈ selected20 then
    (trimmed w p (T g p)).sup (fun q => (cache19 r g q).eval p)
  else univ.sup (fun b : Fin 2 => (cut 1 11 8 (keptLayer20 T r g w b)).eval p)

/-- The amount before applying the two candidate restrictions. Its value
does not depend on the pruning rule. -/
def proposed20 (r : Profile15) (g : ℕ) (p : Places) :=
  if (r,g,p) ∈ selected20 then continuation18 g r p
  else freePeak20 (frame16 (g/560)) (terms g r) p

theorem continuation_le20 (g : ℕ) (r : Profile15) (p : Places) :
    continuation18 g r p ≤ proposed20 r g p := by
  unfold proposed20
  split
  · exact le_rfl
  · exact rawPeak_le_free20 (frame16 (g/560)) (terms g r) p

theorem proposed_eq20 (hT : Good T) (hw : (g,w) ∈ plans19 r) (p : Places) :
    proposed20 r g p = reducedPeak20 T r g w p := by
  unfold proposed20 reducedPeak20
  split
  · rw [trimmed_eq hw p (hT g r p)]
    simp only [OddCoverAxes.rawShort_eq,terms,cache19]
  · exact sup_congr rfl (fun b _ => cut_free_eq20 hT hw b p)

def Costs20 (B : Profile15 → ℕ → Places → ℕ) : Prop :=
  ∀ g ∈ groups17, ∀ p : Places,
    let F := frame16 (g/560)
    rawShort F 12 9 (firstPrice false mainW) (decodeQ16 (g/2%280)) p +
      rawPeak F 12 9 (firstPrice true mainW) p +
      (∑ r, OddCoverCols20.restore B r (address18 g r) p) + tailBill F.active.card 12 9 1377820778 ≤
        looseCost20 g p

def Initial20 (T : ℕ → Places → Finset VertY) : Prop :=
  ∃ B : Profile15 → ℕ → Places → ℕ,
    (∀ r, ∀ z ∈ plans19 r, ∀ x ∈ leaders19 z.1, ∀ y ∈ OddCoverCols20.ys z.1,
      reducedPeak20 T r z.1 z.2 (x,y) ≤ B r z.1 (x,y)) ∧ Costs20 B

theorem initial_costs20 (hT : Good T) : Initial20 T ↔ Costs20 proposed20 := by
  constructor
  · rintro ⟨B,hb,ht⟩ g hg p
    refine le_trans ?_ (ht g hg p)
    refine Nat.add_le_add (Nat.add_le_add le_rfl (sum_le_sum fun r _ => ?_)) le_rfl
    have hj := address18_mem hg r
    generalize address18 g r = j at *
    rw [← plan_keys19,List.mem_toFinset] at hj
    obtain ⟨⟨g',w⟩,hw,hg'⟩ := List.mem_map.mp hj
    change g' = j at hg'
    subst j
    unfold OddCoverCols20.restore
    rw [proposed_eq20 hT hw]
    exact hb r (g',w) hw _ (leader_mem19 g' p.1) _ (OddCoverCols20.repY_mem g' p.2)
  · intro h
    refine ⟨proposed20,?_,h⟩
    rintro r ⟨g,w⟩ hw x _ y _
    exact (proposed_eq20 hT hw (x,y)).symm.le

theorem flexible_of_costs20 (ht : Costs20 proposed20) : Flexible20 rates16 := by
  intro g hg p
  rw [← pooled18_eq hg]
  refine le_trans ?_ (ht g hg p)
  refine Nat.add_le_add (Nat.add_le_add le_rfl (sum_le_sum fun r _ => ?_)) le_rfl
  rw [← continuation_address18,OddCoverCols20.peak_eq (address18 g r) r p]
  exact continuation_le20 _ _ _

theorem flexible_of_initial20 (hT : Good T) (h : Initial20 T) : Flexible20 rates16 :=
  flexible_of_costs20 ((initial_costs20 hT).mp h)

theorem initial_keys20 (hT : Good T) (h : Initial20 T) : Regime16 OddCoverShape.coarse16 :=
  coarse_of_flexible rates17 (flexible_of_initial20 hT h)

end
end OddCoverPacked
#print axioms OddCoverPacked.free_layer_eq20
#print axioms OddCoverPacked.continuation_le20
#print axioms OddCoverPacked.initial_costs20
#print axioms OddCoverPacked.initial_keys20
